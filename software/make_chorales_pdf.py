"""Build one PDF of the Bach four-part chorales from the Humdrum **kern files.

music21 converts each chorale from kern to MusicXML on a grand staff, as in
the Riemenschneider edition: soprano and alto on the treble staff, tenor and
bass on the bass staff. --voices selects a subset of the voices, such as SB
for soprano and bass only. MuseScore engraves each MusicXML file to its own
PDF, and mutool concatenates the PDFs, so every chorale starts on a new page.

The kern files come from https://github.com/craigsapp/bach-370-chorales,
cloned into this directory as bach-370-chorales.
"""

import argparse
import copy
import html
import json
import re
import shutil
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from itertools import repeat
from pathlib import Path

from music21 import (clef, converter, defaults, expressions, key, layout,
                     metadata, meter, note, spanner, stream)

# The MusicXML exporter writes this as the composer when the score names none,
# and MuseScore prints it on the page.
defaults.author = ""

HERE = Path(__file__).resolve().parent
DEFAULT_KERN_DIR = HERE / "bach-370-chorales" / "kern"
DEFAULT_OUT_DIR = HERE / "out"
VOICE_LETTERS = "SATB"
DEFAULT_MUSESCORE = Path(r"C:\Program Files\MuseScore 4\bin\MuseScore4.exe")

# Page size and margins in inches. The PDF is read on screen, so the margins
# are narrow. MuseScore stores the printable width rather than a right margin;
# it is the page width less both side margins.
PAGE_WIDTH = 8.5
PAGE_HEIGHT = 11
PAGE_MARGIN = 0.25

# MuseScore style applied to every score. By default MuseScore 4 spreads the
# systems of a short chorale down the whole page; this turns vertical
# justification off and keeps the distance between systems near its minimum.
# System distances are in staff spaces. MuseScore stretches the last system to
# the full width once it fills more than lastSystemFillLimit of it (default
# 0.3); 1 leaves a short last system at its natural spacing. Odd and even
# pages get the same margins. The version matches the style files shipped
# with MuseScore 4.7.
MUSESCORE_STYLE = f"""<?xml version="1.0" encoding="UTF-8"?>
<museScore version="4.70">
  <Style>
    <pageWidth>{PAGE_WIDTH}</pageWidth>
    <pageHeight>{PAGE_HEIGHT}</pageHeight>
    <pagePrintableWidth>{PAGE_WIDTH - 2 * PAGE_MARGIN}</pagePrintableWidth>
    <pageTwosided>0</pageTwosided>
    <pageEvenLeftMargin>{PAGE_MARGIN}</pageEvenLeftMargin>
    <pageOddLeftMargin>{PAGE_MARGIN}</pageOddLeftMargin>
    <pageEvenTopMargin>{PAGE_MARGIN}</pageEvenTopMargin>
    <pageEvenBottomMargin>{PAGE_MARGIN}</pageEvenBottomMargin>
    <pageOddTopMargin>{PAGE_MARGIN}</pageOddTopMargin>
    <pageOddBottomMargin>{PAGE_MARGIN}</pageOddBottomMargin>
    <enableVerticalSpread>0</enableVerticalSpread>
    <minSystemDistance>8.5</minSystemDistance>
    <maxSystemDistance>10</maxSystemDistance>
    <lastSystemFillLimit>1</lastSystemFillLimit>
  </Style>
</museScore>
"""

# Humdrum reference record, such as "!!!OTL@@DE: Aus meines Herzens Grunde".
# The key is followed by an optional language tag (@@DE) or qualifier
# (-github) before the colon.
REFERENCE_RECORD = re.compile(r"^!!!([A-Za-z0-9#]+)[^:]*:\s*(.+?)\s*$")


def read_references(kern_path):
    """Return the kern file's reference records as {key: value}.

    The first record of each key is kept, so OTL is the German title, which
    precedes the English one. The kern files write umlauts and eszett as HTML
    entities (g&ouml;ttlich); they are decoded to the characters.
    """
    references = {}
    with open(kern_path, encoding="utf-8", errors="replace") as f:
        for line in f:
            m = REFERENCE_RECORD.match(line)
            if m:
                references.setdefault(m.group(1), html.unescape(m.group(2)))
    return references


def chorale_number(kern_path):
    """Return the Breitkopf number from a file name such as chor001, or None."""
    digits = re.search(r"\d+", kern_path.stem)
    return int(digits.group()) if digits else None


def lines_of(measure):
    """Return the measure's melodic lines as lists of (offset, note or rest).

    A kern spine split (*^) becomes Voices inside the measure; each Voice is
    returned as its own line.
    """
    containers = list(measure.voices) or [measure]
    return [[(n.getOffsetBySite(c), n) for n in c.notesAndRests]
            for c in containers]


def mean_midi(part):
    """Return the mean MIDI pitch of the part's notes, or None if it has none."""
    pitches = [n.pitch.midi for n in part.recurse().getElementsByClass(note.Note)]
    return sum(pitches) / len(pitches) if pitches else None


def merge_staff(parts, staff_clef, fermata_type, problems):
    """Return a PartStaff holding one or two parts as voices on one staff.

    With two parts, the first part's lines get stems up and the second's
    stems down; one part keeps MuseScore's automatic stems. Bar numbers,
    barlines, meters and keys come from the first part; all four kern spines
    share them. Only notes and rests are taken from the measures, which drops
    the per-voice clefs and the kern tempo mark.

    fermata_type is the MusicXML fermata type: "upright" draws it above the
    staff, "inverted" below. If the parts differ in measure count, a message
    is appended to problems and the staff ends at the shorter part.
    """
    measure_lists = [list(p.getElementsByClass(stream.Measure)) for p in parts]
    counts = [len(measures) for measures in measure_lists]
    if len(set(counts)) > 1:
        problems.append(f"voices on one staff have "
                        f"{' and '.join(map(str, counts))} measures; the staff "
                        f"ends at the shorter")
    stems = ["up", "down"] if len(parts) == 2 else [None]
    staff = stream.PartStaff()
    staff.style.printPartName = False
    bar_length = None  # quarter notes per full bar, from the current meter
    for index, measures in enumerate(zip(*measure_lists)):
        m_up = measures[0]
        m = stream.Measure(number=m_up.number)
        # music21 numbers a bar 0 when its kern barline has no number: the
        # opening pickup, and the partial bar after a repeat such as =:|!.
        # ShowNumber.NEVER exports implicit="yes", so MuseScore leaves the bar
        # out of the bar count and does not print 0.
        if m_up.number == 0:
            m.showNumber = stream.enums.ShowNumber.NEVER
        m.leftBarline = copy.deepcopy(m_up.leftBarline)
        m.rightBarline = copy.deepcopy(m_up.rightBarline)
        for barline in (m.leftBarline, m.rightBarline):
            if barline is not None and getattr(barline, "pause", None) is not None:
                barline.pause.type = fermata_type
        if index == 0:
            m.insert(0, staff_clef)
        for obj in m_up.getElementsByClass([meter.TimeSignature, key.KeySignature]):
            m.insert(obj.getOffsetBySite(m_up), copy.deepcopy(obj))
            if isinstance(obj, meter.TimeSignature):
                bar_length = obj.barDuration.quarterLength
        lines = [(line, stem) for m_src, stem in zip(measures, stems)
                 for line in lines_of(m_src)]
        # The MusicXML exporter fills every voice with hidden rests up to the
        # full bar, less the measure's padding. Without padding, a one-beat
        # pickup is exported as a full bar and MuseScore spaces it as one.
        # The missing length goes before the notes in a pickup (the opening
        # bar, or a bar 0 after a repeat) and after them in any other short
        # bar, such as the bar before a repeat.
        content_length = max((offset + n.quarterLength
                              for line, _ in lines for offset, n in line),
                             default=0)
        if bar_length is not None and content_length < bar_length:
            if index == 0 or m_up.number == 0:
                m.paddingLeft = bar_length - content_length
            else:
                m.paddingRight = bar_length - content_length
        # Both voices on a staff usually hold a fermata at the same beat. The
        # first voice's fermata is kept and the coincident one is dropped, so
        # MuseScore does not stack two fermatas at one beat.
        fermata_offsets = set()
        for number, (line, stem) in enumerate(lines, start=1):
            voice = stream.Voice(id=str(number))
            for offset, n in line:
                if stem is not None and not n.isRest:
                    n.stemDirection = stem
                fermatas = [e for e in n.expressions
                            if isinstance(e, expressions.Fermata)]
                if fermatas and offset in fermata_offsets:
                    n.expressions = [e for e in n.expressions
                                     if not isinstance(e, expressions.Fermata)]
                elif fermatas:
                    for f in fermatas:
                        f.type = fermata_type
                    fermata_offsets.add(offset)
                voice.insert(offset, n)
            m.insert(0, voice)
        staff.insert(m_up.getOffsetBySite(parts[0]), m)
    # Slurs are spanners stored apart from the notes they connect.
    for part in parts:
        for sp in part.recurse().getElementsByClass(spanner.Spanner):
            staff.insert(0, sp)
    return staff


def convert_to_musicxml(kern_path, xml_path, voices):
    """Convert one kern file to MusicXML, titled "<number>. <title>".

    voices is a string of letters from "SATB", in that order, naming the
    voices to include. Soprano and alto go on the treble staff, tenor and bass
    on the bass staff, as in the full grand staff. A staff with no selected
    voice is left out, so "SA" gives one treble staff.

    Runs in a worker process. Returns the list of problems found; it is empty
    for a clean conversion. The MusicXML file is written unless the file
    cannot be parsed or does not have four parts. One bad file does not stop
    the batch.
    """
    problems = []
    try:
        source = converter.parse(str(kern_path))
        parts = list(source.parts)
        if len(parts) != 4:
            return [f"expected 4 parts, found {len(parts)}; not converted"]
        # The voices are identified by position. Mean pitch checks the order:
        # in a chorale it falls strictly from soprano to bass.
        means = [mean_midi(p) for p in parts]
        if None in means or any(a <= b for a, b in zip(means, means[1:])):
            shown = ", ".join("none" if m is None else f"{m:.1f}" for m in means)
            problems.append(f"parts may not be in SATB order "
                            f"(mean MIDI pitches {shown})")
        by_letter = dict(zip("SATB", parts))
        treble_parts = [by_letter[v] for v in "SA" if v in voices]
        bass_parts = [by_letter[v] for v in "TB" if v in voices]
        staves = []
        if treble_parts:
            staves.append(merge_staff(treble_parts, clef.TrebleClef(),
                                      "upright", problems))
        if bass_parts:
            staves.append(merge_staff(bass_parts, clef.BassClef(),
                                      "inverted", problems))

        score = stream.Score()
        for staff in staves:
            score.insert(0, staff)
        # PartStaffs grouped by a StaffGroup export as one two-staff MusicXML
        # part, which MuseScore imports as a single grand-staff instrument.
        if len(staves) == 2:
            score.insert(0, layout.StaffGroup(staves, symbol="brace",
                                              barTogether=True))

        references = read_references(kern_path)
        number = chorale_number(kern_path)
        title = references.get("OTL")
        if title is None:
            problems.append("no OTL title record; the file name is the title")
            title = kern_path.stem
        if number is not None:
            title = f"{number}. {title}"
        # SCT holds the BWV catalog number, with cantata and movement written
        # 185/5. The composer field shows it as BWV 185.5.
        bwv = references.get("SCT")
        if bwv is None:
            problems.append("no SCT record; no BWV number shown")
            score.metadata = metadata.Metadata(title=title)
        else:
            score.metadata = metadata.Metadata(title=title,
                                               composer=bwv.replace("/", "."))
        score.write("musicxml", fp=str(xml_path))
    except Exception as e:
        problems.append(f"{type(e).__name__}: {e}")
    return problems


if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        description="Engrave the Bach chorale kern files into one PDF."
    )
    parser.add_argument("--kern-dir", type=Path, default=DEFAULT_KERN_DIR)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument(
        "--output", type=Path, default=None,
        help="merged PDF; default chorales.pdf beside this script, or "
             "chorales_<voices>.pdf when --voices is not SATB")
    parser.add_argument("--musescore", type=Path, default=DEFAULT_MUSESCORE)
    parser.add_argument("--mutool", default="mutool")
    parser.add_argument(
        "--voices", default=VOICE_LETTERS,
        help="voices to include, as letters from SATB in any order: SB for "
             "soprano and bass, ATB for the lower three. Default SATB")
    parser.add_argument(
        "--keep-output", "--keep_output", action="store_true",
        help="keep --out-dir, which holds the MusicXML files, per-chorale "
             "PDFs, style file and MuseScore job file; by default the whole "
             "directory is deleted on exit")
    args = parser.parse_args()

    requested = args.voices.upper()
    if (not requested or len(set(requested)) != len(requested)
            or any(v not in VOICE_LETTERS for v in requested)):
        parser.error(f"--voices must be distinct letters from {VOICE_LETTERS}, "
                     f"not {args.voices!r}")
    voices = "".join(v for v in VOICE_LETTERS if v in requested)
    if args.output is None:
        name = ("chorales.pdf" if voices == VOICE_LETTERS
                else f"chorales_{voices}.pdf")
        args.output = HERE / name

    kern_files = sorted(args.kern_dir.glob("*.krn"))
    if not kern_files:
        sys.exit(f"No .krn files in {args.kern_dir}")

    xml_dir = args.out_dir / "musicxml"
    pdf_dir = args.out_dir / "pdf"
    xml_dir.mkdir(parents=True, exist_ok=True)
    pdf_dir.mkdir(parents=True, exist_ok=True)
    # Remove the previous run's files so the merge holds only this run's output.
    for stale in [*xml_dir.glob("*.musicxml"), *pdf_dir.glob("*.pdf")]:
        stale.unlink()
    args.output.unlink(missing_ok=True)

    style_path = args.out_dir / "chorales.mss"
    job_path = args.out_dir / "musescore_job.json"

    # Every problem is collected here and reported again at the end, so none
    # is lost in the MuseScore console output.
    problems = []

    try:
        xml_paths = [xml_dir / f"{k.stem}.musicxml" for k in kern_files]
        print(f"Converting {len(kern_files)} kern files to MusicXML, "
              f"voices {voices}")
        with ProcessPoolExecutor() as pool:
            results = list(pool.map(convert_to_musicxml, kern_files, xml_paths,
                                    repeat(voices)))
        for kern_path, file_problems in zip(kern_files, results):
            for problem in file_problems:
                problems.append(f"{kern_path.name}: {problem}")
                print(f"  {problems[-1]}")
        converted = [x for x in xml_paths if x.exists()]

        # One MuseScore process engraves every file. Starting MuseScore once
        # per file costs several seconds each.
        style_path.write_text(MUSESCORE_STYLE, encoding="utf-8")
        pdf_paths = [pdf_dir / f"{x.stem}.pdf" for x in converted]
        job = [{"in": str(x), "out": str(p)} for x, p in zip(converted, pdf_paths)]
        job_path.write_text(json.dumps(job, indent=1), encoding="utf-8")
        print(f"Engraving {len(job)} scores with MuseScore")
        result = subprocess.run(
            [str(args.musescore), "-j", str(job_path), "-S", str(style_path)],
            check=False,
        )
        if result.returncode != 0:
            problems.append(f"MuseScore exited with code {result.returncode}")

        # MuseScore's exit code does not identify which files failed.
        engraved = []
        for pdf_path in pdf_paths:
            if pdf_path.exists():
                engraved.append(pdf_path)
            else:
                problems.append(f"{pdf_path.stem}: MuseScore did not produce a PDF")

        if engraved:
            # Bare file names run from pdf_dir keep the command line under the
            # Windows limit of 32767 characters.
            output = args.output.resolve()
            print(f"Merging {len(engraved)} PDFs into {output}")
            subprocess.run(
                [args.mutool, "merge", "-o", str(output),
                 *[p.name for p in engraved]],
                cwd=pdf_dir,
                check=True,
            )
    finally:
        # Runs on success, on a reported problem and on an exception, so the
        # out directory is never left behind unless --keep-output is given.
        if not args.keep_output:
            try:
                shutil.rmtree(args.out_dir)
            except OSError as e:
                problems.append(f"cannot delete {args.out_dir}: {e}")

    print(f"{len(engraved)} of {len(kern_files)} chorales written")
    if problems:
        print(f"{len(problems)} problems:")
        for problem in problems:
            print(f"  {problem}")
        sys.exit(1)
