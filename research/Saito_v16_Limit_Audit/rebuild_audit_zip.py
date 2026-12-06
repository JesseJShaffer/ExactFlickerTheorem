"""Rebuild the sealed audit ZIP from its extracted directory using Python 3."""
import argparse
import hashlib
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
ARCHIVE_ROOT = "Saito_v16_Limit_Audit"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    output = parser.parse_args().output.resolve()
    if output.is_relative_to(ROOT):
        parser.error("Use an output path outside the input directory.")
    manifest = ROOT / "SHA256SUMS.txt"
    expected = dict(line.split("  ", 1)[::-1] for line in manifest.read_text().splitlines())
    files = sorted(p for p in ROOT.rglob("*") if p.is_file())
    if any(p.is_symlink() for p in ROOT.rglob("*")):
        raise ValueError("Unexpected symbolic link")
    actual = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in files if p != manifest}
    if actual != expected:
        raise ValueError("Manifest mismatch")
    with ZipFile(output, "w") as archive:
        for path in files:
            member = ZipInfo(ARCHIVE_ROOT + "/" + path.relative_to(ROOT).as_posix(),
                             date_time=(1980, 1, 1, 0, 0, 0))
            member.create_system = 3
            member.external_attr = 0o100644 << 16
            archive.writestr(member, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)

if __name__ == "__main__":
    main()
