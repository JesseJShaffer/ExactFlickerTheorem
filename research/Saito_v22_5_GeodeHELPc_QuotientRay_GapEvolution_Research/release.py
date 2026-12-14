"""Write the complete release manifest and reproducible ZIP. Run from any directory."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
RELEASE = "Saito_v22_5_GeodeHELPc_QuotientRay_GapEvolution_Research"
MANIFEST = "SHA256SUMS.txt"
CACHES = {"__pycache__", ".pytest_cache"}
HEX_LINE = re.compile(r"([0-9a-f]{64})  ([^\r\n\\]+)")


def sha(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def release_files(root):
    """A symlink-free inventory; include inputs, commitments, and all numerical products."""
    result = {}
    for entry in root.rglob("*"):
        relative = entry.relative_to(root)
        if any(part in CACHES for part in relative.parts) or entry.suffix in {".pyc", ".pyo"}:
            continue
        if entry.is_symlink():
            raise ValueError(f"symlink in release: {relative}")
        if entry.is_dir():
            continue
        if not entry.is_file():
            raise ValueError(f"non-regular entry in release: {relative}")
        name = relative.as_posix()
        if any(c in name for c in "\n\r\\"):
            raise ValueError(f"unsupported filename in release: {name!r}")
        result[name] = entry
    return dict(sorted(result.items()))


def write_manifest(root):
    files = release_files(root)
    fresh = "".join(sha(path) + "  " + name + "\n" for name, path in files.items() if name != MANIFEST)
    (root / MANIFEST).write_bytes(fresh.encode("utf-8"))


def check_manifest(root):
    files = release_files(root)
    inventory = {}
    data = files[MANIFEST].read_bytes().decode("utf-8")
    if not data.endswith("\n") or "\r" in data:
        raise ValueError("non-canonical checksum file")
    for line in data.splitlines():
        match = HEX_LINE.fullmatch(line)
        if not match:
            raise ValueError(f"invalid manifest entry: {line!r}")
        digest, name = match.groups()
        if name in inventory:
            raise ValueError(f"duplicated manifest entry: {name}")
        inventory[name] = digest
    actual = set(files) - {MANIFEST}
    if set(inventory) != actual:
        raise ValueError(f"unexpected files {sorted(actual - set(inventory))}; missing files {sorted(set(inventory) - actual)}")
    for name, expected in inventory.items():
        if sha(files[name]) != expected:
            raise ValueError(f"SHA-256 mismatch: {name}")
    return files


def make_zip(root, destination):
    destination = destination.resolve()
    if destination.is_relative_to(root.resolve()):
        raise ValueError("write the ZIP outside its own release tree")
    files = check_manifest(root)
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as temp:
        build = Path(temp) / "release.zip"
        with ZipFile(build, "w", compression=ZIP_DEFLATED) as archive:
            for name, source in files.items():
                item = ZipInfo(RELEASE + "/" + name, (1980, 1, 1, 0, 0, 0))
                item.create_system = 3
                item.external_attr = 0o100644 << 16
                item.compress_type = ZIP_DEFLATED
                item.file_size = source.stat().st_size
                with source.open("rb") as in_file, archive.open(item, "w") as out_file:
                    shutil.copyfileobj(in_file, out_file, length=1024 * 1024)
        os.replace(build, destination)
    return destination


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest-only", action="store_true", help="write and validate SHA256SUMS.txt without packaging")
    parser.add_argument("--output", type=Path, default=ROOT.parent / (RELEASE + ".zip"))
    args = parser.parse_args()
    write_manifest(ROOT)
    if args.manifest_only:
        print(f"Manifest covers {len(check_manifest(ROOT))-1} files.")
    else:
        path = make_zip(ROOT, args.output)
        print(f"{sha(path)}  {path.name}")


if __name__ == "__main__":
    main()
