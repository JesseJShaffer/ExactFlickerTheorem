"""Check the manifest and replay the headline certificates in a temporary copy."""
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(project, folder, program, *args):
    print(f"Replaying {folder}/{program}", flush=True)
    subprocess.run([sys.executable, "-B", program, *args], cwd=project / folder, check=True)


def compare(project, relative):
    if (project / relative).read_bytes() != (ROOT / relative).read_bytes():
        raise ValueError(f"Receipt mismatch at {relative}")


def main():
    recorded = {}
    for line in (ROOT / "SHA256SUMS.txt").read_text().splitlines():
        checksum, name = line.split("  ", 1)
        recorded[name] = checksum
    for name, checksum in recorded.items():
        if digest(ROOT / name) != checksum:
            raise ValueError(f"Manifest mismatch at {name}")
    print(f"Verified {len(recorded)} manifest entries.", flush=True)

    with TemporaryDirectory() as temporary:
        project = Path(temporary) / "research"
        shutil.copytree(ROOT, project, ignore=shutil.ignore_patterns("__pycache__"))
        for program in ("benchmark.py", "common_phase.py", "cube_windows.py"):
            run(project, "shell", program)
        for name in ("shells", "wall", "cube_windows"):
            compare(project, f"shell/{name}.json")

        run(project, "goldbach", "catalog_free.py", "--archive", "v12_reference_digests.json")
        run(project, "goldbach", "bilateral_cube.py")
        run(project, "goldbach", "clock_moments.py")
        for filename in ("goldbach_receipt", "bilateral_receipt", "moment_receipt"):
            compare(project, f"goldbach/{filename}.json")

        run(project, "erh", "character_checks.py")
        compare(project, "erh/character_receipt.json")

        run(project, "blocks/replay", "crest_schur.py", "--output", "crest23.json")
        compare(project, "blocks/replay/crest23.json")
        run(project, "blocks/replay", "check_final.py")
        for receipt in sorted((project / "blocks").glob("multiscale_*.json")):
            run(project, "blocks/replay", "multiscale.py", "check", "../" + receipt.name)
    print("All headline replay checks passed.")


if __name__ == "__main__":
    main()
