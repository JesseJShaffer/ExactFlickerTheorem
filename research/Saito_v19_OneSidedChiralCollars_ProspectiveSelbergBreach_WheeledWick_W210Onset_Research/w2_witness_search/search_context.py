"""Shared locations for standalone prospective witness discovery."""
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'w2'))
RESULTS = Path(os.environ.get('SAITO_FACE_RESULTS', 'face-search-results')).resolve()
RESULTS.mkdir(exist_ok=True, parents=True)


def output(name):
    return str(RESULTS / name)
