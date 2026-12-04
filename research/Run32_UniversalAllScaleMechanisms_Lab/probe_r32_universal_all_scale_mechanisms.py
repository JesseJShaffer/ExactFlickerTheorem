"""Run 32. Exact finite measurements and general spectral, mirror and shell identities."""
import ast
import base64
import hashlib
import json
import math
import os
import sys
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path

import numpy as np

if not sys.dont_write_bytecode:
    raise RuntimeError('Run with python3 -B.')
HERE=Path(__file__).resolve().parent
RESEARCH=HERE.parent
ROOT=RESEARCH.parent
sys.path.insert(0,str(next(RESEARCH.glob('Run31_CardanoCubicFussCatalan_*'))))
import probe_r31_cardano_fusscatalan_goldbach_quartic as r31

r30,r29,r28,r27,r26,r25,r24,r23,r22,r21,r20=(
    r31.r30,r31.r29,r31.r28,r31.r27,r31.r26,r31.r25,r31.r24,
    r31.r23,r31.r22,r31.r21,r31.r20)

# OPERATOR32

# CURVATURE32

# SELBERG32

# MIRRORS32

# DRIVER32
