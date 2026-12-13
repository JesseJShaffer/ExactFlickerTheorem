#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
find . -path ./research/GRH19bStieltjesJacobiAndVPole -prune -o -path ./.lake -prune -o -path ./.git -prune -o -type f \( -name '*.lean' -o -name 'lakefile.toml' -o -path './Tracking/*' -o -path './research/v3_38A_GRH_Boxes_Weil_Survey1_Lab/*' -o -path './Goldbach/Research/*' -o -path './TwinPrimes/Research/*' -o -path './RiemannHypothesis/Research/*' \) -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum
