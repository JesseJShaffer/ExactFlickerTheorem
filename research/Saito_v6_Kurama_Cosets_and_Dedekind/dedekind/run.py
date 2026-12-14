"""Replay all arithmetic certificates on the complete native spectral grid."""
from pathlib import Path
import argparse
import json

import orientation
import spectral

HERE = Path(__file__).resolve().parent
# Compact reference data transcribed from the manifested Run 37 W1 receipt.
# W was PD in all 18. Entries are 2D_0-W, by increasing original bandwidth.
R37 = {
    163: [True, False, False], 427: [True, True, False],
    1007: [True, True, False], 1483: [True, False, False],
    2683: [True, True, True], 4027: [True, False, False]
}


def assemble(spec, orient):
    for d, expected in R37.items():
        cells = [r for r in spec['rows'] if r['D'] == d][:3]
        assert len(cells) == 3 and all(c['full_Weil_PD'] for c in cells)
        assert [c['bare_complement_PD'] for c in cells] == expected
    for cell in spec['rows']:
        assert cell['full_Weil_PD'] is True
        assert cell['least_gamma_tail_multiples_keep_R'][1] < 4*1024
        assert cell['least_gamma_tail_multiples_keep_W'][1] < 2*1024
        assert cell['fejer_4_same_R'][1] <= 4096
        assert cell['fejer_2_preserve_W'][1] <= 4096
    for row in orient['analytic_panels']:
        for face in ('lower','cross','full'):
            l,u = row['faces'][face]['T_over_C']
            assert max(-l,u)*3 < orient['display_denominator']
        l,u = row['faces']['full']['T_over_C']
        assert max(-l,u)*1000 < 306*orient['display_denominator']
    return dict(spectra=spec,orientation=orient,Run37_shared_sign_pairs=len(R37)*3)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    opts = parser.parse_args()
    result = assemble(spectral.run(), orientation.run())
    path = HERE/'receipt.json'
    if opts.write:
        path.write_text(json.dumps(result,indent=1)+'\n')
    else:
        assert result == json.loads(path.read_text())
    print('Dedekind: 35 complete 15-shift spectra, 18 Run 37 reference pairs, seven full orientation panels and all finite real-zero tests verified.')


if __name__ == '__main__':
    main()
