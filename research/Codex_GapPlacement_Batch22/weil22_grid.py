"""Joint character-anchor and physical chiral totals of the Weil prime-power atom stream."""
import hashlib
import json
from math import lcm
from weil22_build import HERE
from weil22_check import DS, atoms
import numpy as np

def run(replay=False):
    results = {}
    for h in (27720,360360,12252240):
        n, _, _, characters, _ = atoms(h)
        base_wave, slot = np.divmod(n,27720)
        frame = {}
        for disc in DS:
            anchor = lcm(27720,abs(disc))
            wave, phase = np.divmod(n,anchor)
            assert np.array_equal(n%abs(disc),(base_wave*(27720%abs(disc))+slot)%abs(disc))
            assert np.array_equal(phase%abs(disc),n%abs(disc))
            prefix = n < anchor
            assert np.array_equal(prefix,wave==0)
            sections = []
            for selected in (prefix,~prefix):
                box = []
                for lane in range(4):
                    hits = selected & (n%4==lane)
                    box.append([int(hits.sum()),int(characters[disc][hits].sum())])
                sections.append(box)
            assert sum(entry[0] for group in sections for entry in group)==len(n)
            assert sum(entry[1] for group in sections for entry in group)==int(characters[disc].sum())
            frame[str(disc)]=dict(joint_anchor=anchor, joint_wave_last=int(wave[-1]),
                                 prefix_tail_physical_mod4_count_and_signed=sections)
        results[str(h)]=frame
    path=HERE/"weil22_grid.json"
    data=(json.dumps(results,sort_keys=True,indent=2)+"\n").encode()
    if replay:
        assert path.read_bytes()==data
    else:
        path.write_bytes(data)
    print(path.name,hashlib.sha256(data).hexdigest(), flush=True)

if __name__=="__main__":
    import sys
    run("--replay" in sys.argv)
