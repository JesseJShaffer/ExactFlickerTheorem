"""Run the dense range twice with independently seeded, bounded interpreters."""
from pathlib import Path
from hashlib import sha256
import json
from verify_replay import sources
import subprocess
import sys
import os

HERE=Path(__file__).resolve().parent


def fresh(seed):
    return subprocess.check_output([sys.executable,'-B','check_signed_prefix.py'],
        cwd=HERE,env=dict(os.environ,PYTHONHASHSEED=str(seed)),timeout=150)


if __name__=='__main__':
    assert __debug__
    def hashes():
        return {**sources(),**{p.name:sha256(p.read_bytes()).hexdigest()
            for p in [HERE/'check_signed_prefix.py',HERE/'verify_prefix.py']}}
    before=hashes()
    data=fresh(0)
    assert data==fresh(17) and before==hashes()
    assert json.loads(data)['all_checks_ok']
    (HERE/'receipt_signed_prefix.json').write_bytes(data)
    record=dict(sources=before,byte_identical=True,sha256=sha256(data).hexdigest(),hash_seeds=[0,17])
    (HERE/'prefix_audit.txt').write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
    print(record['sha256'])
