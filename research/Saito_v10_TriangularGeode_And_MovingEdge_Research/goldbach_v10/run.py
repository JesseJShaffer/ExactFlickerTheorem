"""Regenerate the Goldbach lane entirely from integer/rational source inputs."""
from pathlib import Path
import json
import sys
from shared import compile_run,E,TAG
from tuple_bounds import tuples
from joint_allocation import derive as joint
from main_thresholds import derive as thresholds
from checks import check_receipt

HERE=Path(__file__).resolve().parent

def main():
    result=dict(evidence_class=TAG,
        joint_allocation=joint(),consecutive_tuples=tuples(E),
        physical_census=json.loads(compile_run('census')),main_thresholds=thresholds(),
        source_scope='v9 density exact inputs and Run38 [3,M) physical OMC6 carrier; new joint-band union and two-arm moment census')
    check_receipt(result)
    return result

if __name__=='__main__':
    result=main();body=json.dumps(result,sort_keys=True,indent=2)+'\n';path=HERE/'receipt.json'
    if '--write' in sys.argv:path.write_text(body)
    else:assert path.read_text()==body
    print('Goldbach v10: joint upper-band certificate, four tuple lengths, full two-arm censuses and canonical main thresholds regenerated.')
