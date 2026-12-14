"""Export source-only SDP instances or reprice an external exact certificate."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'w2'))
from cone_plugin import info,verify
if __name__=='__main__':
    n,b=map(int,sys.argv[1:3])
    if len(sys.argv)==4:
        print(json.dumps(verify(n,b,json.loads(Path(sys.argv[3]).read_bytes()))))
    else:
        print(json.dumps(info(n,b)[1],separators=(',',':')))
