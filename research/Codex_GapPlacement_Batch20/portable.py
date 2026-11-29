"""Copy only the packets and stdlib verifier into an empty directory and replay."""
from common20 import *
from tempfile import TemporaryDirectory
from shutil import copyfile
def run():
    names=['t3_m4_lean_cert','t3_lean_champions_pack','t3_deep_desert_cert']
    with TemporaryDirectory(dir=HERE) as tmp:
        path=Path(tmp);copyfile(HERE/'verify_cert.py',path/'verify_cert.py')
        for n in names:copyfile(HERE/(n+'.json'),path/(n+'.json'))
        exe='/usr/bin/python3'
        cmd=[exe,'-I','-B','verify_cert.py']
        proc=subprocess.run(cmd+[n+'.json' for n in names],cwd=path,capture_output=True,check=True,text=True)
        counts={n:int(row.split()[-1]) for n,row in zip(names,proc.stdout.splitlines())}
        assert len(proc.stdout.splitlines())==3 and all(counts[n]==len(read(path/(n+'.json'))['records']) for n in names)
        bad=read(path/(names[0]+'.json'));bad['records'][0]['debit'][0]+=1
        (path/'tampered.json').write_text(json.dumps(bad))
        test=subprocess.run(cmd+['tampered.json'],cwd=path,capture_output=True,text=True)
        assert test.returncode and 'AssertionError' in test.stderr
    return dict(verified=counts,isolated_stdlib=True,one_unit_debit_mutation_rejected=True)
if __name__=='__main__':save('t3_portable.json',run())
