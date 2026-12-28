"""Run the paper examples in a temporary directory. No network or model data."""
from pathlib import Path
import os,sys,shutil,tempfile,subprocess
if not __debug__:raise RuntimeError('Enable Python assertions')
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as td:
    work=Path(td)
    for path in here.iterdir():
        if path.suffix in ('.js','.py','.packet') and path.name!='run.py':
            shutil.copyfile(path,work/path.name)
    for path in sorted(work.iterdir()):
        if path.suffix not in ('.py','.js'):continue
        cmd=['node'] if path.suffix=='.js' else [sys.executable,'-I','-B','-X','utf8']
        print('===',path.name,'===',flush=True)
        p=subprocess.run(cmd+[path.name],cwd=work,env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1'),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(p.stdout.decode('utf8','replace').replace('\r\n','\n').strip(),flush=True)
        p.check_returncode()
    for path in here.glob('*.packet'):
        assert path.read_bytes()==(work/path.name).read_bytes()
print('All checks passed.')
