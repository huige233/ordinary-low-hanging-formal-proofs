"""Rebuild a topic's exact certificates and check its Lean statements when present."""

import argparse
import os
from importlib.metadata import version
from pathlib import Path
import subprocess
import sys

import z3


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'


def run_python(folder, *arguments):
    environment = dict(os.environ)
    environment.pop('PYTHONOPTIMIZE', None)
    subprocess.run([sys.executable, '-X', 'utf8', '-B', *arguments], check=True, cwd=ROOT / folder, env=environment)


def run_lean(executable, filename):
    executable = str(Path(executable).resolve()) if Path(executable).is_file() else executable
    result = subprocess.run([executable, '--version'], cwd=LEAN, check=True, capture_output=True, text=True)
    if 'version 4.28.0,' not in result.stdout:
        raise RuntimeError(f'Lean 4.28.0 required, found {result.stdout.strip()}')
    print(result.stdout.strip(), flush=True)
    subprocess.run([executable, '-DwarningAsError=true', filename], cwd=LEAN, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('topic', choices=('all', 'kinetics', 'spectroscopy', 'calibration', 'process'), default='all', nargs='?')
    parser.add_argument('--lean', default='lean', metavar='EXE', help='Lean 4.28.0 executable or elan shim')
    parser.add_argument('--check-source', action='store_true', help='compare the 26 extinction coefficients with the OMLC website')
    args = parser.parse_args()
    if args.check_source and args.topic not in ('all', 'spectroscopy', 'calibration'):
        parser.error('--check-source belongs to the calibrated spectroscopy example')
    if version('z3-solver') != '4.15.4.0' or z3.get_version() != (4, 15, 4, 0):
        parser.error('Install requirements.txt to use the certified Z3 version')
    if args.topic in ('all', 'kinetics'):
        print('== Four-read kinetic design ==', flush=True)
        run_python('kinetics', 'verify.py')
    if args.topic in ('all', 'spectroscopy'):
        print('== Spectral recovery and Lorentzian grid ==', flush=True)
        run_lean(args.lean, 'SharpRecovery.lean')
        run_python('spectroscopy', 'verify.py')
    if args.topic in ('all', 'spectroscopy', 'calibration'):
        print('== Tabulated aqueous spectra ==', flush=True)
        source_flag = ['--check-source'] if args.check_source else []
        run_python('calibration', 'verify.py', *source_flag)
        run_python('calibration', 'estimate.py', '--example')
    if args.topic in ('all', 'process'):
        print('== Consecutive reaction and quench allocation ==', flush=True)
        run_lean(args.lean, 'ProcessCover.lean')
        run_python('process', 'verify.py')
    print('Verification passed.', flush=True)


if __name__ == '__main__':
    main()
