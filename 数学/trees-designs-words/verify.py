"""Build a topic, print its Lean theorems and axioms, and run its independent check."""

import argparse
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
TOPICS = {
    '1': ('01-caterpillars', 'caterpillars', ['Five', 'Thick', 'Thin', 'CyclotomicOrder'], [
        'FourSpine.thick_five_reconstruct',
        'FourSpine.thick_seven_reconstruct',
        'FourSpine.Cyclotomic.imbalance_sq_of_ordinary',
        'FourSpine.Cyclotomic.three_leaf_alternative',
        'FourSpine.Moment.second_moment',
        'FourSpine.five_coefficients_same_side',
        'FourSpine.four_spine_reconstruction',
        'FourSpine.Thin.two_evaluations_iff',
        'FourSpine.Thin.equal_middle_reconstruct',
        'FourSpine.Census.reconstruct_up_to_one_hundred',
    ], 'census.py'),
    '2': ('02-steiner', 'steiner', ['Steiner27'], [
        'Steiner27.design_is_steiner',
        'Steiner27.every_three_point_deletion',
        'Steiner27.every_ordering_has_partitioned_suffix',
        'Steiner27.nonsequenceable_STS27',
    ], 'search.py'),
    '4': ('04-reversal', 'reversal', ['Index'], [
        'Reversal4.ochem_avoids_iff',
        'Reversal4.five_avoidable',
        'Reversal4.four_letters_by_thirty',
        'Reversal4.sharp29_any_extension',
        'Reversal4.four_letter_prefix_threshold',
        'Reversal4.avoidability_index_five',
    ], 'lower_certificate.py'),
}


def run(command, directory, input_text=None):
    result = subprocess.run(command, cwd=directory, input=input_text, encoding='utf-8',
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise SystemExit(result.returncode)
    return result.stdout.strip()


def verify(topic, record):
    folder, name, modules, theorems, check = TOPICS[topic]
    directory = ROOT / folder
    version = run(['lake', 'env', 'lean', '--version'], directory)
    run(['lake', 'build'], directory)
    source = [f'import {module}' for module in modules]
    for theorem in theorems:
        source.extend([f'#check {theorem}', f'#print axioms {theorem}'])
    lean = run(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'], directory,
               '\n'.join(source) + '\n')
    check_output = run([sys.executable, '-I', '-X', 'utf8', check], directory)
    report = (f'Topic {topic} | {folder}\n{version}\n\n'
              f'lake build\nexit status 0\n\n'
              f'lake env lean -DwarningAsError=true --stdin\n{lean}\nexit status 0\n\n'
              f'python {check}\n{check_output}\nexit status 0\n')
    if record:
        output = ROOT / 'records' / f'{name}.txt'
        output.parent.mkdir(exist_ok=True)
        output.write_text(report, encoding='utf-8', newline='\n')
    print(report, end='')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--topic', choices=[*TOPICS, 'all'], default='all')
    parser.add_argument('--record', action='store_true', help='Save verified outputs in records/.')
    args = parser.parse_args()
    sys.stdout.reconfigure(encoding='utf-8')
    sys.stderr.reconfigure(encoding='utf-8')
    for selected in TOPICS if args.topic == 'all' else [args.topic]:
        verify(selected, args.record)
