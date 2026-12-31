# SPDX-License-Identifier: Apache-2.0
"""Expand the exact tour witness to Lean kernel proofs.

Run at the repository root with the XZ file as argument. Use --build to run
the generated modules through Lake sequentially, or invoke Lake separately.
For a quick trial, generate --row 279 in a new scratch directory and run
lake env lean on the generated file. --compact discards unused columns.

The generator is outside the proof. Lean verifies the weights against its own
rows and scale data using ATSP.Certificate.Tour.Batch.
"""

import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import subprocess


DIGEST = '00260cb94b81a8923e49378d4c1169fd6ef1805bc7d8b20eebf418248a7dd6fe'
PREFIX = 'ATSP.Certificate.Tour.Replay'
DEFAULT_OUT = Path(*PREFIX.split('.'))
HEADER = """/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Keys
"""
OPEN = """
@[expose] public section
namespace ATSP.Certificate.Tour.Table.Replay

"""
CLOSE = """end ATSP.Certificate.Tour.Table.Replay
"""
SELECT = """private def columns : List Key → ℕ → List Key
  | [],_ => []
  | k::ks,m =>
    let tail := columns ks (m >>> 1)
    if m &&& 1 = 0 then tail else k::tail

"""


def normalize(vector, positions):
    """The first eight digits patch threshold rows. A missing digit means zero."""
    if len(vector) % 2:
        raise ValueError('malformed key and multiplier pair')
    acc = 0
    used = set()
    for key, weight in zip(vector[::2], vector[1::2]):
        if key in used or key not in positions or not 0 <= weight < 1 << 30:
            raise ValueError('malformed or oversized weight')
        used.add(key)
        acc |= weight << (30 * positions[key])
    return hex(acc)


def emit(index, certs, bands, shared, compact):
    if len(certs) != 25:
        raise ValueError('expected 25 threshold cases')
    basis = 'keys'
    if compact:
        used = {k for vector in certs for k in vector[::2]}
        mask = sum(1 << i for i, k in enumerate(shared) if k in used)
        basis = f'(columns keys {mask:#x})'
        shared = [k for k in shared if k in used]
    positions = {k: i for i, k in enumerate(bands + shared)}
    weights = ',\n   '.join(normalize(w, positions) for w in certs)
    return f"""def witness{index:03d} : List ℕ :=
  [{weights}]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
{'private ' if compact else ''}theorem check{index:03d} :
    verifyScale (Scales.rows[{index-1}]'(by rw [Scales.rows_length]; decide))
      {basis} bandKeys witness{index:03d} = true := by decide +kernel

theorem excluded{index:03d} :
    Excluded (Scales.rows[{index-1}]'(by rw [Scales.rows_length]; decide)) :=
  excluded_of_check check{index:03d}

"""


def aggregate(names):
    imports = ''.join(f'public import {PREFIX}.{n}\n' for n in names)
    refs = ',\n    '.join(f'(fun _ => excluded{n:03d})' for n in range(279, 0, -1))
    return HEADER + imports + OPEN + """private def Every (P : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | n+1 => P n ∧ Every P n

private theorem from_every {P : ℕ → Prop} {n : ℕ} (h : Every P n) :
    ∀ i, i < n → P i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [Every] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.1
    · exact ih h.2 _ hlt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem all_excluded : ∀ s ∈ Scales.rows, Excluded s := by
  have check : Every (fun i => ∀ h : i < Scales.rows.length, Excluded (Scales.rows[i]'h)) 279 :=
    ⟨""" + refs + """, True.intro⟩
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  exact from_every check i (by rwa [Scales.rows_length] at hi) hi

""" + CLOSE


def generate(p):
    names, pending = [], []
    with lzma.open(p.witness, 'rt', encoding='utf-8') as f:
        keys = json.loads(next(f))['keys']
        bands, shared = [], []
        for i, key in enumerate(keys):
            if key.split()[0] in ('branch', 'top', 'join', 'trim'):
                bands.append(i)
            else:
                shared.append(i)
        if (len(bands), len(shared)) != (8, 393):
            raise ValueError('unexpected key count')
        for index, line in enumerate(f, 1):
            if p.row and index != p.row:
                continue
            if not pending:
                start = index
            certs = json.loads(line)[1:]
            pending.append(emit(index, certs, bands, shared, p.compact))
            if p.row or len(pending) == p.per_file or index == 279:
                name = f'Block{start:03d}'
                names.append(name)
                header = HEADER + OPEN + (SELECT if p.compact else '')
                source = header + ''.join(pending) + CLOSE
                (p.out / (name + '.lean')).write_text(source, encoding='utf-8')
                pending.clear()
        if index != 279:
            raise ValueError('expected 279 scale rows')
    if p.row is None:
        (p.out / 'All.lean').write_text(aggregate(names), encoding='utf-8')
        names.append('All')
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness', type=Path)
    parser.add_argument('--out', type=Path, default=DEFAULT_OUT)
    parser.add_argument('--row', type=int, choices=range(1, 280), metavar='N',
                        help='Generate just the Nth scale row, numbering from 1.')
    parser.add_argument('--per-file', type=int, default=4)
    parser.add_argument('--compact', action='store_true',
                        help='Omit keys unused in all 25 cases of a row.')
    parser.add_argument('--build', action='store_true',
                        help='Run lake build on one generated module at a time.')
    p = parser.parse_args()
    if not 1 <= p.per_file <= 279:
        parser.error('Choose between 1 and 279 rows per file.')
    if p.build and p.out.resolve() != DEFAULT_OUT.resolve():
        parser.error('Use the default output path with --build.')
    if sha256(p.witness.read_bytes()).hexdigest() != DIGEST:
        parser.error('This generator targets a different witness.')
    if p.out.exists() and any(p.out.iterdir()):
        parser.error('Choose an empty output directory.')
    p.out.mkdir(parents=True, exist_ok=True)
    names = generate(p)
    if p.build:
        for name in names:
            subprocess.run(['lake', 'build', f'{PREFIX}.{name}'], check=True)
    elif p.out.resolve() == DEFAULT_OUT.resolve():
        print(f'Build with lake build {PREFIX}.{names[-1]}')
    else:
        print(p.out / (names[-1] + '.lean'))


if __name__ == '__main__':
    main()
