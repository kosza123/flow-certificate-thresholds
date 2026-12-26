#!/usr/bin/env python3
"""Turn nonnegative rational WT matrices into a Lean 4 kernel certificate.

The generator is not trusted by Lean. It emits data and closed propositions. Both
the data checks and the inequalities are reduced by the Lean kernel itself.
The integer rows are little-endian arrays of fixed-width binary digits.
"""
import argparse
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import re


def matrix(file):
    rows = [[Q(v.strip()) for v in line.strip().split(',')]
            for line in file.read_text().splitlines() if line.strip()]
    if not rows or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError(f'{file}: expected nonempty rectangular matrix')
    if any(v < 0 for row in rows for v in row):
        raise ValueError(f'{file}: negative entry')
    return rows


def integral(rows):
    den = lcm(*(x.denominator for row in rows for x in row))
    return den, [[int(den*x) for x in row] for row in rows]


def packed(rows):
    width = max(1, max(x.bit_length() for row in rows for x in row))
    mask = (1 << width) - 1
    code = [sum(x << (width*j) for j, x in enumerate(row)) for row in rows]
    if any(((v >> (width*j)) & mask) != x
           for v, row in zip(code, rows) for j, x in enumerate(row)):
        raise ArithmeticError('packing error')
    return width, mask, code


def array_code(rows, name, vector=False):
    width, mask, code = packed(rows)
    if vector:
        return f'def {name} (j : Nat) : Nat := (0x{code[0]:x} >>> ({width}*j)) &&& {mask}'
    cases = '\n'.join(f'  | {i} => 0x{v:x}' for i, v in enumerate(code))
    return f'''def {name}Rows : Nat → Nat
{cases}
  | _ => 0
def {name} (i j : Nat) : Nat := ({name}Rows i >>> ({width}*j)) &&& {mask}'''


def parse_bound(s):
    if re.fullmatch(r'[0-9]+\.[0-9]+', s):
        whole, frac = s.split('.')
        a, b = int(whole+frac), 10**len(frac)
    elif re.fullmatch(r'[0-9]+/[0-9]+', s):
        a,b = map(int,s.split('/'))
    else:
        raise ValueError('use positive decimal or numerator/denominator')
    if min(a,b) <= 0:
        raise ValueError('expected positive bound')
    return a,b



def margin_proof(n, offmin, chunk_size):
    statement=f'''/-- Cross-multiplied uniform slack outside the forced central equality. -/
theorem margin : ∀ j ≤ 2*d.n,
    d.mass + (if j = d.n then 0 else {offmin}) ≤ d.cross j := by'''
    if chunk_size == 0 or chunk_size >= 2*n+1:
        return statement+'\n  decide +kernel'
    parts = ['''private theorem append_ranges {P : Nat → Prop} {a b : Nat}
    (left : ∀ j < a, P j) (right : ∀ j < b, P (a+j)) :
    ∀ j < a+b, P j := by
  intro j hj
  by_cases h : j < a
  · exact left j h
  · have ha : a ≤ j := Nat.le_of_not_gt h
    have hh := Nat.add_sub_of_le ha
    have h' := right (j-a) (Nat.lt_of_add_lt_add_left (show a+(j-a) < a+b by rw [hh]; exact hj))
    rw [hh] at h'
    exact h'

''', f'''private abbrev ok (j : Nat) : Prop :=
  d.mass + (if j = d.n then 0 else {offmin}) ≤ d.cross j
''']
    proofs = ''
    for a in range(0, 2*n+1, chunk_size):
        b = min(chunk_size, 2*n+1-a)
        term = f'({a} + j)' if a else 'j'
        name = f'check{a}'
        parts.append(f'private theorem {name} : ∀ j < {b}, ok {term} := by decide +kernel')
        proofs = f'(append_ranges {proofs} {name})' if proofs else name
    parts.append(statement)
    parts.append(f'  intro j hj\n  exact {proofs} j (Nat.lt_succ_of_le hj)')
    return '\n'.join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--coeff', default='1.889823415892')
    parser.add_argument('--ratio', default='1.7386127')
    parser.add_argument('--cutoff', type=int, default=30)
    parser.add_argument('--c',help='exact trial coefficient')
    parser.add_argument('--r',help='exact trial scale')
    parser.add_argument('--trial-only',action='store_true',help='omit generic b and cutoff checks')
    parser.add_argument('--chunk', type=int, default=0, help='max knots per proof (0 = all)')
    parser.add_argument('--namespace', default='Sidon')
    parser.add_argument('-o','--output',type=Path, default=Path('Finite.lean'))
    args = parser.parse_args()
    folder = args.folder
    if args.chunk < 0:
        raise ValueError('negative chunk size')
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9]*(?:\.[A-Za-z][A-Za-z0-9]*)*',args.namespace):
        raise ValueError('invalid namespace')
    G = matrix(folder/'G.txt')
    H = matrix(folder/'H.txt')
    P = matrix(folder/'p.txt')
    ups = Q((folder/'upsilon.txt').read_text().strip())
    k, n = len(G), len(G[0])
    if len(P) != 1 or len(P[0]) != k or len(H) != k or len(H[0]) != 3*n or ups <= 0:
        raise ValueError('incorrect shape or nonpositive upsilon')
    pd,p = integral(P)
    xd,x = integral([[v*(ups/n) for v in row] for row in G])
    yd,y = integral(H)
    cn,cd = parse_bound(args.coeff)
    rn,rd = parse_bound(args.ratio)
    t = args.cutoff
    if t<1:
        raise ValueError('invalid cutoff')
    # The following calculations aid inspection. Lean checks the data from scratch.
    mass = pd*xd*yd
    slack = [sum(pi*sum(a*b for a,b in zip(u,v[j:j+n]))
                 for pi,u,v in zip(p[0],x,y))-mass for j in range(2*n+1)]
    smin = min(slack)
    if smin < 0:
        raise ValueError(f'negative slack at j={slack.index(smin)}')
    offmin, at = min((value, j) for j, value in enumerate(slack) if j != n)
    op = '' if args.namespace.split('.')[0]=='Sidon' else 'open Sidon\n'
    trial = ''
    if args.c or args.r or args.trial_only:
        if not (args.c and args.r):
            raise ValueError('pass --c and --r')
        uc,vc=parse_bound(args.c)
        ur,vr=parse_bound(args.r)
        trial = f'''theorem ar : d.an * {ur} * {vc} ≤ d.ad * {vr} * {uc} := by
  decide +kernel

theorem br : d.bn * {vc} * {vr} ≤ d.bd * {uc} * {ur} := by
  decide +kernel

#print axioms ar
#print axioms br
'''
    text = f'''import Basic

/- Generated by generate.py. Packed binary digits, least significant column first.
   Original upsilon = {ups}. Each x digit represents δG times xd with δ = upsilon/n.
   Each y digit represents H times yd. The middle plateau forces zero slack at j=n. -/
{op}namespace {args.namespace}

set_option maxHeartbeats 0
set_option maxRecDepth 8192

{array_code(p,'probs',True)}

{array_code(x,'windows')}

{array_code(y,'tables')}

def d : Data :=
  {{ n := {n}, k := {k}, pd := {pd}, xd := {xd}, yd := {yd},
    p := probs, x := windows, y := tables }}

{margin_proof(n, offmin, args.chunk)}

theorem knot_bound : ∀ j ≤ 2*d.n, d.mass ≤ d.cross j := by
  intro j hj
  exact Nat.le_trans (Nat.le_add_right _ _) (margin j hj)

theorem center : d.cross d.n = d.mass := by decide +kernel

theorem margin_attained :
    {at} ≤ 2*d.n ∧ {at} ≠ d.n ∧ d.cross {at} = d.mass + {offmin} := by
  decide +kernel

theorem valid : d.Valid where
  npos := by decide +kernel
  kpos := by decide +kernel
  pdpos := by decide +kernel
  xdpos := by decide +kernel
  ydpos := by decide +kernel
  psum := by decide +kernel
  xsum := by decide +kernel
  middle := by decide +kernel
  knots := knot_bound
  ypos := by decide +kernel
  xpos := by decide +kernel

{trial}
theorem coeff_bound : 4 * d.an * d.bn * {cd}^2 < {cn}^2 * d.ad * d.bd := by
  decide +kernel

theorem ratio_bound : d.bn * d.ad * {rd}^2 < {rn}^2 * d.an * d.bd := by
  decide +kernel

theorem cutoff_bound : 4 * ({rd} + {rn})^2 < {t} * {rd}^2 := by
  decide +kernel

#print axioms margin
#print axioms center
#print axioms margin_attained
#print axioms valid
#print axioms coeff_bound
#print axioms ratio_bound
#print axioms cutoff_bound

end {args.namespace}
'''
    if args.trial_only:
        text = text[:text.index('theorem coeff_bound')] + text[text.index('#print axioms margin'):text.index('#print axioms coeff_bound')] + '\nend ' + args.namespace + '\n'
    args.output.write_text(text)


if __name__ == '__main__':
    main()
