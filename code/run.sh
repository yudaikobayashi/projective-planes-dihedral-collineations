#!/bin/bash
# All checks; outputs go to out/, compare with expected/. Python 3, standard library only. Runs at Idle priority on Windows.
set -e
cd "$(dirname "$0")"
mkdir -p out
python idle.py forms.py       > out/forms.out        # Hilbert symbols and rational forms: self-test
python idle.py kplus.py       > out/kplus.out        # forms over Q(zeta_p)^+: self-test, splitting criteria
python idle.py dyadic.py      > out/dyadic.out       # dyadic facts (formal even case, Remark 6.3), mod 8
python idle.py thm_a.py       > out/thm_a.out        # Theorem A, Corollary A1, Theorem A''
python idle.py thm_b.py       > out/thm_b.out        # Theorem B (odd); formal even case; type (iv)
python idle.py two_groups.py  > out/two_groups.out   # Theorems C3, C4, C5, C7
python idle.py lists.py       > out/lists.out        # lists of affected orders n <= 1000
python idle.py pg_dihedral.py > out/pg_dihedral.out  # PG(2, q): Lemma D exactly, Theorems A, B; negative controls
python idle.py pg_groups.py   > out/pg_groups.out    # PG(2, q): Z4, Q8, Dic_p, D4; negative controls
for f in out/*.out; do
  if cmp -s <(tr -d '\r' < "$f") <(tr -d '\r' < "expected/$(basename "$f")"); then echo "$(basename "$f"): same as expected"; else echo "$(basename "$f"): DIFFERS from expected"; fi
done
