# Sums of two triangular numbers and a pentagonal number

Paper, verification programs and Lean 4 formalization. Status (2026-12-12): proof written
(18 pages); formalized in Lean 4 except for the classical input (see below); not yet read line by
line by a human mathematician. Several AI referee passes (the last on 2026-12-12) found no error
in the proofs. The paper was revised on 2026-12-12 after these passes: Section 6 now follows the
route of the Lean proof, and the related work, the scope of the formalization and the
computations are described more precisely. The Lean file and the check programs are unchanged
since commit 38f665e.

Archived on Zenodo (CC BY 4.0): version 1 is https://doi.org/10.5281/zenodo.24570763; version 2
(commit 38f665e, the Lean file and programs cited in the paper) is
https://doi.org/10.5281/zenodo.24577772; all versions: https://doi.org/10.5281/zenodo.24570762.

## Claimed results

Every `n >= 0` is, with `x, y, z >= 0`:

- `T(x) + T(y) + z(3z-1)/2` (Sun's Conjecture 1.10 for the triple (3,3,5), arXiv:0905.0635);
- `f(x) + y(y+d)/2 + T(z)` for `f = x(3x-1)/2, x(3x+1)/2, x(3x+5)/2` exactly when
  `d <= 17, 7, 3` (odd `d`);
- `T(x) + y(3y-1)/2 + z(3z+1)/2` (OEIS A254574).

Every `n >= 2` is `T(x) + T(y) + z(3z+1)/2` and `T(x) + y(3y-1)/2 + z(3z+1)/2` with `z >= 1`.
Every `n >= 1` is `x(3x-1)/2 + T(r) + T(s)` with `r != s`.

This is 24 of the 407 tuples of Conjecture 1.5 in Sun's arXiv:1502.03056:
`(3,-1,1,d,1,1)` for `d = 1..17`, `(3,1,1,d,1,1)` for `d = 1..7`, `(3,5,1,d,1,1)` for `d = 1,3`,
`(3,e,2,2,2,0)` for `e = -1,1,5,7`, `(3,1,3,-1,1,1)`, `(3,5,3,1,1,1)`, `(3,7,1,1,1,1)`,
`(3,7,3,-1,1,1)`, `(3,-1,2,4,2,2)`.

## Files

- `paper/main.tex`, `paper/main.pdf`: the paper. Build with `/Library/TeX/texbin/pdflatex main.tex` (twice).
  What is new is the alternating sequence of moves and the infinite-order rotation argument
  (Theorems 3.2, 3.3) and its refinement by a change of sign (Lemma 3.7, Theorems 3.8, 3.9);
  the move itself is in Sun (2015) and Cao et al. (2026), and the non-universality half of
  Theorem 1.2 is in Sun (2020).
- `check/finite_range.py`: the one computation the proof uses (2468 cases, `n <= 779`);
  writes and re-verifies `finite_range_certificate.json`.
- `check/thmAB.c`: exhaustive test of Theorems 3.2 and 3.3 on every triple (`cc -O2 -o thmAB thmAB.c && ./thmAB 300000` passed).
- `check/thmCD.c`: the same for Theorems 3.8 and 3.9, including the claim that the moves are the
  linear maps `A`, `B` on the signed triples (`./thmCD 300000` passed: 2.8e8 and 3.2e8 triples).
- `check/all24.py`: brute-force test of the 24 tuples, their membership in Sun's list, and Theorems 1.5, 1.6.
- `check/symmetric.py`: checks the formulas and Table 1 in Step 2 of the proof of Theorem 6.1
  (called Step 5 in the program's comments, after an earlier version of the paper; the proof
  itself is by hand: 21 linear equations in two unknowns).
- `check/ninepoints.py`: a bound from an earlier version of that proof; not used in the paper.
- `check/thmE.c`: exhaustive test of Theorem 6.1 on every primitive triple (`./thmE 150000` passed: 9.8e7 triples).
- `check/dfamily.py`: both directions of Theorem 1.2 for odd `d < 27`.
- `check/classnum.py`: the forms `<1,1,3>` and `<1,3,3>` are alone in their genus (p-neighbours).
- `check/primseed.py`: numerical check of Proposition 4.1.
- `check/e2e_algorithm.py`: runs the algorithm of the proof from an arbitrary first solution.
- `check/sun_tuples_407.json`: Sun's list, parsed from the appendix of arXiv:1502.03056.

## Lean formalization

`lean/TriPent.lean` (Lean `v4.33.1`, mathlib at the revision in `lean/lakefile.toml`):

    cd lean && lake exe cache get && lake env lean TriPent.lean

The last lines of output list the axioms of the twenty main statements: only `propext`,
`Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. Proposition 4.1 of the paper is
not formalized; it enters as the hypotheses `PrimRep133` and `PrimRep113`. Formalized without
hypotheses: Theorems 3.2, 3.3, 3.8, 3.9, 6.1 (`exists_other_residue`, `exists_mixed`,
`exists_residue1_gt`, `exists_high_low`, `exists_good`) and Lemmas 4.2, 6.2 (`seedS`, `seedT`,
`seedSP`). Formalized from the hypotheses: Theorems 1.1, 1.2 (universality), 1.4, 1.5, 1.6 and
Corollary 1.3, that is, all 24 tuples, including the 2468 small cases, which the kernel checks
from an explicit list.

## Classical input

Proposition 4.1 (primitive representation by `x^2+y^2+3z^2` and `x^2+3y^2+3z^2`) rests on the
local-global principle for a genus and on class number one. The references were checked on 2026-11-26 against
bibliographic records and against the way other papers cite the same places: the four journal
references; O'Meara 81:14, 92:2 and 102:5; Cassels p. 129 (representation by a genus, cited so
by Wu and Sun, arXiv:1710.08763). Since 2026-12-13 the reduction step no longer uses the bound
`g11*g22*g33 <= 2D`, which could not be checked against Cassels' book. It uses Minkowski
reduction as proved in Schulze-Pillot's lecture notes (arXiv:2008.12847v2: Theorem 3.4,
Lemma 3.3, Corollary 3.12, Theorem 3.9), which gives `g11*g22*g33 <= (64/27)D`; these four
places were read. Watson's 1972 paper is cited as "see also": its bibliographic data were
confirmed in Crossref, the paper itself was not read. `check/classnum.py` tests the class
numbers independently.

## Not covered

`T + p5 + p5` (same kind), `(3,1,3,-1,1,3)`, `(3,1,2,6,2,0)`, `T + T + p8`, and the original
target A254629: not proved. For the first of these the alternating walk has primitive orbits
without a suitable triple, so the method cannot work as it stands; for the next two no such orbit
was found for `n < 3000`, but we have no proof.

## Literature search (2026-12-12)

The sentence in the introduction that no proof over N of these statements was found rests on
the following search, done on 2026-12-12.

- Bulkhali and Sun, arXiv:2410.14605v3: all results are over Z; its list of proved tuples is the
  list over Z, which does not overlap with the 407 tuples over N.
- Works citing Sun's two papers, from OpenAlex: 8 citing the 2020 paper and 39 citing the 2015
  paper. Titles of all were read, and abstracts of the doubtful ones. None proves a sum of three
  terms universal over N except Cao et al. (arXiv:2606.26035), which the paper cites.
- arXiv (math.NT) searches for pentagonal, polygonal, "universal over" and Sun's conjectures.
- Sun's own arXiv versions: 1502.03056v8 (last updated 2020) and 0905.0635v22 (last updated 2015).
- OEIS: A254574 and A254623 are stated as conjectures; no comment claims a proof.
- The list of 407 tuples in `check/sun_tuples_407.json` was parsed again from arXiv:1502.03056v8
  and agrees; all 24 tuples are in it, and none is among the 56 tuples proved in that paper or the
  10 of its Conjecture 1.2.

Not searched: Google Scholar, MathSciNet, zbMATH, CNKI, and Sun's 2021 book of conjectures. The
published (Springer) version of the 2020 paper was not compared with the arXiv version.
