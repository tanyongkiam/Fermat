**Disclaimer:** This is a fork of the [HOL Light proof](https://github.com/hol-light-family/Fermat) with small edits for loading it on [Candle](https://github.com/CakeML/candle). These edits are rebased directly onto upstream and force-pushed, so please do not rely on the commit history.

# Fermat's Last Theorem in HOL Light

A formal proof of Fermat's Last Theorem in
[HOL Light](https://github.com/jrh13/hol-light):

```
|- forall n x y z.
     3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
     ==> ~(x EXP n + y EXP n = z EXP n)
```

for natural numbers `n`, `x`, `y`, `z` (`FERMAT_LAST_THEOREM` in
`FLT/fermat_last_theorem.ml`). The theorem has no
hypothesis, and the proof assumes nothing beyond the three axioms of HOL Light (`ETA_AX`,
`SELECT_AX`, `INFINITY_AX`): no axiom is added and no theorem is taken on trust.

<a href="https://hol-light.github.io/benchmark-results/"><img src="https://img.shields.io/badge/hol%20light%20benchmark-8A2BE2" alt="Proofs are continuously checked by HOL Light Benchmarks" /></a>

## Loading the proof

You need HOL Light at commit `c5a0d88b` or later, built in the usual way so that it has its
script `hol.sh`. This repository holds only its own files. The 180 files of HOL Light's
library that the proof reads are loaded from HOL Light itself: HOL Light looks for a file
first in the current directory and then in its own, so it must be started in the root of
this repository.

The recommended way loads the proof while HOL Light starts:

```
cd Fermat
HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
```

`init.ml` loads HOL Light and then `check.ml`, which loads the proof (`make.ml`) and prints
the theorem, the number of its hypotheses and the axioms of the session. While the load
runs, HOL Light prints the progress lines of its provers (several hundred thousand of them)
but not the theorems. It takes about four hours and 7 GB of memory
(on the machine where the proof was made: OCaml 5.4.0, bytecode, one core).
The load has also been run on OCaml 4.14 and on OCaml 4.05 with camlp5 7.10.
At its end it prints

```
FERMAT_LAST_THEOREM =
  |- forall n x y z.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)
hypotheses of the theorem: 0
axioms of the session: 3
  |- exists f. ONE_ONE f /\ ~ONTO f
  |- forall P x. P x ==> P ((@) P)
  |- forall t. (\x. t x) = t
```

and you are at the prompt of HOL Light with the whole proof loaded: `FERMAT_LAST_THEOREM`
and every theorem under it can be used as in any session. If the load fails, the prompt
appears as well, with an error in the place of these lines. For a batch run give HOL Light
an empty standard input (`... /path/to/hol-light/hol.sh < /dev/null`); it then exits when
the load has ended.

The proof can also be loaded from a running session of HOL Light that was started in the
root of this repository:

```
loadt "check.ml";;
```

The result is the same, but this way needs much more memory (30 GB at its peak
against 7): while the toplevel of OCaml evaluates one phrase, here the load of the
whole proof, its type checker keeps a log that is released only when the phrase ends.

## The proof in brief

**The proof** follows the strategy of Wiles; `doc/PROOF.md` goes through it block by block.

1. The exponents 4 and 3 (`FLT4_INT`, HOL Light's `Library/pythagorean.ml`; `FLT_3_REGULAR`,
   `FLT/flt_regular_three.ml`) leave a prime exponent `p >= 5`
   (`FERMAT_PRIME_EXPONENT`, `FLT/fermat_reduction_sqf.ml`).
2. A solution gives a Frey curve, a semistable elliptic curve (`frey_curve_int`,
   `Elliptic/freypkg.ml`).
3. The curve is modular (`EC_SEMISTABLE_MODULAR_A3_A5`, `FLT/fermat_reduction_sqf.ml`): by the
   theorem of Langlands and Tunnell for its 3-torsion (`LANGLANDS_TUNNELL_SEMISTABLE`,
   `FLT/ml_q_rmtype.ml`), by modularity lifting at 3 and at 5 (`MODULARITY_LIFTING_SEMISTABLE_3` and
   `MODULARITY_LIFTING_SEMISTABLE_3_5`, `FLT/ml_frame_top2.ml`) and by the switch from 3 to 5
   (`EC_THREE_FIVE_SWITCH_CURVE_MULT`, `FLT/ecswitch.ml`).
4. Its `p`-torsion is irreducible (`MAZUR_FREY_SMALL`, `FLT/mazur_frey_small.ml`;
   `MAZUR_FREY_OF_STEP_THREE`, `FLT/mg_mazur_of_step_three.ml`).
5. Level lowering gives a nonzero cusp form of weight 2 on `Gamma_0(2)` (`FREY_LEVEL_LOWERING`,
   `FLT/mg_ribet_join.ml`), and there is none (`S2_GAMMA0_2`, `FLT/mf_gamma0.ml`).

**What is different** from the proofs in print and from "Fermat's Last Theorem in Lean 4",
a proof in Lean 4 from which part of this proof was ported (`doc/DIFFERENCES.md`):

- *No scheme theory.* A curve is its function field, a Jacobian is the group of divisor
  classes of degree 0 (`curve_pic0`, `FLT/curvedivisor.ml`), a reduction is a map of places
  (`GOOD_REDUCTION_PLACE_MAP`, `FLT/curvegoodplace.ml`), a finite flat group scheme is a
  Hopf algebra with its points (`flat_galois_module`, `FLT/finflat.ml`). No scheme, sheaf
  or Neron model is defined.
- *Shortcuts in the theorem of Langlands and Tunnell.* The form over the sextic field is a
  theta series (`LT_DIHEDRAL_FORM`, `FLT/ltdihedralform.ml`); the two cyclic descents use a
  trace formula on the cusp forms alone (`LT_DESCENT_STAR`, `FLT/cbd_descent_star.ml`);
  there is no base change to a cubic field that is not Galois and no form on `GL3`: the
  form of weight one is found on `GL2` over the rationals (`LANGLANDS_TUNNELL_WEIGHT_ONE_FORM`,
  `FLT/mg_s_ltjoin.ml`), with Rankin's estimate proved by Bessel's inequality
  (`RANKIN_ESTIMATE_GEN`, `Modular/hecke_mean_square.ml`).
- *A narrower modularity theorem:* only for the semistable curves with trace 0 at a good 3
  and trace 2 or -2 at a good 5 (the Frey curve is one), through levels that no square of
  a prime other than the residue prime divides.
- *Modularity lifting on rings generated by traces* (`MODULARITY_LIFTING_MINIMAL_LEVEL`,
  `FLT/ml_rt_min.ml`): no universal deformation ring; the flat condition by Hopf algebras and a
  ramification bound.
- *Irreducibility:* up to 13 by Kummer's theorem for regular primes (`FLT_REGULAR`,
  `FLT/flt_regular.ml`); from 17 on by the third step of Mazur's argument
  (`ST3_STEP_THREE`, `FLT/mg_step_three.ml`) with a bound modulo powers of one prime: no
  Eisenstein quotient and no theorem of Mordell and Weil.
- *Level lowering without Shimura curves:* Mazur's principle, and a patching argument for
  the primes that are 1 modulo `p` (`LEVEL_LOWERING_UNRAMIFIED_PRIME`, `FLT/ml_q_llq.ml`).

**Size.** The top file loads 3,017 files with 4.67 million lines: 2,837 files of this
repository (4.04 million lines; `doc/LAYOUT.md`) and 180 files of HOL Light's own library.
The top theorem depends on 3.71 million lines of definitions and proofs.

## Independent re-checking

`holtrace/` re-checks the whole proof with [HOLTrace](https://holtrace.cr.yp.to/) (D. J. Bernstein):
one session of HOL Light loads the proof while a tracer records the inferences of the kernel, cut
into 20 segments (6.4 GB, 207,528,356 inferences). HOLTrace's C checker, which is independent of HOL
Light, verified every segment; one fresh session of HOL Light with its kernel unchanged replayed all
segments through that kernel and restored `FERMAT_LAST_THEOREM` without hypotheses, with the
statement above as parsed in that session, and with the three axioms only; a link check without HOL
Light joined the segments for the C checker. Method, results and the command to repeat it:
`holtrace/README.md`.

## What is in the repository

- `FLT/`: the files of the proof itself (2,589 files); 1,229 of them are cut down to
  what the top theorem depends on, the others are whole. `FLT/fermat_last_theorem.ml` is
  the top file; its head comment is an outline of the proof.
- `Elliptic/`, `Library/`, `Algebra/`, `Modular/`, `ANT/`, `Multivariate/`, `100/`: library
  files that the proof reads and that HOL Light does not have (245 files), whole. They stand
  at the paths that they would have in HOL Light.
- `make.ml` loads the proof; `check.ml` loads it and prints the theorem, its hypotheses and
  the axioms; `init.ml` does the same while HOL Light starts.
- `holtrace/`: the scripts that re-check the whole proof with HOLTrace, and their results;
  see `holtrace/README.md`.
- `doc/PROOF.md`: the structure of the proof, block by block, with the names of the main
  theorems and their files. `doc/DIFFERENCES.md`: how the proof differs from the proof in
  Lean 4 from which part of it was ported and from the proofs in print. `doc/LAYOUT.md`:
  the directories and the groups of files. The tables that these texts cite stand beside
  them in `doc/`; `doc/timing.tsv` has the time of every file in a load.

## Licence

The licence is that of HOL Light: see `LICENSE`.
