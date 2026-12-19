(* ========================================================================= *)
(* The naive height of a rational, H(m/n) = max(|m|,|n|) for m/n in lowest  *)
(* terms (defined as a minimum over all representations, like ratfun_height *)
(* for rational functions): basic properties, finiteness of bounded height  *)
(* and the integer Gauss lemma H(z1) H(z2) <= 2 max |w_i| for the roots of  *)
(* w0 Z^2 + w1 Z + w2. The field rational_field and its basic theorems are  *)
(* in Library/rational_field.ml.                                            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Library/fieldtheory.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_qheight_iface = !the_interface;;
let ellport_qheight_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* floor.ml (rational numbers) does not load with type_invention_error. *)

(* Upstream: one phrase, let () = ..., which also restores
   type_invention_error when needs fails. *)
let qheight_floor_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := qheight_floor_tie;;

let RATIONAL_REAL_OF_INT = prove
 (`!n. rational(real_of_int n)`,
  REWRITE_TAC[FORALL_INT_CASES; int_of_num_th; int_neg_th] THEN
  REWRITE_TAC[RATIONAL_NEG_EQ; RATIONAL_NUM]);;

let rat_height = new_definition
 `rat_height x =
        minimal n. ?p q. ~(q = &0) /\ x = real_of_int p / real_of_int q /\
                         abs p <= &n /\ abs q <= &n`;;

(* ------------------------------------------------------------------------- *)
(* Representations, lowest terms and the height of p/q.                      *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_INT_FRAC_EQ = prove
 (`!p q p' q'.
        ~(q = &0) /\ ~(q' = &0)
        ==> (real_of_int p / real_of_int q =
             real_of_int p' / real_of_int q' <=> p * q' = p' * q)`,
  REWRITE_TAC[int_eq; int_mul_th; int_of_num_th] THEN CONV_TAC REAL_FIELD);;

let RAT_HEIGHT_WORKS = prove
 (`!x. rational x
       ==> ?p q. ~(q = &0) /\ x = real_of_int p / real_of_int q /\
                 abs p <= &(rat_height x) /\ abs q <= &(rat_height x)`,
  GEN_TAC THEN REWRITE_TAC[RATIONAL_INT_FRAC; rat_height] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `\n. ?p q. ~(q = &0) /\ x = real_of_int p / real_of_int q /\
                          abs p <= &n /\ abs q <= &n` MINIMAL) THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `num_of_int(abs p + abs q)` THEN
  MAP_EVERY EXISTS_TAC [`p:int`; `q:int`] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_LE_ADD] THEN
  INT_ARITH_TAC);;

let RAT_HEIGHT_LE = prove
 (`!p q. ~(q = &0)
         ==> &(rat_height(real_of_int p / real_of_int q)) <=
             max (abs p) (abs q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0:int <= max (abs p) (abs q)` MP_TAC THENL
   [INT_ARITH_TAC; REWRITE_TAC[GSYM INT_OF_NUM_EXISTS]] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LE; rat_height] THEN
  MATCH_MP_TAC MINIMAL_UBOUND THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`p:int`; `q:int`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[INT_MAX_MAX]);;

let RAT_HEIGHT_LOWEST_TERMS = prove
 (`!x. rational x
       ==> ?p q. &0 < q /\ coprime(p,q) /\
                 x = real_of_int p / real_of_int q`,
  GEN_TAC THEN REWRITE_TAC[RATIONAL_INT_FRAC; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `n:int`] INT_GCD_COPRIME_EXISTS) THEN
  SPEC_TAC(`gcd(m:int,n)`,`g:int`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(q:int = &0) /\ ~(g:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_MUL_LZERO; INT_MUL_RZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `&0:int < q` THENL
   [MAP_EVERY EXISTS_TAC [`p:int`; `q:int`] THEN
    ASM_SIMP_TAC[RATIONAL_INT_FRAC_EQ] THEN INT_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`--p:int`; `--q:int`] THEN
    ASM_SIMP_TAC[RATIONAL_INT_FRAC_EQ; INT_NEG_EQ_0; INT_COPRIME_NEG] THEN
    ASM_INT_ARITH_TAC]);;

let RAT_HEIGHT_COPRIME = prove
 (`!p q. ~(q = &0) /\ coprime(p,q)
         ==> &(rat_height(real_of_int p / real_of_int q)) =
             max (abs p) (abs q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_LE_ANTISYM] THEN
  ASM_SIMP_TAC[RAT_HEIGHT_LE] THEN
  MP_TAC(SPEC `real_of_int p / real_of_int q` RAT_HEIGHT_WORKS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RATIONAL_INT_FRAC] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`rat_height(real_of_int p / real_of_int q)`,`h:num`) THEN
  GEN_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p':int`; `q':int`] THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RATIONAL_INT_FRAC_EQ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(p:int) divides p' /\ (q:int) divides q'` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`coprime(p:int,q)`; `p * q' = p' * q:int`] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o MATCH_MP INT_DIVIDES_LE))] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `p':int = &0` THENL
   [UNDISCH_TAC `p * q' = p' * q:int` THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO; INT_ENTIRE] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

let RAT_HEIGHT_GCD_BOUND = prove
 (`!p q d. ~(q = &0) /\ ~(d = &0) /\
           (!e. e divides p /\ e divides q ==> e divides d)
           ==> max (abs p) (abs q) <=
               abs d * &(rat_height(real_of_int p / real_of_int q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:int`; `q:int`] INT_GCD_COPRIME_EXISTS) THEN
  SUBGOAL_THEN `abs(gcd(p,q)) <= abs(d:int)` MP_TAC THENL
   [ASM_MESON_TAC[INT_GCD_DIVIDES; INT_DIVIDES_LE]; ALL_TAC] THEN
  SPEC_TAC(`gcd(p:int,q)`,`g:int`) THEN GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ENTIRE; DE_MORGAN_THM]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `real_of_int (a * g) / real_of_int (b * g) = real_of_int a / real_of_int b`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_INT_FRAC_EQ; INT_ENTIRE] THEN INT_ARITH_TAC;
    ASM_SIMP_TAC[RAT_HEIGHT_COPRIME]] THEN
  REWRITE_TAC[INT_ABS_MUL; INT_MAX_LE] THEN CONJ_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [INT_MUL_SYM] THEN
  MATCH_MP_TAC INT_LE_MUL2 THEN ASM_REWRITE_TAC[INT_ABS_POS; INT_MAX_MAX]);;

let RAT_HEIGHT_POS = prove
 (`!x. rational x ==> 1 <= rat_height x`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RAT_HEIGHT_WORKS) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN INT_ARITH_TAC);;

let RAT_HEIGHT_FINITE = prove
 (`!n. FINITE {x | rational x /\ rat_height x <= n}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{real_of_int p / real_of_int q |
               p IN {p:int | abs p <= &n} /\ q IN {q:int | abs q <= &n}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    REWRITE_TAC[INT_ABS_BOUNDS; FINITE_INT_SEG];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP RAT_HEIGHT_WORKS)
      MP_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN DISCH_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:int` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:int` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The integer Gauss lemma for the roots of w0 Z^2 + w1 Z + w2.              *)
(* ------------------------------------------------------------------------- *)

let INT_ABS_LE_MUL_NONZERO = prove
 (`!x k:int. ~(k = &0) ==> abs x <= abs(x * k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ABS_MUL] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_RID] THEN
  MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC);;

let RAT_HEIGHT_SUM_PRODUCT_BOUND = prove
 (`!u v w:int. abs(u + v) <= w /\ abs u * abs v <= w * w
               ==> abs u <= &2 * w /\ abs v <= &2 * w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_NOT_LT; GSYM DE_MORGAN_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `w * w < abs u * abs(v:int)` MP_TAC THENL
   [MATCH_MP_TAC INT_LT_MUL2 THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]);;

let RAT_HEIGHT_QUADRATIC_BOUND = prove
 (`!a1 b1 a2 b2 w:int.
        abs(b1 * b2) <= w /\ abs(a1 * b2 + a2 * b1) <= w /\
        abs(a1 * a2) <= w
        ==> max (abs a1) (abs b1) * max (abs a2) (abs b2) <= &2 * w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1 * b2:int`; `a2 * b1:int`; `w:int`]
    RAT_HEIGHT_SUM_PRODUCT_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM INT_ABS_MUL] THEN
    SUBGOAL_THEN `(a1 * b2) * (a2 * b1):int = (a1 * a2) * (b1 * b2)`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ABS_MUL] THEN MATCH_MP_TAC INT_LE_MUL2 THEN
    ASM_REWRITE_TAC[INT_ABS_POS; GSYM INT_ABS_MUL];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ABS_MUL]) THEN
  REWRITE_TAC[INT_ABS_MUL] THEN STRIP_TAC THEN
  REWRITE_TAC[INT_MAX] THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC);;

let RAT_HEIGHT_GAUSS = prove
 (`!a1 b1 a2 b2 w0 w1 w2:int.
        coprime(a1,b1) /\ coprime(a2,b2) /\
        w0 * a1 * a2 = w2 * b1 * b2 /\
        w0 * (a1 * b2 + a2 * b1) = --w1 * b1 * b2
        ==> (b1 * b2) divides w0`,
  INTEGER_TAC);;

let RAT_HEIGHT_QUADRATIC_ROOTS = prove
 (`!w0 w1 w2 z1 z2.
        ~(w0 = &0) /\ rational z1 /\ rational z2 /\
        real_of_int w0 * (z1 * z2) = real_of_int w2 /\
        real_of_int w0 * (z1 + z2) = --(real_of_int w1)
        ==> &(rat_height z1 * rat_height z2) <=
            &2 * max (abs w0) (max (abs w1) (abs w2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `z1:real` RAT_HEIGHT_LOWEST_TERMS) THEN
  MP_TAC(SPEC `z2:real` RAT_HEIGHT_LOWEST_TERMS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a2:int`; `b2:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b1:int = &0) /\ ~(b2:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `w0 * a1 * a2 = w2 * b1 * b2:int /\
    w0 * (a1 * b2 + a2 * b1) = --w1 * b1 * b2:int`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(b1:int = &0)`; `~(b2:int = &0)`;
      `real_of_int w0 * (z1 * z2) = real_of_int w2`;
      `real_of_int w0 * (z1 + z2) = --(real_of_int w1)`;
      `z1 = real_of_int a1 / real_of_int b1`;
      `z2 = real_of_int a2 / real_of_int b2`] THEN
    REWRITE_TAC[int_eq; int_mul_th; int_add_th; int_neg_th; int_of_num_th] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:int`; `b1:int`; `a2:int`; `b2:int`;
                `w0:int`; `w1:int`; `w2:int`] RAT_HEIGHT_GAUSS) THEN
  ASM_REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(k:int = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_MUL_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `w2 = (a1 * a2) * k:int /\ w1 = --((a1 * b2 + a2 * b1) * k)`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [MAP_EVERY UNDISCH_TAC
     [`((b1 * b2) * k) * a1 * a2 = w2 * b1 * b2:int`;
      `((b1 * b2) * k) * (a1 * b2 + a2 * b1) = --w1 * b1 * b2:int`;
      `~(b1:int = &0)`; `~(b2:int = &0)`] THEN
    CONV_TAC INT_RING;
    ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL; RAT_HEIGHT_COPRIME] THEN
    MATCH_MP_TAC RAT_HEIGHT_QUADRATIC_BOUND THEN
    ASM_SIMP_TAC[INT_LE_MAX; INT_ABS_NEG; INT_ABS_LE_MUL_NONZERO]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_qheight_iface;;
type_invention_error := ellport_qheight_tie;;
