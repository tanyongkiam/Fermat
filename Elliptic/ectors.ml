(* ========================================================================= *)
(* Torsion points of elliptic curves: values of functions at points, the     *)
(* specialization of points of E(L), #E[n] = n^2 and E[n] = Z/n x Z/n.       *)
(*                                                                           *)
(* For an affine point P of E over a field F and z in the function field     *)
(* L = F(E), ec_fat E P z c says that z is regular at P with value c: z =    *)
(* g/h with g, h in the coordinate ring, h(P) <> 0 and c = g(P)/h(P). The    *)
(* value is a ring homomorphism on the regular functions, and an element of  *)
(* L is regular at all but finitely many points and, if nonzero, vanishes at *)
(* only finitely many of them (EC_FREG_COFINITE, EC_FAT_ZERO_FINITE). A      *)
(* point of E(L) specializes coordinatewise (ec_fspec). Outside finitely     *)
(* many points this commutes with the group law (EC_FSPEC_ADD), so n xi,     *)
(* for xi the generic point, specializes to nP at all but finitely many P    *)
(* (EC_FSPEC_POW).                                                           *)
(*                                                                           *)
(* The x-coordinate of n xi is a/b in lowest terms with max(deg a, deg b) =  *)
(* deg [n] = n^2 (ecend.ml). If a'b = ab' then the characteristic divides    *)
(* both degrees, so [n] is separable (ec_fsep) when the characteristic does  *)
(* not divide n (EC_FSEP_GENERIC_POW). Then for all but finitely many u in   *)
(* F, a - ub has n^2 distinct roots, and the 2n^2 points above them are the  *)
(* preimages under [n] of the two points with x = u, which form two cosets   *)
(* of E[n]. Hence over an algebraically closed field #E[n] = n^2 when the    *)
(* characteristic does not divide n (EC_TORSION_CARD), and over any field    *)
(* #E[n] <= n^2 for n <> 0 (EC_TORSION_CARD_LE). This holds in every         *)
(* characteristic, including 0 and 2.                                        *)
(*                                                                           *)
(* A finite abelian group with at most l^2 elements of order dividing l for  *)
(* every prime l is Z/m x Z/n with m | n (FINITE_ABELIAN_GROUP_TWO_CYCLIC).  *)
(* So E[n] = Z/n x Z/n (EC_TORSION_STRUCTURE), and every finite subgroup of  *)
(* E(F), in particular E(F_q) and the torsion of E(Q), is Z/m x Z/n          *)
(* (EC_SUBGROUP_TWO_CYCLIC, EC_FINITE_FIELD_GROUP_STRUCTURE,                 *)
(* EC_RATIONAL_TORSION_STRUCTURE).                                           *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecend.ml";;
needs "Elliptic/canheight.ml";;
needs "Library/hol_light_compat.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectors_iface = !the_interface;;
let ellport_ectors_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field L, removed at the    *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* Values of functions at affine points. ec_fat E (x0,y0) z c: z = g/h with  *)
(* g, h in the coordinate ring, h(x0,y0) <> 0 and c = g(x0,y0)/h(x0,y0).     *)
(* ------------------------------------------------------------------------- *)

let ec_fat = define
 `ec_fat(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x0:A,y0:A) (z:ecL) (c:A) <=>
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ?g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
              h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
              ~(ec_eval f (x0,y0) h = ring_0 f) /\
              ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                       (ec_fembed(f,a1,a2,a3,a4,a6) h) =
              ec_fembed(f,a1,a2,a3,a4,a6) g /\
              c = ring_div f (ec_eval f (x0,y0) g) (ec_eval f (x0,y0) h)`;;

let ec_freg = define
 `ec_freg(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x0:A,y0:A) (z:ecL) <=>
        ?c. ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c`;;

let ec_fval = define
 `ec_fval(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x0:A,y0:A) (z:ecL) =
        @c. ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c`;;

(* ------------------------------------------------------------------------- *)
(* Abstract form: z in L has value c in K with respect to i:R->L, e:R->K if  *)
(* z * i(h) = i(g) and c * e(h) = e(g) for some g, h in R with e(h) <> 0.    *)
(* ------------------------------------------------------------------------- *)

let FRAC_VALUE_CROSS = prove
 (`!(R:A ring) (L:B ring) i z g h g' h'.
        ring_monomorphism(R,L) i /\ z IN ring_carrier L /\
        g IN ring_carrier R /\ h IN ring_carrier R /\
        g' IN ring_carrier R /\ h' IN ring_carrier R /\
        ring_mul L z (i h) = i g /\ ring_mul L z (i h') = i g'
        ==> ring_mul R g h' = ring_mul R g' h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  SUBGOAL_THEN
   `(i:A->B) g IN ring_carrier L /\ i h IN ring_carrier L /\
    i g' IN ring_carrier L /\ i h' IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; RING_TAC]);;

let FRAC_VALUE_UNIQUE = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e z c d.
        ring_monomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        integral_domain K /\
        (z IN ring_carrier L /\ c IN ring_carrier K /\
         ?g1 h1. g1 IN ring_carrier R /\ h1 IN ring_carrier R /\
                 ~(e h1 = ring_0 K) /\
                 ring_mul L z (i h1) = i g1 /\ ring_mul K c (e h1) = e g1) /\
        (z IN ring_carrier L /\ d IN ring_carrier K /\
         ?g2 h2. g2 IN ring_carrier R /\ h2 IN ring_carrier R /\
                 ~(e h2 = ring_0 K) /\
                 ring_mul L z (i h2) = i g2 /\ ring_mul K d (e h2) = e g2)
        ==> c = d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `L:B ring`; `i:A->B`; `z:B`;
                 `g1:A`; `h1:A`; `g2:A`; `h2:A`] FRAC_VALUE_CROSS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `e:A->C`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(e:A->C) g1 IN ring_carrier K /\ e h1 IN ring_carrier K /\
    e g2 IN ring_carrier K /\ e h2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(INST [`(e:A->C) g1`,`u1:C`; `(e:A->C) h1`,`v1:C`;
               `(e:A->C) g2`,`u2:C`; `(e:A->C) h2`,`v2:C`]
   (INTEGRAL_DOMAIN_RULE
     `integral_domain (K:C ring) /\ ring_mul K c v1 = u1 /\
      ring_mul K d v2 = u2 /\ ring_mul K u1 v2 = ring_mul K u2 v1 /\
      ~(v1 = ring_0 K) /\ ~(v2 = ring_0 K)
      ==> c = d`)) THEN
  ASM_REWRITE_TAC[]);;

let FRAC_VALUE_EMBED = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e g.
        ring_homomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        ~(ring_1 K = ring_0 K) /\ g IN ring_carrier R
        ==> i g IN ring_carrier L /\ e g IN ring_carrier K /\
            ?g' h. g' IN ring_carrier R /\ h IN ring_carrier R /\
                   ~(e h = ring_0 K) /\
                   ring_mul L (i g) (i h) = i g' /\
                   ring_mul K (e g) (e h) = e g'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i:A->B) g IN ring_carrier L /\ (e:A->C) g IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_REWRITE_TAC[]] THEN
  MAP_EVERY EXISTS_TAC [`g:A`; `ring_1 R:A`] THEN
  MP_TAC(ISPECL [`R:A ring`; `L:B ring`; `i:A->B`] RING_HOMOMORPHISM_1) THEN
  MP_TAC(ISPECL [`R:A ring`; `K:C ring`; `e:A->C`] RING_HOMOMORPHISM_1) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID]);;

let FRAC_VALUE_NEG = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e z c.
        ring_homomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        (z IN ring_carrier L /\ c IN ring_carrier K /\
         ?g1 h1. g1 IN ring_carrier R /\ h1 IN ring_carrier R /\
                 ~(e h1 = ring_0 K) /\
                 ring_mul L z (i h1) = i g1 /\ ring_mul K c (e h1) = e g1)
        ==> ring_neg L z IN ring_carrier L /\
            ring_neg K c IN ring_carrier K /\
            ?g h. g IN ring_carrier R /\ h IN ring_carrier R /\
                  ~(e h = ring_0 K) /\
                  ring_mul L (ring_neg L z) (i h) = i g /\
                  ring_mul K (ring_neg K c) (e h) = e g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
  MAP_EVERY EXISTS_TAC [`ring_neg R g1:A`; `h1:A`] THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  SUBGOAL_THEN
   `(i:A->B) g1 IN ring_carrier L /\ i h1 IN ring_carrier L /\
    (e:A->C) g1 IN ring_carrier K /\ e h1 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `L:B ring`; `i:A->B`] RING_HOMOMORPHISM_NEG) THEN
  MP_TAC(ISPECL [`R:A ring`; `K:C ring`; `e:A->C`] RING_HOMOMORPHISM_NEG) THEN
  ASM_SIMP_TAC[RING_MUL_LNEG]);;

let FRAC_VALUE_ADD = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e z w c d.
        ring_homomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        integral_domain K /\
        (z IN ring_carrier L /\ c IN ring_carrier K /\
         ?g1 h1. g1 IN ring_carrier R /\ h1 IN ring_carrier R /\
                 ~(e h1 = ring_0 K) /\
                 ring_mul L z (i h1) = i g1 /\ ring_mul K c (e h1) = e g1) /\
        (w IN ring_carrier L /\ d IN ring_carrier K /\
         ?g2 h2. g2 IN ring_carrier R /\ h2 IN ring_carrier R /\
                 ~(e h2 = ring_0 K) /\
                 ring_mul L w (i h2) = i g2 /\ ring_mul K d (e h2) = e g2)
        ==> ring_add L z w IN ring_carrier L /\
            ring_add K c d IN ring_carrier K /\
            ?g h. g IN ring_carrier R /\ h IN ring_carrier R /\
                  ~(e h = ring_0 K) /\
                  ring_mul L (ring_add L z w) (i h) = i g /\
                  ring_mul K (ring_add K c d) (e h) = e g`,
  let lemma = REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul (r:D ring) z h1 = g1 /\ ring_mul r w h2 = g2
    ==> ring_mul r (ring_add r z w) (ring_mul r h1 h2) =
        ring_add r (ring_mul r g1 h2) (ring_mul r g2 h1)`) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add R (ring_mul R g1 h2) (ring_mul R g2 h1):A`;
    `ring_mul R h1 h2:A`] THEN
  SUBGOAL_THEN
   `(i:A->B) g1 IN ring_carrier L /\ i h1 IN ring_carrier L /\
    i g2 IN ring_carrier L /\ i h2 IN ring_carrier L /\
    (e:A->C) g1 IN ring_carrier K /\ e h1 IN ring_carrier K /\
    e g2 IN ring_carrier K /\ e h2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `L:B ring`; `i:A->B`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`R:A ring`; `L:B ring`; `i:A->B`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`R:A ring`; `K:C ring`; `e:A->C`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`R:A ring`; `K:C ring`; `e:A->C`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC lemma THEN
  ASM_REWRITE_TAC[]);;

let FRAC_VALUE_MUL = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e z w c d.
        ring_homomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        integral_domain K /\
        (z IN ring_carrier L /\ c IN ring_carrier K /\
         ?g1 h1. g1 IN ring_carrier R /\ h1 IN ring_carrier R /\
                 ~(e h1 = ring_0 K) /\
                 ring_mul L z (i h1) = i g1 /\ ring_mul K c (e h1) = e g1) /\
        (w IN ring_carrier L /\ d IN ring_carrier K /\
         ?g2 h2. g2 IN ring_carrier R /\ h2 IN ring_carrier R /\
                 ~(e h2 = ring_0 K) /\
                 ring_mul L w (i h2) = i g2 /\ ring_mul K d (e h2) = e g2)
        ==> ring_mul L z w IN ring_carrier L /\
            ring_mul K c d IN ring_carrier K /\
            ?g h. g IN ring_carrier R /\ h IN ring_carrier R /\
                  ~(e h = ring_0 K) /\
                  ring_mul L (ring_mul L z w) (i h) = i g /\
                  ring_mul K (ring_mul K c d) (e h) = e g`,
  let lemma = REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul (r:D ring) z h1 = g1 /\ ring_mul r w h2 = g2
    ==> ring_mul r (ring_mul r z w) (ring_mul r h1 h2) = ring_mul r g1 g2`) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
  MAP_EVERY EXISTS_TAC [`ring_mul R g1 g2:A`; `ring_mul R h1 h2:A`] THEN
  SUBGOAL_THEN
   `(i:A->B) g1 IN ring_carrier L /\ i h1 IN ring_carrier L /\
    i g2 IN ring_carrier L /\ i h2 IN ring_carrier L /\
    (e:A->C) g1 IN ring_carrier K /\ e h1 IN ring_carrier K /\
    e g2 IN ring_carrier K /\ e h2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `L:B ring`; `i:A->B`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`R:A ring`; `K:C ring`; `e:A->C`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC lemma THEN
  ASM_REWRITE_TAC[]);;

let FRAC_VALUE_INV = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e z c.
        ring_monomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        field L /\ field K /\
        (z IN ring_carrier L /\ c IN ring_carrier K /\
         ?g1 h1. g1 IN ring_carrier R /\ h1 IN ring_carrier R /\
                 ~(e h1 = ring_0 K) /\
                 ring_mul L z (i h1) = i g1 /\ ring_mul K c (e h1) = e g1) /\
        ~(c = ring_0 K)
        ==> ring_inv L z IN ring_carrier L /\
            ring_inv K c IN ring_carrier K /\
            ?g h. g IN ring_carrier R /\ h IN ring_carrier R /\
                  ~(e h = ring_0 K) /\
                  ring_mul L (ring_inv L z) (i h) = i g /\
                  ring_mul K (ring_inv K c) (e h) = e g`,
  let lemma = prove
   (`!r z h g:D.
        field r /\ z IN ring_carrier r /\ h IN ring_carrier r /\
        ~(z = ring_0 r) /\ ring_mul r z h = g
        ==> ring_mul r (ring_inv r z) g = h`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_INV] THEN
  MAP_EVERY EXISTS_TAC [`h1:A`; `g1:A`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(i:A->B) g1 IN ring_carrier L /\ i h1 IN ring_carrier L /\
    (e:A->C) g1 IN ring_carrier K /\ e h1 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~((e:A->C) g1 = ring_0 K)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul K c ((e:A->C) h1) = e g1` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(z:B = ring_0 L)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul L (ring_0 L) ((i:A->B) h1) = i g1` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The concrete setting: R = coordinate ring, L = function field, K = f.     *)
(* ------------------------------------------------------------------------- *)

let EC_EVAL_IN_CARRIER = prove
 (`!f x0 y0:A g.
        y0 IN ring_carrier f ==> ec_eval f (x0,y0) g IN ring_carrier f`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_eval] THEN
  SIMP_TAC[RING_ADD; RING_MUL; POLY_EVAL]);;

let FIELD_EQ_DIV_ALT = prove
 (`!f a b c:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> (c = ring_div f a b <=>
             c IN ring_carrier f /\ ring_mul f c b = a)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_DIV; FIELD_DIV_RMUL];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    FIELD_TAC]);;

let EC_FAT_BASICS = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> field(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ring_monomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fembed(f,a1,a2,a3,a4,a6)) /\
            ring_homomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fembed(f,a1,a2,a3,a4,a6)) /\
            ring_homomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),f)
                             (ec_eval f (x0,y0)) /\
            integral_domain f`,
  SIMP_TAC[EC_FFIELD_BASICS; RING_HOMOMORPHISM_EC_EVAL;
           RING_MONOMORPHISM_IMP_HOMOMORPHISM; FIELD_IMP_INTEGRAL_DOMAIN]);;

let EC_FAT_ALT = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\ ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> (ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c <=>
             z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
             c IN ring_carrier f /\
             ?g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                   h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                   ~(ec_eval f (x0,y0) h = ring_0 f) /\
                   ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                            (ec_fembed(f,a1,a2,a3,a4,a6) h) =
                   ec_fembed(f,a1,a2,a3,a4,a6) g /\
                   ring_mul f c (ec_eval f (x0,y0) h) = ec_eval f (x0,y0) g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_fat] THEN
  ASM_CASES_TAC `z IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[RIGHT_AND_EXISTS_THM] THEN
  REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN
  MATCH_MP_TAC(TAUT
   `(r ==> (u <=> v /\ w))
    ==> (p /\ q /\ r /\ s /\ u <=> v /\ p /\ q /\ r /\ s /\ w)`) THEN
  DISCH_TAC THEN MATCH_MP_TAC FIELD_EQ_DIV_ALT THEN
  ASM_SIMP_TAC[EC_EVAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The value of a function at a point and its basic algebraic properties.   *)
(* ------------------------------------------------------------------------- *)

let EC_FAT_IN_CARRIER = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\ ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            c IN ring_carrier f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z (c:A)` THEN
  ASM_SIMP_TAC[EC_FAT_ALT]);;

let EC_FAT_UNIQUE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z d
        ==> c = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z (c:A)` THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z (d:A)` THEN
  ASM_SIMP_TAC[EC_FAT_ALT] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                       `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `f:A ring`;
                       `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`;
                       `ec_eval (f:A ring) (x0,y0)`; `z:ecL`]
                      FRAC_VALUE_UNIQUE) THEN
  ASM_REWRITE_TAC[]);;

let EC_FVAL = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) z = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_fval] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `d:A` THEN BETA_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `z:ecL`; `d:A`; `c:A`] EC_FAT_UNIQUE) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let EC_FREG = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> (ec_freg(f,a1,a2,a3,a4,a6) (x0,y0) z <=>
             ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z
                   (ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ec_freg; ec_fval] THEN
  EQ_TAC THENL [DISCH_THEN(ACCEPT_TAC o SELECT_RULE); MESON_TAC[]]);;

let EC_FAT_EMBED = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_fembed(f,a1,a2,a3,a4,a6) g) (ec_eval f (x0,y0) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_FAT_ALT] THEN
  MATCH_MP_TAC FRAC_VALUE_EMBED THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

let EC_FAT_FPOLY = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        p IN ring_carrier(poly_ring f (:1))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_fpoly(f,a1,a2,a3,a4,a6) p) (poly_eval f p x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `(p:(1->num)->A,poly_0(f:A ring):(1->num)->A)`]
    EC_FAT_EMBED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_coordinate_ring] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; EC_LINEAR_CUBIC; POLY_0_1_IN_RING];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
  ASM_SIMP_TAC[ec_fpoly; ec_eval; POLY_EVAL_0; RING_MUL_LZERO;
               RING_ADD_RZERO; POLY_EVAL]);;

let EC_FAT_GENERIC = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) x0 /\
            ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) y0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ec_X(f:A ring)`] EC_FAT_EMBED) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ec_Y(f:A ring)`] EC_FAT_EMBED) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
  REWRITE_TAC[ec_X; ec_Y; ec_eval] THEN
  ASM_SIMP_TAC[POLY_EVAL_0; POLY_EVAL_1; POLY_EVAL_VAR; RING_MUL_LZERO;
               RING_MUL_LID; RING_ADD_LZERO; RING_ADD_RZERO]);;

let EC_FAT_OF_NUM = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) n)
                  (ring_of_num f n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `ring_of_num (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) n`]
    EC_FAT_EMBED) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`; `f:A ring`;
                 `ec_eval (f:A ring) (x0,y0)`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_SIMP_TAC[]);;

let EC_FAT_0 = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_0 (ec_ffield(f,a1,a2,a3,a4,a6))) (ring_0 f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `0:num`] EC_FAT_OF_NUM) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_0]);;

let EC_FAT_1 = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_1 (ec_ffield(f,a1,a2,a3,a4,a6))) (ring_1 f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `1:num`] EC_FAT_OF_NUM) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_1]);;

let EC_FAT_NEG = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z) (ring_neg f c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z (c:A)` THEN
  ASM_SIMP_TAC[EC_FAT_ALT] THEN DISCH_TAC THEN
  MATCH_MP_TAC FRAC_VALUE_NEG THEN ASM_REWRITE_TAC[ETA_AX]);;

let EC_FAT_ADD = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z w c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) w d
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
                  (ring_add f c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z (c:A)` THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) w (d:A)` THEN
  ASM_SIMP_TAC[EC_FAT_ALT] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FRAC_VALUE_ADD THEN ASM_REWRITE_TAC[ETA_AX]);;

let EC_FAT_SUB = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z w c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) w d
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
                  (ring_sub f c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MATCH_MP_TAC EC_FAT_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EC_FAT_NEG THEN ASM_REWRITE_TAC[]);;

let EC_FAT_MUL = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z w c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) w d
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
                  (ring_mul f c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z (c:A)` THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) w (d:A)` THEN
  ASM_SIMP_TAC[EC_FAT_ALT] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FRAC_VALUE_MUL THEN ASM_REWRITE_TAC[ETA_AX]);;

let EC_FAT_POW = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z n)
                  (ring_pow f c n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [MATCH_MP_TAC EC_FAT_1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_FAT_MUL THEN ASM_REWRITE_TAC[]]);;

let EC_FAT_INV = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\ ~(c = ring_0 f)
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_inv (ec_ffield(f,a1,a2,a3,a4,a6)) z)
                  (ring_inv f c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z (c:A)` THEN
  ASM_SIMP_TAC[EC_FAT_ALT] THEN DISCH_TAC THEN
  MATCH_MP_TAC FRAC_VALUE_INV THEN ASM_REWRITE_TAC[ETA_AX]);;

let EC_FAT_DIV = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z w c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) w d /\ ~(d = ring_0 f)
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
                  (ring_div f c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC EC_FAT_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EC_FAT_INV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness: fibres of x, zeros of nonzero elements of R, and the finitely *)
(* many points where an element of L is not regular or vanishes.             *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_YS = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> FINITE {y | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))} /\
            CARD {y | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))} <= 2`,
  let lemma = prove
   (`!s a b:A. s SUBSET {a,b} ==> FINITE s /\ CARD s <= 2`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE {a:A,b} /\ CARD {a:A,b} <= 2` STRIP_ASSUME_TAC THENL
     [SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES; IN_SING;
               NOT_IN_EMPTY] THEN
      COND_CASES_TAC THEN ARITH_TAC;
      ASM_MESON_TAC[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?y0:A. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y0))` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `y0:A`);
    SUBGOAL_THEN `{y | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))} = {}`
    SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES; LE_0]]] THEN
  MATCH_MP_TAC lemma THEN EXISTS_TAC `y0:A` THEN
  EXISTS_TAC `ring_sub f (ring_neg f (ring_add f (ring_mul f a1 x) a3))
                         (y0:A)` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `y:A` THEN
  UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y0))` THEN
  REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
  MP_TAC(INTEGRAL_DOMAIN_RULE
   `integral_domain (f:A ring) /\
    ring_add f (ring_pow f y 2)
      (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
    ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) a6)) /\
    ring_add f (ring_pow f y0 2)
      (ring_add f (ring_mul f a1 (ring_mul f x y0)) (ring_mul f a3 y0)) =
    ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) a6))
    ==> y = y0 \/
        y = ring_sub f (ring_neg f (ring_add f (ring_mul f a1 x) a3)) y0`) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let EC_CURVE_XSET_FINITE = prove
 (`!f a1 a2 a3 a4 a6 (s:A->bool).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ FINITE s
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            x IN s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{(x,y) | x IN s /\
             y IN {y | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_SIMP_TAC[EC_CURVE_YS];
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

let EC_EVAL_ZERO_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ec_eval f (x,y) g = ring_0 f}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `quadratic_conj (poly_ring f (:1))
      (ec_linear(f:A ring,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g IN
    ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g IN
    ring_carrier(poly_ring f (:1)) /\
    ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g
      (quadratic_conj (poly_ring f (:1))
        (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g) =
    (quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g,
     ring_0(poly_ring f (:1)))`
  MP_TAC THENL
   [REWRITE_TAC[ec_coordinate_ring] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_coordinate_ring]) THEN
    ASM_SIMP_TAC[QUADRATIC_CONJ_IN_CARRIER; QUADRATIC_NORM_IN_CARRIER;
                 QUADRATIC_MUL_CONJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`]
    RING_AUTOMORPHISM_QUADRATIC_CONJ) THEN
  ASM_REWRITE_TAC[ring_automorphism; GSYM ec_coordinate_ring] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  DISCH_THEN(MP_TAC o SPEC `g:((1->num)->A)#((1->num)->A)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = quadratic_norm (poly_ring f (:1))
                    (ec_linear(f:A ring,a1,a2,a3,a4,a6),
                     ec_cubic(f,a1,a2,a3,a4,a6)) g` THEN
  ABBREV_TAC `h = quadratic_conj (poly_ring f (:1))
                    (ec_linear(f:A ring,a1,a2,a3,a4,a6),
                     ec_cubic(f,a1,a2,a3,a4,a6)) g` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = ring_0(poly_ring (f:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                   `g:((1->num)->A)#((1->num)->A)`;
                   `h:((1->num)->A)#((1->num)->A)`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING] THEN
    REWRITE_TAC[ec_coordinate_ring] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                       x IN {x | x IN ring_carrier f /\
                                 poly_eval f N x = ring_0 f}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_XSET_FINITE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `N:(1->num)->A`] POLY_ROOT_BOUND) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] RING_HOMOMORPHISM_EC_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`g:((1->num)->A)#((1->num)->A)`;
                             `h:((1->num)->A)#((1->num)->A)`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
  REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_eval; RING_MUL_LZERO; EC_EVAL_IN_CARRIER; POLY_RING_CLAUSES;
               POLY_EVAL_0; RING_ADD_RZERO; POLY_EVAL]);;

let EC_FFIELD_FRACTION = prove
 (`!f a1 a2 a3 a4 a6 (z:ecL).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ?g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                  h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                  ~(h = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
                  ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                           (ec_fembed(f,a1,a2,a3,a4,a6) h) =
                  ec_fembed(f,a1,a2,a3,a4,a6) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_fembed] THEN
  REWRITE_TAC[ec_ffield] THEN MATCH_MP_TAC FRACTION_RING_FRACTION THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING; GSYM ec_ffield]);;

let EC_FREG_COFINITE = prove
 (`!f a1 a2 a3 a4 a6:A z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ~ec_freg(f,a1,a2,a3,a4,a6) (x,y) z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`]
    EC_FFIELD_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:((1->num)->A)#((1->num)->A)`;
                       `h:((1->num)->A)#((1->num)->A)`] THEN
  STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                       ec_eval f (x,y) h = ring_0 f}` THEN
  ASM_SIMP_TAC[EC_EVAL_ZERO_FINITE] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_CASES_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> (~p ==> q)`) THEN DISCH_TAC THEN
  REWRITE_TAC[ec_freg; ec_fat] THEN
  EXISTS_TAC `ring_div f (ec_eval f (x,y) g) (ec_eval f (x:A,y) h)` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`g:((1->num)->A)#((1->num)->A)`;
                        `h:((1->num)->A)#((1->num)->A)`] THEN
  ASM_REWRITE_TAC[]);;

let EC_FAT_ZERO_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ec_fat(f,a1,a2,a3,a4,a6) (x,y) z (ring_0 f)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`]
    EC_FFIELD_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:((1->num)->A)#((1->num)->A)`;
                       `b:((1->num)->A)#((1->num)->A)`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(a = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
               (ec_fembed(f,a1,a2,a3,a4,a6) b) =
      ec_fembed(f:A ring,a1,a2,a3,a4,a6) a` THEN
    MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`;
                   `b:((1->num)->A)#((1->num)->A)`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`;
                   `a:((1->num)->A)#((1->num)->A)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) b`] FIELD_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                       ec_eval f (x,y) a = ring_0 f}` THEN
  ASM_SIMP_TAC[EC_EVAL_ZERO_FINITE] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x,y) z (ring_0 f:A)` THEN
  ASM_SIMP_TAC[EC_FAT_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((1->num)->A)#((1->num)->A)`
   (X_CHOOSE_THEN `h:((1->num)->A)#((1->num)->A)` STRIP_ASSUME_TAC) o
   last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`;
                 `a:((1->num)->A)#((1->num)->A)`;
                 `b:((1->num)->A)#((1->num)->A)`;
                 `g:((1->num)->A)#((1->num)->A)`;
                 `h:((1->num)->A)#((1->num)->A)`] FRAC_VALUE_CROSS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] RING_HOMOMORPHISM_EC_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `ec_eval (f:A ring) (x,y)`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  SUBGOAL_THEN
   `ec_eval f (x,y) (g:((1->num)->A)#((1->num)->A)) = ring_0 f`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_mul f (ring_0 f) (ec_eval f (x,y) h) =
      ec_eval f (x:A,y) (g:((1->num)->A)#((1->num)->A))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; EC_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; EC_EVAL_IN_CARRIER; FIELD_MUL_EQ_0]);;

let EC_TWO_TORSION_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ring_add f (ring_mul f (ring_of_num f 2) y)
                                       (ring_add f (ring_mul f a1 x) a3) =
                            ring_0 f}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `(ec_linear(f:A ring,a1,a2,a3,a4,a6),
                   poly_const f (ring_of_num f 2):(1->num)->A)`]
    EC_EVAL_ZERO_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; POLY_CONST;
                 RING_OF_NUM; PAIR_EQ] THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_CONST_EQ_0] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_LINEAR_EQ_0) THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0(f:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EC_DISC_CHAR2_DEGENERATE THEN
    ASM_REWRITE_TAC[RING_0];
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET)] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
  ASM_SIMP_TAC[ec_eval; POLY_EVAL_EC_LINEAR_CUBIC; POLY_EVAL_CONST;
               RING_OF_NUM] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Specialization of points of E(L) at affine points: ec_fdef says the       *)
(* coordinates are regular there, and ec_fspec takes their values.           *)
(* ------------------------------------------------------------------------- *)

let ec_fdef = define
 `(ec_fdef(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x0:A,y0:A)
          (NONE:(ecL#ecL)option) <=> T) /\
  (ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x,y)) <=>
        ec_freg(f,a1,a2,a3,a4,a6) (x0,y0) x /\
        ec_freg(f,a1,a2,a3,a4,a6) (x0,y0) y)`;;

let ec_fspec = define
 `(ec_fspec(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x0:A,y0:A)
           (NONE:(ecL#ecL)option) = NONE) /\
  (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x,y)) =
        SOME(ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) x,
             ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) y))`;;

(* ------------------------------------------------------------------------- *)
(* Coefficients of E over L and their values; trivial facts about values.   *)
(* ------------------------------------------------------------------------- *)

let EC_FCOEFF_IN = prove
 (`!f a1 a2 a3 a4 a6 c:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ c IN ring_carrier f
        ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT2 o CONJUNCT2) THEN
  DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN ASM_REWRITE_TAC[POLY_CONST]);;

let EC_FAT_FCOEFF = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 c:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ c IN ring_carrier f
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `poly_const f (c:A):(1->num)->A`]
    EC_FAT_FPOLY) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_EVAL_CONST]);;

let EC_FAT_FREG = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> ec_freg(f,a1,a2,a3,a4,a6) (x0,y0) z`,
  REWRITE_TAC[ec_freg] THEN MESON_TAC[]);;

let EC_FAT_NZ = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ~ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z (ring_0 f)
        ==> ~(c = ring_0 f)`,
  MESON_TAC[]);;

let EC_FAT_NONZERO = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\ ~(c = ring_0 f)
        ==> ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`;
                 `c:A`; `ring_0 f:A`] EC_FAT_UNIQUE) THEN
  ASM_REWRITE_TAC[]);;

let EC_DOUBLE_DENOM = prove
 (`!r y z:A.
        y IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_add r (ring_mul r (ring_of_num r 2) y) z =
            ring_add r y (ring_add r y z)`,
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Pushing ec_fat through ring expressions of L. EC_FAT_RULE ths z proves   *)
(* |- ec_fat E P z c for a ring expression z of L (built from atoms with   *)
(* ec_fat facts in ths, the coefficients ec_fpoly E (poly_const f c), the  *)
(* generic coordinates and numerals), using ~(d = ring_0 f) from ths for   *)
(* the value d of each divisor. The context E, P is that of the first      *)
(* ec_fat fact in ths (EC_FAT_RULE_AT gives it explicitly). Built on it:   *)
(*   EC_FAT_EQ_RULE ths th: from th: |- z = w in L, |- c = d for values;   *)
(*   EC_FAT_TAC: proves ec_fat E P z c (leaving c' = c if values differ); *)
(*   EC_FVAL_TAC: rewrites ec_freg and ec_fval of expressions in the goal; *)
(*   EC_FREG_TAC: turns assumptions ec_freg E P z into ec_fat facts;       *)
(*   EC_FAT_NZ_TAC z: from ~ec_fat E P z (ring_0 f), adds ec_fat E P z c,  *)
(*   ~(c = ring_0 f) and ~(z = ring_0 L).                                   *)
(* ------------------------------------------------------------------------- *)

let is_ec_fat tm =
  match strip_comb tm with
    Const("ec_fat",_),[_;_;_;_] -> true
  | _ -> false;;

let ec_fat_context ths =
  let fth = try find (is_ec_fat o concl) ths
            with Failure _ -> failwith "ec_fat_context: no ec_fat fact" in
  match snd(strip_comb(concl fth)) with
    [e;p;_;_] -> e,p
  | _ -> failwith "ec_fat_context";;

let ec_fat_hyps =
  let bpat = `field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0:A,y0))`
  and epat = `(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A),(x0:A,y0:A)` in
  fun (e,ptm) ths ->
    let i = term_match [] epat (mk_pair(e,ptm)) in
    let find_th t = find (fun th -> aconv (concl th) t) ths in
    try map find_th (conjuncts(instantiate i bpat))
    with Failure _ -> failwith "ec_fat_hyps: basic hypotheses missing";;

let fail_on tm =
  failwith ("EC_FAT_RULE: no value for "^string_of_term tm);;

let EC_FAT_RULE_AT =
  let epat = `(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A),(x0:A,y0:A)`
  and zpat = `ring_0(f:A ring)`
  and ipat = `(c:A) IN ring_carrier f`
  and xpat = `ec_X(f:A ring)` and ypat = `ec_Y(f:A ring)` in
  fun (e,ptm) ths ->
    let i = term_match [] epat (mk_pair(e,ptm)) in
    let find_th t = find (fun th -> aconv (concl th) t) ths in
    let bths = ec_fat_hyps (e,ptm) ths in
    let ante l = end_itlist CONJ (bths @ l) in
    let bth = ante [] in
    let zero = instantiate i zpat in
    let nz th =
      let c = rand(concl th) in
      try find_th (mk_neg(mk_eq(c,zero)))
      with Failure _ ->
        failwith ("EC_FAT_RULE: no fact ~(c = 0) for "^string_of_term c) in
    let inth c =
      let t = instantiate i ipat in
      find_th (vsubst [c,rand(rator t)] t) in
    let atoms =
      filter (fun th -> let c = concl th in
                        is_ec_fat c &&
                        (match snd(strip_comb c) with
                           [e';p';_;_] -> e' = e && p' = ptm
                         | _ -> false)) ths in
    (* Upstream: fail_on is defined here, as a local let. *)
    let rec rule tm =
      try find (fun th -> rand(rator(concl th)) = tm) atoms
      with Failure _ ->
      let op,args = strip_comb tm in
      let nm = try fst(dest_const op) with Failure _ -> fail_on tm in
      match nm,args with
        "ring_add",[_;z;w] -> MATCH_MP EC_FAT_ADD (ante [rule z; rule w])
      | "ring_sub",[_;z;w] -> MATCH_MP EC_FAT_SUB (ante [rule z; rule w])
      | "ring_mul",[_;z;w] -> MATCH_MP EC_FAT_MUL (ante [rule z; rule w])
      | "ring_neg",[_;z] -> MATCH_MP EC_FAT_NEG (ante [rule z])
      | "ring_pow",[_;z;n] -> SPEC n (MATCH_MP EC_FAT_POW (ante [rule z]))
      | "ring_inv",[_;z] ->
          let th = rule z in MATCH_MP EC_FAT_INV (ante [th; nz th])
      | "ring_div",[_;z;w] ->
          let thz = rule z and thw = rule w in
          MATCH_MP EC_FAT_DIV (ante [thz; thw; nz thw])
      | "ring_of_num",[_;n] -> SPEC n (MATCH_MP EC_FAT_OF_NUM bth)
      | "ring_0",[_] -> MATCH_MP EC_FAT_0 bth
      | "ring_1",[_] -> MATCH_MP EC_FAT_1 bth
      | "ec_fpoly",[_;p] ->
          (match strip_comb p with
             Const("poly_const",_),[_;c] ->
                MATCH_MP EC_FAT_FCOEFF (ante [inth c])
           | _ -> fail_on tm)
      | "ec_fembed",[_;g] ->
          let gth = MATCH_MP EC_FAT_GENERIC bth in
          if g = instantiate i xpat then CONJUNCT1 gth
          else if g = instantiate i ypat then CONJUNCT2 gth
          else fail_on tm
      | _ -> fail_on tm in
    rule;;

let EC_FAT_RULE ths = EC_FAT_RULE_AT (ec_fat_context ths) ths;;

let EC_FAT_EQ_RULE ths eth =
  let ctx = ec_fat_context ths in
  let l,r = dest_eq(concl eth) in
  let th1 = EC_FAT_RULE_AT ctx ths l and th2 = EC_FAT_RULE_AT ctx ths r in
  let th1' = EQ_MP (AP_THM (AP_TERM (rator(rator(concl th1))) eth)
                           (rand(concl th1))) th1 in
  MATCH_MP EC_FAT_UNIQUE
   (end_itlist CONJ (ec_fat_hyps ctx ths @ [th1'; th2]));;

let EC_FAT_TAC : tactic = fun (asl,w as gl) ->
  match strip_comb w with
    Const("ec_fat",_),[e;p;z;c] ->
      let th = EC_FAT_RULE_AT (e,p) (map snd asl) z in
      if aconv (concl th) w then ACCEPT_TAC th gl else
      (SUBGOAL_THEN (mk_eq(rand(concl th),c))
        (fun eq -> ACCEPT_TAC(EQ_MP (AP_TERM (rator(concl th)) eq) th))) gl
  | _ -> failwith "EC_FAT_TAC: not an ec_fat goal";;

let EC_FVAL_TAC : tactic = fun (asl,w as gl) ->
  let ths = map snd asl in
  let is_fv tm =
    match strip_comb tm with
      Const(("ec_fval"|"ec_freg"),_),[_;_;_] -> true
    | _ -> false in
  let tms = setify(find_terms is_fv w) in
  let doit tm =
    match strip_comb tm with
      Const(nm,_),[e;p;z] ->
        let th = EC_FAT_RULE_AT (e,p) ths z in
        if nm = "ec_freg" then [MATCH_MP EC_FAT_FREG th]
        else if rand(concl th) = tm then []
        else let bths = ec_fat_hyps (e,p) ths in
             [MATCH_MP EC_FVAL (end_itlist CONJ (bths @ [th]))]
    | _ -> failwith "EC_FVAL_TAC" in
  REWRITE_TAC(flat(map doit tms)) gl;;

let EC_FREG_TAC : tactic = fun (asl,w as gl) ->
  let ths = map snd asl in
  let is_freg tm =
    match strip_comb tm with
      Const("ec_freg",_),[_;_;_] -> true
    | _ -> false in
  let conv th =
    match snd(strip_comb(concl th)) with
      [e;p;z] ->
        let bths = ec_fat_hyps (e,p) ths in
        let fth = EQ_MP (SPEC z (MATCH_MP EC_FREG (end_itlist CONJ bths)))
                        th in
        let cth = MATCH_MP EC_FAT_IN_CARRIER
                   (end_itlist CONJ [hd bths; last bths; fth]) in
        CONJ fth (CONJUNCT2 cth)
    | _ -> failwith "EC_FREG_TAC" in
  MAP_EVERY (STRIP_ASSUME_TAC o conv) (filter (is_freg o concl) ths) gl;;

let EC_FAT_NZ_TAC tm : tactic = fun (asl,w as gl) ->
  let ths = map snd asl in
  let th = EC_FAT_RULE ths tm in
  let nth = find (fun th' -> let c = concl th' in
                             is_neg c && is_ec_fat (rand c) &&
                             rand(rator(rand c)) = tm) ths in
  let cth = MATCH_MP EC_FAT_NZ (CONJ th nth) in
  let bths = ec_fat_hyps (ec_fat_context [th]) ths in
  let zth = MATCH_MP EC_FAT_NONZERO (end_itlist CONJ (bths @ [th; cth])) in
  (ASSUME_TAC th THEN ASSUME_TAC cth THEN ASSUME_TAC zth) gl;;

(* ------------------------------------------------------------------------- *)
(* Specialization of the generic point, of points and of negatives.          *)
(* ------------------------------------------------------------------------- *)

let EC_FSPEC_GENERIC = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
                   (ec_generic(f,a1,a2,a3,a4,a6)) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
                    (ec_generic(f,a1,a2,a3,a4,a6)) = SOME(x0,y0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_generic; ec_fdef; ec_fspec] THEN EC_FVAL_TAC);;

let EC_FSPEC_CURVE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) p /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) p
        ==> ec_curve(f,a1,a2,a3,a4,a6)
                    (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) p)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_fspec; ec_fdef; CONJUNCT1 ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`u:ecL`; `v:ecL`] THEN
  REWRITE_TAC[ec_fcurve] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    check (fun th -> rand(concl th) = `SOME(u:ecL,v:ecL)`)) THEN
  REWRITE_TAC[CONJUNCT2 ec_curve] THEN STRIP_TAC THEN
  EC_FREG_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM((fun th -> W(fun (asl,w) ->
    ACCEPT_TAC(EC_FAT_EQ_RULE (map snd asl) th))) o check (is_eq o concl)));;

let EC_FSPEC_NEG = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) p
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
                   (ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6)) p) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
                    (ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6)) p) =
            ec_neg(f,a1,a2,a3,a4,a6) (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) p)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_fcurve; ec_neg; ec_fdef; ec_fspec] THEN
  MAP_EVERY X_GEN_TAC [`u:ecL`; `v:ecL`] THEN STRIP_TAC THEN
  EC_FREG_TAC THEN EC_FVAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Addition at a single point: the three branches of ec_add.                 *)
(* ------------------------------------------------------------------------- *)

let EC_FSPEC_ADD_ZERO = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A x1 y1 x2 y2.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x2,y2)) /\
        x1 = x2 /\
        ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
          (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y2
            (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) x2)
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))) =
        ring_0(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x2,y2))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x2,y2))) =
            ec_add(f,a1,a2,a3,a4,a6)
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)))
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x2,y2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2 ec_fdef] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  EC_FREG_TAC THEN
  FIRST_ASSUM((fun th -> W(fun (asl,w) ->
    ASSUME_TAC(EC_FAT_EQ_RULE (map snd asl) th))) o check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[ec_fcurve; ec_add; ec_fspec; ec_fdef]);;

let EC_FSPEC_DOUBLE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A x1 y1.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)) /\
        ~ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
           (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) x1)
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))))
           (ring_0 f)
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x1,y1))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x1,y1))) =
            ec_add(f,a1,a2,a3,a4,a6)
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)))
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2 ec_fdef] THEN STRIP_TAC THEN
  EC_FREG_TAC THEN
  EC_FAT_NZ_TAC
   `ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) y1
     (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
       (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) x1)
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))))` THEN
  SUBGOAL_THEN
   `~(ring_add f
       (ring_mul f (ring_of_num f 2)
                   (ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) y1))
       (ring_add f (ring_mul f a1 (ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) x1))
                   a3) =
      ring_0 f)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_DOUBLE_DENOM; RING_ADD; RING_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_fcurve; ec_add; ec_fspec] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ec_fdef; ec_fspec] THEN EC_FVAL_TAC);;

let EC_FSPEC_ADD_CHORD = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A x1 y1 x2 y2.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x2,y2)) /\
        ~(x1 = x2) /\
        ~ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
             (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) x2 x1) (ring_0 f)
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x2,y2))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x2,y2))) =
            ec_add(f,a1,a2,a3,a4,a6)
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)))
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x2,y2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2 ec_fdef] THEN STRIP_TAC THEN
  EC_FREG_TAC THEN
  EC_FAT_NZ_TAC `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x2 x1` THEN
  SUBGOAL_THEN
   `~(ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) x1 =
      ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) x2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_SUB_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_fcurve; ec_add; ec_fspec] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ec_fdef; ec_fspec] THEN EC_FVAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cofinite sets of affine points.                                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_PAIR_MONO = prove
 (`!P Q R:A->B->bool.
        FINITE {(x,y) | P x y /\ ~Q x y} /\
        (!x y. P x y /\ Q x y ==> R x y)
        ==> FINITE {(x,y) | P x y /\ ~R x y}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | (P:A->B->bool) x y /\ ~Q x y}` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_MESON_TAC[]);;

let FINITE_PAIR_AND = prove
 (`!P Q R:A->B->bool.
        FINITE {(x,y) | P x y /\ ~Q x y} /\
        FINITE {(x,y) | P x y /\ ~R x y}
        ==> FINITE {(x,y) | P x y /\ ~(Q x y /\ R x y)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | (P:A->B->bool) x y /\ ~Q x y} UNION
              {(x,y) | P x y /\ ~R x y}` THEN
  ASM_REWRITE_TAC[FINITE_UNION; SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
                  IN_UNION] THEN
  MESON_TAC[]);;

let FINITE_PAIR_MONO2 = prove
 (`!P Q R S:A->B->bool.
        (!x y. P x y /\ Q x y /\ R x y ==> S x y)
        ==> FINITE {(x,y) | P x y /\ ~Q x y}
            ==> FINITE {(x,y) | P x y /\ ~R x y}
            ==> FINITE {(x,y) | P x y /\ ~S x y}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_PAIR_MONO THEN
  EXISTS_TAC `\x y. (Q:A->B->bool) x y /\ R x y` THEN
  ASM_SIMP_TAC[FINITE_PAIR_AND]);;

let EC_FDEF_COFINITE = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) p
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ~ec_fdef(f,a1,a2,a3,a4,a6) (x,y) p}`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_fdef] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE `{(x:A,y:A) | F} = {}`; FINITE_EMPTY];
    MAP_EVERY X_GEN_TAC [`u:ecL`; `v:ecL`] THEN
    REWRITE_TAC[ec_fcurve] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    MATCH_MP_TAC FINITE_PAIR_AND THEN CONJ_TAC THEN
    MATCH_MP_TAC EC_FREG_COFINITE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Specialization of sums and of multiples of the generic point.             *)
(* ------------------------------------------------------------------------- *)

let EC_FSPEC_ADD = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) p /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) q
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y) p /\
                              ec_fdef(f,a1,a2,a3,a4,a6) (x,y) q /\
                              ec_fdef(f,a1,a2,a3,a4,a6) (x,y)
                                (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6)) p q) /\
                              ec_fspec(f,a1,a2,a3,a4,a6) (x,y)
                                (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6)) p q) =
                              ec_add(f,a1,a2,a3,a4,a6)
                                (ec_fspec(f,a1,a2,a3,a4,a6) (x,y) p)
                                (ec_fspec(f,a1,a2,a3,a4,a6) (x,y) q))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `p:(ecL#ecL)option = NONE` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[ec_fcurve; ec_add; ec_fdef; ec_fspec] THEN
    MATCH_MP_TAC EC_FDEF_COFINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `q:(ecL#ecL)option = NONE` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[ec_fcurve; ec_add; ec_fdef; ec_fspec] THEN
    MATCH_MP_TAC EC_FDEF_COFINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `p:(ecL#ecL)option` (cases "option")) THEN
  MP_TAC(ISPEC `q:(ecL#ecL)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x2:ecL`; `y2:ecL`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY X_GEN_TAC [`x1:ecL`; `y1:ecL`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `field(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FFIELD_BASICS]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_fcurve; ec_curve] o
    check (fun th -> rand(concl th) = `SOME(x1:ecL,y1:ecL)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_fcurve; ec_curve] o
    check (fun th -> rand(concl th) = `SOME(x2:ecL,y2:ecL)`)) THEN
  ASM_CASES_TAC
   `x1:ecL = x2 /\
    ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) y1
      (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y2
        (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
          (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) x2)
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))) =
    ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_PAIR_MONO THEN
    EXISTS_TAC
     `\x y. ec_fdef(f:A ring,a1,a2,a3,a4,a6) (x,y) (SOME(x2,y1)) /\
            ec_fdef(f,a1,a2,a3,a4,a6) (x,y) (SOME(x2,y2))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PAIR_AND THEN CONJ_TAC THEN
      MATCH_MP_TAC EC_FDEF_COFINITE THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EC_FSPEC_ADD_ZERO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `x1:ecL = x2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
                   `x2:ecL`; `y1:ecL`; `y2:ecL`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; EC_FCOEFF_IN; GSYM ec_fcurve] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC FINITE_PAIR_MONO THEN
    EXISTS_TAC
     `\x y. ec_fdef(f:A ring,a1,a2,a3,a4,a6) (x,y) (SOME(x2,y1)) /\
            ~ec_fat(f,a1,a2,a3,a4,a6) (x,y)
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
                (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) x2)
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))))
              (ring_0 f)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PAIR_AND THEN CONJ_TAC THENL
       [MATCH_MP_TAC EC_FDEF_COFINITE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[] THEN MATCH_MP_TAC EC_FAT_ZERO_FINITE THEN
        ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
         `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1) IN
          ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
          ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3) IN
          ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[EC_FCOEFF_IN]; RING_CARRIER_TAC]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EC_FSPEC_DOUBLE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_PAIR_MONO THEN
  EXISTS_TAC
   `\x y. ec_fdef(f:A ring,a1,a2,a3,a4,a6) (x,y) (SOME(x1,y1)) /\
          ec_fdef(f,a1,a2,a3,a4,a6) (x,y) (SOME(x2,y2)) /\
          ~ec_fat(f,a1,a2,a3,a4,a6) (x,y)
             (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) x2 x1) (ring_0 f)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC FINITE_PAIR_AND THEN CONJ_TAC) THEN
    REWRITE_TAC[] THENL
     [MATCH_MP_TAC EC_FDEF_COFINITE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_FDEF_COFINITE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_FAT_ZERO_FINITE THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EC_FSPEC_ADD_CHORD THEN ASM_REWRITE_TAC[]]);;

let EC_FSPEC_POW = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y)
                                (group_pow
                                  (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                  (ec_generic(f,a1,a2,a3,a4,a6)) n) /\
                              ec_fspec(f,a1,a2,a3,a4,a6) (x,y)
                                (group_pow
                                  (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                  (ec_generic(f,a1,a2,a3,a4,a6)) n) =
                              group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                        (SOME(x,y)) n)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
            (ec_generic(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ec_fcurve; ec_generic; EC_GENERIC_POINT]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[ec_fdef; ec_fspec; SET_RULE `{(x:A,y:A) | F} = {}`;
                FINITE_EMPTY];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ec_generic(f:A ring,a1,a2,a3,a4,a6)`;
    `group_pow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
               (ec_generic(f,a1,a2,a3,a4,a6)) n`] EC_FSPEC_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
      `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `n:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_PAIR_MONO2 THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_FSPEC_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Polynomials with zero derivative, and the Wronskian.                      *)
(* ------------------------------------------------------------------------- *)

let POLY_DERIV_EQ_0 = prove
 (`!k:A ring p.
        integral_domain k /\ p IN ring_carrier(poly_ring k (:1)) /\
        poly_deriv k p = poly_0 k
        ==> ring_char k divides poly_deg k p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_POLY_RING_UNIV] THEN STRIP_TAC THEN
  ASM_CASES_TAC `poly_deg k (p:(1->num)->A) = 0` THEN
  ASM_REWRITE_TAC[DIVIDES_0] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
   `coeff (poly_deg k (p:(1->num)->A) - 1):((1->num)->A)->A`) THEN
  ASM_SIMP_TAC[COEFF_POLY_DERIV; COEFF_POLY_0; SUB_ADD; LE_1] THEN
  ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT; INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM;
               POLY_TOP_EQ_0; RING_OF_NUM_EQ_0] THEN
  ASM_MESON_TAC[POLY_DEG_0]);;

let POLY_DIVIDES_DERIV = prove
 (`!k:A ring p.
        integral_domain k /\
        ring_divides (poly_ring k (:1)) p (poly_deriv k p)
        ==> poly_deriv k p = poly_0 k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_divides]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `p:(1->num)->A`;
                 `poly_deriv k (p:(1->num)->A)`] POLY_DEG_DIVIDES_LE) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] POLY_DEG_DERIV_LE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_POLY_RING_UNIV]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `poly_deg k (p:(1->num)->A) = 0` THENL
   [ASM_MESON_TAC[POLY_DEG_EQ_0; POLY_DERIV_CONST]; ASM_ARITH_TAC]);;

let POLY_WRONSKIAN_EQ_0 = prove
 (`!k:A ring a b.
        field k /\ ring_coprime (poly_ring k (:1)) (a,b) /\
        poly_mul k (poly_deriv k a) b = poly_mul k a (poly_deriv k b)
        ==> ring_char k divides poly_deg k a /\
            ring_char k divides poly_deg k b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[POLY_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_COPRIME_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `UFD(poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_POLY_RING; PID_IMP_UFD]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC POLY_DERIV_EQ_0 THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC POLY_DIVIDES_DERIV THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC RING_COPRIME_DIVPROD_RIGHT_OLD THEN
    EXISTS_TAC `b:(1->num)->A` THEN
    ONCE_REWRITE_TAC[RING_COPRIME_SYM] THEN
    ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER] THEN
    USE_THEN "w" SUBST1_TAC THEN MATCH_MP_TAC RING_DIVIDES_RMUL;
    MATCH_MP_TAC RING_COPRIME_DIVPROD_LEFT_OLD THEN
    EXISTS_TAC `a:(1->num)->A` THEN
    ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER] THEN
    USE_THEN "w" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_DIVIDES_LMUL] THEN
  ASM_SIMP_TAC[RING_DIVIDES_REFL; POLY_DERIV_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The pencil a - u * b of polynomials.                                      *)
(* ------------------------------------------------------------------------- *)

let FINITE_SUBSINGLETON = prove
 (`!s:A->bool. (!x y. x IN s /\ y IN s ==> x = y) ==> FINITE s`,
  GEN_TAC THEN ASM_CASES_TAC `s:A->bool = {}` THEN
  ASM_REWRITE_TAC[FINITE_EMPTY] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:A` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a:A}` THEN
  REWRITE_TAC[FINITE_SING] THEN ASM SET_TAC[]);;

let POLY_PENCIL_ROOTS = prove
 (`!k:A ring a b u.
        a IN ring_carrier(poly_ring k (:1)) /\
        b IN ring_carrier(poly_ring k (:1)) /\ u IN ring_carrier k
        ==> {x | x IN ring_carrier k /\
                 poly_eval k a x = ring_mul k u (poly_eval k b x)} =
            {x | x IN ring_carrier k /\
                 poly_eval k (poly_sub k a (poly_mul k (poly_const k u) b)) x =
                 ring_0 k}`,
  REWRITE_TAC[IN_POLY_RING_UNIV] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_MUL; POLY_EVAL_CONST;
               RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; POLY_EVAL; RING_MUL]);;

let POLY_PENCIL_DEG_LE = prove
 (`!k:A ring a b u.
        a IN ring_carrier(poly_ring k (:1)) /\
        b IN ring_carrier(poly_ring k (:1)) /\ u IN ring_carrier k
        ==> poly_deg k (poly_sub k a (poly_mul k (poly_const k u) b)) <=
            MAX (poly_deg k a) (poly_deg k b)`,
  REWRITE_TAC[IN_POLY_RING_UNIV] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_const k (u:A):(1->num)->A`;
                 `b:(1->num)->A`] POLY_DEG_MUL_LE) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(1->num)->A`;
                 `poly_mul k (poly_const k (u:A)) (b:(1->num)->A)`]
        POLY_DEG_SUB_LE) THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST; POLY_DEG_CONST] THEN
  ARITH_TAC);;

let FINITE_POLY_PENCIL_DEG_LT = prove
 (`!k:A ring a b.
        field k /\ a IN ring_carrier(poly_ring k (:1)) /\
        b IN ring_carrier(poly_ring k (:1))
        ==> FINITE {u | u IN ring_carrier k /\
                        poly_deg k (poly_sub k a
                                    (poly_mul k (poly_const k u) b)) <
                        MAX (poly_deg k a) (poly_deg k b)}`,
  let lemma = INTEGRAL_DOMAIN_RULE
   `!k:A ring u v p q.
        integral_domain k /\ u IN ring_carrier k /\ v IN ring_carrier k /\
        p IN ring_carrier k /\ q IN ring_carrier k /\
        ring_sub k p (ring_mul k u q) = ring_0 k /\
        ring_sub k p (ring_mul k v q) = ring_0 k /\ ~(u = v)
        ==> p = ring_0 k /\ q = ring_0 k` in
  REWRITE_TAC[IN_POLY_RING_UNIV] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `d = MAX (poly_deg k (a:(1->num)->A)) (poly_deg k (b:(1->num)->A))` THEN
  MATCH_MP_TAC FINITE_SUBSINGLETON THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `poly_sub k a (poly_mul k (poly_const k (v:A)) b):(1->num)->A`;
    `d:num`] COEFF_ABOVE_DEG) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `poly_sub k a (poly_mul k (poly_const k (u:A)) b):(1->num)->A`;
    `d:num`] COEFF_ABOVE_DEG) THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_MUL;
               RING_POLYNOMIAL_CONST] THEN
  ASM_SIMP_TAC[COEFF_POLY_SUB; COEFF_POLY_LMUL;
               RING_POLYNOMIAL_IMP_POWERSERIES] THEN
  SUBGOAL_THEN
   `~(coeff d (a:(1->num)->A) = ring_0 k) \/
    ~(coeff d (b:(1->num)->A) = ring_0 k)`
  MP_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP (ARITH_RULE
     `MAX m n = d ==> d = m \/ d = n`)) THEN
    ASM_MESON_TAC[POLY_TOP_EQ_0; POLY_DEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff d (a:(1->num)->A) IN ring_carrier k /\
    coeff d (b:(1->num)->A) IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT]; ALL_TAC] THEN
  SPEC_TAC(`coeff d (a:(1->num)->A)`,`p:A`) THEN
  SPEC_TAC(`coeff d (b:(1->num)->A)`,`q:A`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `v:A`; `p:A`; `q:A`] lemma) THEN
  ASM_REWRITE_TAC[]);;

let POLY_PENCIL_NONZERO = prove
 (`!k:A ring a b u.
        field k /\ ring_coprime (poly_ring k (:1)) (a,b) /\
        ~(MAX (poly_deg k a) (poly_deg k b) = 0) /\ u IN ring_carrier k
        ==> ~(poly_sub k a (poly_mul k (poly_const k u) b) = poly_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_COPRIME_IN_CARRIER) THEN
  SUBGOAL_THEN `poly_const k (u:A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `a:(1->num)->A`;
    `ring_mul (poly_ring k (:1)) (poly_const k (u:A)) (b:(1->num)->A)`]
    RING_SUB_EQ_0) THEN
  ASM_SIMP_TAC[RING_MUL] THEN REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit (poly_ring k (:1)) (b:(1->num)->A)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_coprime]) THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL] THEN REWRITE_TAC[POLY_CLAUSES] THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[RING_DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `b:(1->num)->A`] POLY_DEG_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_const k (u:A):(1->num)->A`;
                 `b:(1->num)->A`] POLY_DEG_MUL_LE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_POLY_RING_UNIV]) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POLYNOMIAL_CONST;
               POLY_DEG_CONST] THEN
  UNDISCH_TAC
   `~(MAX (poly_deg k (a:(1->num)->A)) (poly_deg k (b:(1->num)->A)) = 0)` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let POLY_PENCIL_REPEATED_ROOT = prove
 (`!k:A ring a b u x.
        field k /\ ring_coprime (poly_ring k (:1)) (a,b) /\
        u IN ring_carrier k /\ x IN ring_carrier k /\
        ring_divides (poly_ring k (:1))
         (poly_pow k (poly_sub k (poly_var k one) (poly_const k x)) 2)
         (poly_sub k a (poly_mul k (poly_const k u) b)) /\
        poly_eval k (poly_sub k a (poly_mul k (poly_const k u) b)) x = ring_0 k
        ==> ~(poly_eval k b x = ring_0 k) /\
            u = ring_div k (poly_eval k a x) (poly_eval k b x) /\
            poly_eval k (poly_sub k (poly_mul k (poly_deriv k a) b)
                                    (poly_mul k a (poly_deriv k b))) x =
            ring_0 k`,
  let lemma = prove
   (`!f:A ring a0 b0 a1 b1 u.
        field f /\ a0 IN ring_carrier f /\ b0 IN ring_carrier f /\
        a1 IN ring_carrier f /\ b1 IN ring_carrier f /\ u IN ring_carrier f /\
        ~(a0 = ring_0 f /\ b0 = ring_0 f) /\
        ring_sub f a0 (ring_mul f u b0) = ring_0 f /\
        ring_sub f a1 (ring_mul f u b1) = ring_0 f
        ==> ~(b0 = ring_0 f) /\ u = ring_div f a0 b0 /\
            ring_sub f (ring_mul f a1 b0) (ring_mul f a0 b1) = ring_0 f`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_COPRIME_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `a:(1->num)->A`; `b:(1->num)->A`]
    COPRIME_POLY_NO_COMMON_ROOT_I) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_REFL; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REPEATED_ROOT_POLY_DERIV_ZERO o
    CONJ (ASSUME `(x:A) IN ring_carrier k`)) THEN
  UNDISCH_TAC `poly_eval k (poly_sub k a (poly_mul k (poly_const k u) b)) x =
               ring_0 (k:A ring)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_POLY_RING_UNIV]) THEN
  ASM_SIMP_TAC[POLY_DERIV_SUB; POLY_DERIV_CMUL;
               RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_MUL;
               RING_POLYNOMIAL_CONST] THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_MUL; POLY_EVAL_CONST;
               RING_POLYNOMIAL_POLY_DERIV; RING_POLYNOMIAL_MUL;
               RING_POLYNOMIAL_CONST] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC lemma THEN
  ASM_REWRITE_TAC[POLY_EVAL]);;

(* ------------------------------------------------------------------------- *)
(* Counting the roots of a - u * b.                                          *)
(* ------------------------------------------------------------------------- *)

let POLY_ROOTS_LE = prove
 (`!k:A ring a b u.
        field k /\ ring_coprime (poly_ring k (:1)) (a,b) /\
        ~(MAX (poly_deg k a) (poly_deg k b) = 0) /\
        u IN ring_carrier k
        ==> FINITE {x | x IN ring_carrier k /\
                        poly_eval k a x = ring_mul k u (poly_eval k b x)} /\
            CARD {x | x IN ring_carrier k /\
                      poly_eval k a x = ring_mul k u (poly_eval k b x)}
            <= MAX (poly_deg k a) (poly_deg k b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_COPRIME_IN_CARRIER) THEN
  ASM_SIMP_TAC[POLY_PENCIL_ROOTS] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(1->num)->A`; `b:(1->num)->A`; `u:A`]
    POLY_PENCIL_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(1->num)->A`; `b:(1->num)->A`; `u:A`]
    POLY_PENCIL_DEG_LE) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `poly_sub k a (poly_mul k (poly_const k (u:A)) b):(1->num)->A`]
    POLY_ROOT_BOUND) THEN
  ASM_REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_POLY_RING_UNIV]) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; IN_POLY_RING_UNIV;
               RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_MUL;
               RING_POLYNOMIAL_CONST] THEN
  MESON_TAC[LE_TRANS]);;

let POLY_ROOTS_EXIST = prove
 (`!k:A ring a b.
        algebraically_closed_field k /\
        ring_coprime (poly_ring k (:1)) (a,b) /\
        ~(MAX (poly_deg k a) (poly_deg k b) = 0)
        ==> FINITE {u | u IN ring_carrier k /\
                        {x | x IN ring_carrier k /\
                             poly_eval k a x =
                             ring_mul k u (poly_eval k b x)} = {}}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_COPRIME_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{u | u IN ring_carrier k /\
         poly_deg k (poly_sub k a (poly_mul k (poly_const k u) b)) <
         MAX (poly_deg k a) (poly_deg k (b:(1->num)->A))}` THEN
  ASM_SIMP_TAC[FINITE_POLY_PENCIL_DEG_LT] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `u:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[POLY_PENCIL_ROOTS] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `~(m = 0) /\ d = 0 ==> d < m`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `poly_sub k a (poly_mul k (poly_const k (u:A)) b):(1->num)->A` o
   CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_POLY_RING_UNIV]) THEN
  ASM_SIMP_TAC[IN_POLY_RING_UNIV; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_MUL;
               RING_POLYNOMIAL_CONST]);;

let POLY_ROOTS_GENERIC = prove
 (`!k:A ring a b.
        algebraically_closed_field k /\
        ring_coprime (poly_ring k (:1)) (a,b) /\
        ~(poly_mul k (poly_deriv k a) b = poly_mul k a (poly_deriv k b))
        ==> FINITE {u | u IN ring_carrier k /\
                        ~(CARD {x | x IN ring_carrier k /\
                                    poly_eval k a x =
                                    ring_mul k u (poly_eval k b x)} =
                          MAX (poly_deg k a) (poly_deg k b))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_COPRIME_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_polynomial k (a:(1->num)->A) /\ ring_polynomial k (b:(1->num)->A)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(MAX (poly_deg k (a:(1->num)->A)) (poly_deg k (b:(1->num)->A)) = 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `MAX m n = 0 <=> m = 0 /\ n = 0`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:(1->num)->A`] POLY_DEG_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `b:(1->num)->A`] POLY_DEG_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(poly_mul k (poly_deriv k a) b =
                   poly_mul k (a:(1->num)->A) (poly_deriv k b))` THEN
    ASM_SIMP_TAC[POLY_DERIV_CONST; POLY_MUL_0; RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_sub k (poly_mul k (poly_deriv k a) b)
                 (poly_mul k a (poly_deriv k b)) = poly_0 (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
      `ring_mul (poly_ring k (:1)) (poly_deriv k a) (b:(1->num)->A)`;
      `ring_mul (poly_ring k (:1)) (a:(1->num)->A) (poly_deriv k b)`]
      RING_SUB_EQ_0) THEN
    ASM_SIMP_TAC[RING_MUL; POLY_DERIV_IN_CARRIER] THEN
    REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{u | u IN ring_carrier k /\
         poly_deg k (poly_sub k a (poly_mul k (poly_const k u) b)) <
         MAX (poly_deg k a) (poly_deg k (b:(1->num)->A))} UNION
    IMAGE (\x. ring_div k (poly_eval k a x) (poly_eval k b x))
     {x | x IN ring_carrier k /\
          poly_eval k (poly_sub k (poly_mul k (poly_deriv k a) b)
                                  (poly_mul k a (poly_deriv k b))) x =
          ring_0 k}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_POLY_PENCIL_DEG_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_IMAGE THEN
      MP_TAC(ISPECL [`k:A ring`;
        `poly_sub k (poly_mul k (poly_deriv k a) b)
                    (poly_mul k a (poly_deriv k b)):(1->num)->A`]
        POLY_ROOT_BOUND) THEN
      ASM_SIMP_TAC[CONJUNCT2 POLY_RING_CLAUSES; IN_POLY_RING_UNIV;
                   RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_MUL;
                   RING_POLYNOMIAL_POLY_DERIV]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
  X_GEN_TAC `u:A` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `poly_deg k (poly_sub k a (poly_mul k (poly_const k u) b)) <
    MAX (poly_deg k a) (poly_deg k (b:(1->num)->A))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `poly_deg k (poly_sub k a (poly_mul k (poly_const k u) b)) =
    MAX (poly_deg k a) (poly_deg k (b:(1->num)->A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:(1->num)->A`; `b:(1->num)->A`; `u:A`]
      POLY_PENCIL_DEG_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(1->num)->A`; `b:(1->num)->A`; `u:A`]
    POLY_PENCIL_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `poly_sub k a (poly_mul k (poly_const k u) b):(1->num)->A`]
    POLY_SQUAREFREE_ROOT_COUNT_EXPLICIT) THEN
  ASM_SIMP_TAC[POLY_PENCIL_ROOTS; CONJUNCT2 POLY_RING_CLAUSES;
               IN_POLY_RING_UNIV; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_MUL;
               RING_POLYNOMIAL_CONST] THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(1->num)->A`; `b:(1->num)->A`; `u:A`; `x:A`]
    POLY_PENCIL_REPEATED_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `x:A` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over an algebraically closed field there are two points above x when     *)
(* none of them is fixed by negation.                                        *)
(* ------------------------------------------------------------------------- *)

let ALGCLOSED_QUADRATIC_ROOT = prove
 (`!f:A ring c d.
        algebraically_closed_field f /\
        c IN ring_carrier f /\ d IN ring_carrier f
        ==> ?y. y IN ring_carrier f /\
                ring_add f (ring_pow f y 2) (ring_mul f c y) = d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `poly_sub f (poly_add f (poly_pow f (poly_var f one) 2)
                           (poly_mul f (poly_const f c) (poly_var f one)))
               (poly_const f d):(1->num)->A` o
   CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  REWRITE_TAC[IN_POLY_RING_UNIV] THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_POW;
               RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
               RING_POLYNOMIAL_VAR] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `2 <= n ==> ~(n:num = 0)`) THEN
    MATCH_MP_TAC POLY_DEG_GE_COEFF THEN EXISTS_TAC `2:num` THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_ADD;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_MUL;
                 RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR; LE_REFL] THEN
    ASM_SIMP_TAC[COEFF_POLY_SUB; COEFF_POLY_ADD; COEFF_POLY_VARPOW;
                 COEFF_POLY_LMUL; COEFF_POLY_VAR; COEFF_POLY_CONST;
                 RING_POWERSERIES_VAR; ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_SUB_RZERO; RING_1;
                 FIELD_NONTRIVIAL];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_ADD; POLY_EVAL_POW; POLY_EVAL_MUL;
                 POLY_EVAL_VAR; POLY_EVAL_CONST; RING_POLYNOMIAL_ADD;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_MUL;
                 RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_ADD; RING_POW; RING_MUL]]);;

let EC_CURVE_YS_ALGCLOSED = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f /\
        (!y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
             ==> ~(ring_add f (ring_mul f (ring_of_num f 2) y)
                              (ring_add f (ring_mul f a1 x) a3) = ring_0 f))
        ==> FINITE {y | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))} /\
            CARD {y | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))} = 2`,
  let lemma = INTEGRAL_DOMAIN_RULE
   `!f:A ring a1 a2 a3 a4 a6 x y y0.
      integral_domain f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
      a3 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      x IN ring_carrier f /\ y IN ring_carrier f /\ y0 IN ring_carrier f /\
      ring_add f (ring_pow f y0 2)
       (ring_mul f (ring_add f (ring_mul f a1 x) a3) y0) =
      ring_add f (ring_pow f x 3)
       (ring_add f (ring_mul f a2 (ring_pow f x 2))
                   (ring_add f (ring_mul f a4 x) a6))
      ==> (ring_add f (ring_pow f y 2)
            (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
           ring_add f (ring_pow f x 3)
            (ring_add f (ring_mul f a2 (ring_pow f x 2))
                        (ring_add f (ring_mul f a4 x) a6)) <=>
           y = y0 \/
           y = ring_neg f (ring_add f y0 (ring_add f (ring_mul f a1 x) a3)))`
  and lemma2 = RING_RULE
   `!f:A ring y0 c.
        y0 IN ring_carrier f /\ c IN ring_carrier f /\
        y0 = ring_neg f (ring_add f y0 c)
        ==> ring_add f (ring_mul f (ring_of_num f 2) y0) c = ring_0 f` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_mul f a1 x) (a3:A)`;
    `ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) (a6:A)))`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{y | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))} =
    {y0, ring_neg f (ring_add f y0 (ring_add f (ring_mul f a1 x) (a3:A)))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY; ec_curve] THEN
    X_GEN_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(y:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(TAUT `~p /\ ~q ==> ~(p \/ q)`) THEN
      CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[] THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(y0 = ring_neg f (ring_add f y0 (ring_add f (ring_mul f a1 x) (a3:A))))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y0:A`) THEN
    ASM_REWRITE_TAC[ec_curve] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y0:A`; `y0:A`] lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> ~p`) THEN DISCH_TAC THEN
    MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* An element outside a normal subgroup has a power outside it whose         *)
(* order modulo the subgroup is prime.                                       *)
(* ------------------------------------------------------------------------- *)

let NORMAL_SUBGROUP_PRIME_STEP = prove
 (`!G s x:A.
        FINITE(group_carrier G) /\ s normal_subgroup_of G /\
        x IN group_carrier G /\ ~(x IN s)
        ==> ?l y. prime l /\ y IN group_carrier G /\
                  !j. group_pow G y j IN s <=> l divides j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `right_coset G s (x:A) IN group_carrier(quotient_group G s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `d = group_element_order (quotient_group G s)
                    (right_coset G s (x:A))` THEN
  SUBGOAL_THEN `!k. group_pow G (x:A) k IN s <=> d divides k` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "d" THEN
    ASM_SIMP_TAC[GSYM QUOTIENT_GROUP_POW_EQ_ID; GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:num = 0) /\ ~(d = 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "d" THEN MATCH_MP_TAC FINITE_GROUP_ELEMENT_ORDER_NONZERO THEN
      ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `1:num`) THEN
      ASM_SIMP_TAC[GROUP_POW_1; DIVIDES_REFL]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  MAP_EVERY EXISTS_TAC [`l:num`; `group_pow G (x:A) e`] THEN
  ASM_SIMP_TAC[GROUP_POW; GSYM GROUP_POW_MUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
  ASM_SIMP_TAC[DIVIDES_RMUL2_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Counting l-torsion: an independent pair of subgroups and a cyclic group.  *)
(* ------------------------------------------------------------------------- *)

let CARD_TORSION_SETMUL_LE = prove
 (`!G h k:A->bool l.
        abelian_group G /\ FINITE(group_carrier G) /\
        h subgroup_of G /\ k subgroup_of G /\ h INTER k = {group_id G}
        ==> CARD {x | x IN h /\ group_pow G x l = group_id G} *
            CARD {x | x IN k /\ group_pow G x l = group_id G} <=
            CARD {x | x IN group_carrier G /\ group_pow G x l = group_id G}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = {x | x IN group_carrier G /\
                       group_pow G x l = group_id (G:A group)}` THEN
  SUBGOAL_THEN `(t:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[SUBGROUP_OF_LOWER_ORDER_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN h /\ group_pow G x l = group_id G} = h INTER t /\
    {x | x IN k /\ group_pow G x l = group_id (G:A group)} = k INTER t`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "t" THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h INTER t:A->bool`; `k INTER t:A->bool`]
    CARD_GROUP_SETMUL_MUL) THEN
  SUBGOAL_THEN `FINITE(t:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_INTER; SUBGROUP_OF_INTER] THEN
  SUBGOAL_THEN `(h INTER t) INTER (k INTER t) = {group_id G:A}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `h INTER k = {z:A} /\ z IN t
      ==> (h INTER t) INTER (k INTER t) = {z}`) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID];
    REWRITE_TAC[CARD_SING; MULT_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC SUBSET_TRANS `group_setmul G t (t:A->bool)` THEN
  ASM_SIMP_TAC[GROUP_SETMUL_MONO; INTER_SUBSET; GROUP_SETMUL_SUBGROUP;
               SUBSET_REFL]);;

let CYCLIC_SUBGROUP_TORSION_GE = prove
 (`!G a:A l.
        FINITE(group_carrier G) /\ a IN group_carrier G /\
        l divides group_element_order G a
        ==> l <= CARD {x | x IN group_carrier(subgroup_generated G {a}) /\
                           group_pow G x l = group_id G}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:num` ASSUME_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(group_element_order G (a:A) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GROUP_ELEMENT_ORDER_NONZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(e:num = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order G (group_pow G (a:A) e) = l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_POW; NUMBER_RULE
     `(e:num) divides l * e`] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(subgroup_generated G {group_pow G (a:A) e}))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD(group_carrier(subgroup_generated G {group_pow G (a:A) e}))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_CYCLIC_SUBGROUP_ORDER; GROUP_POW; LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier G:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `{a:A}`]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
    SET_TAC[]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `group_carrier(subgroup_generated G {a:A})`;
                   `{group_pow G (a:A) e}`] SUBGROUP_GENERATED_MINIMAL) THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED; SING_SUBSET] THEN
    ANTS_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    MATCH_MP_TAC IN_SUBGROUP_POW THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ASM_SIMP_TAC[GROUP_POW_EQ_ID]] THEN
  MP_TAC(ISPECL [`subgroup_generated G {group_pow G (a:A) e}`; `x:A`]
    GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED;
               CARD_CYCLIC_SUBGROUP_ORDER; GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The cyclic subgroup generated by an element of maximal order has a        *)
(* complement: take a subgroup k meeting it trivially of maximal size.       *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_MAXORDER_COMPLEMENT = prove
 (`!G a:A.
        abelian_group G /\ FINITE(group_carrier G) /\ a IN group_carrier G /\
        (!x. x IN group_carrier G
             ==> group_element_order G x divides group_element_order G a)
        ==> ?k. k subgroup_of G /\
                group_carrier(subgroup_generated G {a}) INTER k =
                {group_id G} /\
                group_setmul G (group_carrier(subgroup_generated G {a})) k =
                group_carrier G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(subgroup_generated G {a:A})
        ==> ?i. z = group_pow G a i`
  MP_TAC THENL
   [SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated G {a:A}))`
    MP_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_EXPLICIT] THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `{a:A}`] SUBGROUP_SUBGROUP_GENERATED) THEN
  MP_TAC(ISPECL [`G:A group`; `{a:A}`; `a:A`] SUBGROUP_GENERATED_INC_GEN) THEN
  ASM_REWRITE_TAC[IN_SING] THEN
  ABBREV_TAC `A = group_carrier(subgroup_generated G {a:A})` THEN
  ABBREV_TAC `N = group_element_order G (a:A)` THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "pow") THEN
  MP_TAC(ISPEC `\n. ?k:A->bool. k subgroup_of G /\ A INTER k = {group_id G} /\
                                CARD k = n` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`1:num`; `{group_id G:A}`] THEN
      REWRITE_TAC[TRIVIAL_SUBGROUP_OF; CARD_SING] THEN
      MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> s INTER {x} = {x}`) THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID];
      EXISTS_TAC `CARD(group_carrier G:A->bool)` THEN
      X_GEN_TAC `n:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[CARD_SUBSET; SUBGROUP_OF_IMP_SUBSET]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "max" o REWRITE_RULE[LEFT_IMP_EXISTS_THM]) THEN
  EXISTS_TAC `k:A->bool` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `S = group_setmul G A (k:A->bool)` THEN
  SUBGOAL_THEN `(S:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[SUBGROUP_SETMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(A:A->bool) SUBSET S /\ (k:A->bool) SUBSET S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `z:A` THEN DISCH_TAC THENL
     [MAP_EVERY EXISTS_TAC [`z:A`; `group_id G:A`];
      MAP_EVERY EXISTS_TAC [`group_id G:A`; `z:A`]] THEN
    ASM_SMT_TAC[IN_SUBGROUP_ID; GROUP_MUL_RID; GROUP_MUL_LID;
                  SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:A) IN S` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `S:A->bool`; `x:A`]
    NORMAL_SUBGROUP_PRIME_STEP) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `y:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "yS"))))) THEN
  (* The prime l divides N and y^l = a^i w with w in k *)
  SUBGOAL_THEN `(l:num) divides N` MP_TAC THENL
   [USE_THEN "yS" (fun th -> REWRITE_TAC[GSYM th]) THEN
    SUBGOAL_THEN `group_pow G (y:A) N = group_id G` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_EQ_ID]; ASM_SIMP_TAC[IN_SUBGROUP_ID]];
    DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides])] THEN
  SUBGOAL_THEN `~(e:num = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `a:A`] FINITE_GROUP_ELEMENT_ORDER_NONZERO) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "yS" (MP_TAC o SPEC `l:num`) THEN REWRITE_TAC[DIVIDES_REFL] THEN
  EXPAND_TAC "S" THEN REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `w:A`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "yl")))) THEN
  USE_THEN "pow" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(z:A) IN A`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  (* (a^i)^e = 1, so l divides i *)
  SUBGOAL_THEN `group_pow G (group_pow G (a:A) i) e = group_id G`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `group_pow G (group_pow G (a:A) i) e IN A INTER k`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[IN_SING]] THEN
    REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBGROUP_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (group_pow G (a:A) i) e =
                  group_inv G (group_pow G w e)` SUBST1_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[IN_SUBGROUP_POW; IN_SUBGROUP_INV]] THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_RINV_EQ; GROUP_POW] THEN
    ASM_SIMP_TAC[GSYM ABELIAN_GROUP_MUL_POW; GROUP_POW] THEN
    USE_THEN "yl" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_MUL; GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(l:num) divides i` MP_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `a:A`; `(i:num) * e`] GROUP_POW_EQ_ID) THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; DIVIDES_RMUL2_EQ];
    DISCH_THEN(X_CHOOSE_THEN `i':num`
      (SUBST_ALL_TAC o ONCE_REWRITE_RULE[MULT_SYM]) o
      GEN_REWRITE_RULE I [divides])] THEN
  (* Dividing y by a power of a gives an element whose l-th power is w *)
  SUBGOAL_THEN `?y':A. y' IN group_carrier G /\
                       group_mul G y' (group_pow G a i') = y`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `group_div G (y:A) (group_pow G a i')` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_DIV; GROUP_POW];
      REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_INV;
                   GROUP_POW; GROUP_MUL_RID]];
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)] THEN
  SUBGOAL_THEN `!j. group_pow G (y':A) j IN S <=> l divides j`
  (LABEL_TAC "y'S") THENL
   [X_GEN_TAC `j:num` THEN
    REMOVE_THEN "yS" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW] THEN
    MP_TAC(ISPECL [`G:A group`; `S:A->bool`; `group_pow G (y':A) j`;
                   `group_pow G (group_pow G (a:A) i') j`]
      IN_SUBGROUP_MUL_CANCEL) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    ASM_MESON_TAC[SUBSET; IN_SUBGROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (y':A) l = w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `group_pow G (y':A) l`; `w:A`;
                   `group_pow G (group_pow G (a:A) i') l`]
      GROUP_MUL_RCANCEL) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "yl" MP_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_POW_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[abelian_group; GROUP_POW];
    ALL_TAC] THEN
  (* Adding that element to k gives a larger subgroup meeting A trivially *)
  MP_TAC(ISPECL [`G:A group`; `{y':A}`] SUBGROUP_SUBGROUP_GENERATED) THEN
  MP_TAC(ISPECL [`G:A group`; `{y':A}`; `y':A`]
    SUBGROUP_GENERATED_INC_GEN) THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(subgroup_generated G {y':A})
        ==> ?j. u = group_pow G y' j`
  MP_TAC THENL
   [SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated G {y':A}))`
    MP_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_EXPLICIT] THEN SET_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_SING] THEN
  ABBREV_TAC `Y = group_carrier(subgroup_generated G {y':A})` THEN
  DISCH_THEN(LABEL_TAC "ypow") THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_setmul G k (Y:A->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_SETMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `A INTER group_setmul G k (Y:A->bool) = {group_id G}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING] THEN X_GEN_TAC `t:A` THEN
    EQ_TAC THENL
     [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_ID]] THEN
    REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `w':A` (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC))) THEN
    USE_THEN "ypow" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(u:A) IN Y`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(w':A) IN group_carrier G /\ w' IN S` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G w' (group_pow G y' j) IN (S:A->bool)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(l:num) divides j` MP_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `S:A->bool`; `w':A`;
                     `group_pow G (y':A) j`] IN_SUBGROUP_MUL_CANCEL) THEN
      ASM_SIMP_TAC[GROUP_POW];
      DISCH_THEN(X_CHOOSE_THEN `j':num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [divides])] THEN
    SUBGOAL_THEN `group_mul G w' (group_pow G (y':A) (l * j')) IN A INTER k`
    MP_TAC THENL
     [ASM_REWRITE_TAC[IN_INTER] THEN
      ASM_SIMP_TAC[GROUP_POW_MUL; IN_SUBGROUP_MUL; IN_SUBGROUP_POW];
      ASM_REWRITE_TAC[IN_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(k:A->bool) < CARD(group_setmul G k (Y:A->bool))`
  MP_TAC THENL
   [ALL_TAC;
    USE_THEN "max" (MP_TAC o SPECL
     [`CARD(group_setmul G k (Y:A->bool))`;
      `group_setmul G k (Y:A->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `CARD(k:A->bool) = m` THEN ARITH_TAC] THEN
  MATCH_MP_TAC CARD_PSUBSET THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier G:A->bool` THEN
    ASM_SIMP_TAC[GROUP_SETMUL; SUBGROUP_OF_IMP_SUBSET]] THEN
  REWRITE_TAC[PSUBSET_ALT; SUBSET; group_setmul; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A`; `group_id G:A`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN
    ASM_MESON_TAC[GROUP_MUL_RID; SUBGROUP_OF_IMP_SUBSET; SUBSET];
    EXISTS_TAC `y':A` THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`group_id G:A`; `y':A`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID];
      DISCH_TAC THEN
      SUBGOAL_THEN `(y':A) IN S` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "y'S" (MP_TAC o SPEC `1:num`) THEN
      ASM_SIMP_TAC[GROUP_POW_1; DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1]]]);;

(* ------------------------------------------------------------------------- *)
(* A finite abelian group with #G[l] <= l for all primes l is cyclic.        *)
(* ------------------------------------------------------------------------- *)

let FINITE_ABELIAN_GROUP_CYCLIC_TORSION = prove
 (`!G:A group.
        abelian_group G /\ FINITE(group_carrier G) /\
        (!l. prime l
             ==> CARD {x | x IN group_carrier G /\
                           group_pow G x l = group_id G} <= l)
        ==> cyclic_group G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group` ABELIAN_GROUP_ORDER_DIVIDES_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`] ABELIAN_GROUP_MAXORDER_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[cyclic_group] THEN EXISTS_TAC `a:A` THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_EQ] THEN
  SUBGOAL_THEN `k SUBSET {group_id G:A}` ASSUME_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    TRANS_TAC SUBSET_TRANS
     `group_setmul G (group_carrier (subgroup_generated G {a:A}))
                     {group_id G}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SETMUL_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
      SIMP_TAC[GROUP_SETMUL_RID; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET;
               SUBSET_REFL]]] THEN
  REWRITE_TAC[SUBSET; IN_SING] THEN X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_ELEMENT_ORDER_EQ_1] THEN
  ASM_CASES_TAC `group_element_order G (w:A) = 1` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:num` ASSUME_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(group_element_order G (w:A) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GROUP_ELEMENT_ORDER_NONZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(e:num = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order G (group_pow G (w:A) e) = l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_POW; NUMBER_RULE
     `(e:num) divides l * e`] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `group_pow G (w:A) e`; `l:num`]
    GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_pow G (w:A) e IN k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBGROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `l divides group_element_order G (a:A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `group_carrier(subgroup_generated G {a:A})`;
                 `k:A->bool`; `l:num`] CARD_TORSION_SETMUL_LE) THEN
  ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`; `l:num`] CYCLIC_SUBGROUP_TORSION_GE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `2 <= CARD {x | x IN k /\ group_pow G x l = group_id (G:A group)}`
  MP_TAC THENL
   [TRANS_TAC LE_TRANS `CARD {group_pow G (w:A) e, group_id G}` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
      CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
        ASM_SMT_TAC[IN_SUBGROUP_ID; GROUP_POW_ID];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier G:A->bool` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET
          (ASSUME `(k:A->bool) subgroup_of G`)) THEN
        SET_TAC[]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`CARD {x | x IN k /\ group_pow G x l = group_id (G:A group)}`,`b:num`;
    `CARD {x | x IN group_carrier(subgroup_generated G {a}) /\
               group_pow G x l = group_id (G:A group)}`,`c:num`;
    `CARD {x | x IN group_carrier G /\
               group_pow G x l = group_id (G:A group)}`,`t:num`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `c:num`; `2:num`; `b:num`] LE_MULT2) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main theorem, first with the second factor the exponent of G.         *)
(* ------------------------------------------------------------------------- *)

let FINITE_ABELIAN_GROUP_TWO_CYCLIC_EXPLICIT = prove
 (`!G:A group.
        abelian_group G /\ FINITE(group_carrier G) /\
        (!l. prime l
             ==> CARD {x | x IN group_carrier G /\
                           group_pow G x l = group_id G} <= l EXP 2)
        ==> ?a m. a IN group_carrier G /\
                  (!x. x IN group_carrier G
                       ==> group_element_order G x divides
                           group_element_order G a) /\
                  m divides group_element_order G a /\
                  G isomorphic_group
                  prod_group (integer_mod_group m)
                             (integer_mod_group (group_element_order G a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group` ABELIAN_GROUP_ORDER_DIVIDES_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`] ABELIAN_GROUP_MAXORDER_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE(k:A->bool) /\ k SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group(subgroup_generated G (k:A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_ABELIAN_GROUP_CYCLIC_TORSION THEN
    ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; SUBGROUP_GENERATED] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `l divides group_element_order G (a:A)` THENL
     [MP_TAC(ISPECL [`G:A group`; `group_carrier(subgroup_generated G {a:A})`;
                     `k:A->bool`; `l:num`] CARD_TORSION_SETMUL_LE) THEN
      ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
      MP_TAC(ISPECL [`G:A group`; `a:A`; `l:num`]
        CYCLIC_SUBGROUP_TORSION_GE) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN
      MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
       [`CARD {x | x IN k /\ group_pow G x l = group_id (G:A group)}`,
        `b:num`;
        `CARD {x | x IN group_carrier(subgroup_generated G {a}) /\
                   group_pow G x l = group_id (G:A group)}`,`c:num`;
        `CARD {x | x IN group_carrier G /\
                   group_pow G x l = group_id (G:A group)}`,`t:num`] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`l:num`; `c:num`; `b:num`; `b:num`] LE_MULT2) THEN
      REWRITE_TAC[LE_REFL] THEN
      MP_TAC(SPECL [`l:num`; `b:num`; `l:num`] LE_MULT_LCANCEL) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[EXP_2]) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC LE_TRANS `CARD {group_id G:A}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_SING] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `x:A`; `l:num`;
                     `group_element_order G (a:A)`]
        GROUP_POW_COPRIME_EQ_ID) THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GROUP_POW_EQ_ID];
      REWRITE_TAC[CARD_SING] THEN ASM_SIMP_TAC[PRIME_IMP_NZ; LE_1]];
    ALL_TAC] THEN
  EXISTS_TAC `CARD(k:A->bool)` THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `subgroup_generated G (k:A->bool)`
      CYCLIC_GROUP_ELEMENT_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
   `prod_group (subgroup_generated G (k:A->bool))
       (subgroup_generated G (group_carrier(subgroup_generated G {a:A})))` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[isomorphic_group] THEN
    EXISTS_TAC `\(x:A,y:A). group_mul G x y` THEN
    MP_TAC(ISPECL [`G:A group`; `k:A->bool`;
                   `group_carrier(subgroup_generated G {a:A})`]
      GROUP_ISOMORPHISM_GROUP_MUL_ALT) THEN
    ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[INTER_COMM] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[GROUP_SETMUL_SYM;
                    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      ASM_SMT_TAC[abelian_group; SUBSET;
                    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `subgroup_generated G (k:A->bool)`
        ISOMORPHIC_FINITE_CYCLIC_INTEGER_MOD_GROUP) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      REWRITE_TAC[SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED] THEN
      ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
      REWRITE_TAC[isomorphic_group] THEN
      EXISTS_TAC `group_zpow G (a:A)` THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_GROUP_ZPOW_GEN]]]);;

let FINITE_ABELIAN_GROUP_TWO_CYCLIC = prove
 (`!G:A group.
        abelian_group G /\ FINITE(group_carrier G) /\
        (!l. prime l
             ==> CARD {x | x IN group_carrier G /\
                           group_pow G x l = group_id G} <= l EXP 2)
        ==> ?m n. m divides n /\
                  G isomorphic_group
                  prod_group (integer_mod_group m) (integer_mod_group n)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_ABELIAN_GROUP_TWO_CYCLIC_EXPLICIT) THEN
  MESON_TAC[]);;

let FINITE_ABELIAN_GROUP_TWO_CYCLIC_EQ = prove
 (`!G:A group n.
        abelian_group G /\ FINITE(group_carrier G) /\
        CARD(group_carrier G) = n EXP 2 /\
        (!x. x IN group_carrier G ==> group_pow G x n = group_id G) /\
        (!l. prime l
             ==> CARD {x | x IN group_carrier G /\
                           group_pow G x l = group_id G} <= l EXP 2)
        ==> G isomorphic_group
            prod_group (integer_mod_group n) (integer_mod_group n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group` FINITE_ABELIAN_GROUP_TWO_CYCLIC_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `group_element_order G (a:A) divides n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `~(group_element_order G (a:A) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GROUP_ELEMENT_ORDER_NONZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(m:num = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier G:A->bool) =
                m * group_element_order G (a:A)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      ISOMORPHIC_GROUP_ORDER)) THEN
    ASM_SIMP_TAC[PROD_GROUP; CARD_CROSS; FINITE_INTEGER_MOD_GROUP;
                 ORDER_INTEGER_MOD_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `m = n /\ group_element_order G (a:A) = n` MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC
   `CARD(group_carrier G:A->bool) = m * group_element_order G a` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `m divides group_element_order G (a:A)` THEN
  UNDISCH_TAC `group_element_order G (a:A) divides n` THEN
  UNDISCH_TAC `~(group_element_order G (a:A) = 0)` THEN
  UNDISCH_TAC `~(m:num = 0)` THEN
  SPEC_TAC(`group_element_order G (a:A)`,`N:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(n EXP 2 = 0)` MP_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0];
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(m:num) <= N /\ N <= n` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`m:num`; `N:num`] DIVIDES_LE) THEN
    MP_TAC(SPECL [`N:num`; `n:num`] DIVIDES_LE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:num) = n` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `n:num`; `N:num`; `n:num`] LT_MULT2) THEN
    MP_TAC(SPECL [`m:num`; `N:num`; `N:num`] LE_MULT_RCANCEL) THEN
    UNDISCH_TAC `n EXP 2 = m * N` THEN ASM_REWRITE_TAC[EXP_2] THEN
    ARITH_TAC;
    UNDISCH_TAC `n EXP 2 = m * n` THEN
    ASM_REWRITE_TAC[EXP_2; EQ_MULT_RCANCEL] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The x-coordinate of n xi in lowest terms, its values at points, and       *)
(* separability of [n] when the characteristic does not divide n.            *)
(* ------------------------------------------------------------------------- *)

let EC_GENERIC_POW_X = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0)
        ==> ?x y a b.
              group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                        (ec_generic(f,a1,a2,a3,a4,a6)) n = SOME(x,y) /\
              ring_coprime (poly_ring f (:1)) (a,b) /\
              ~(b = ring_0(poly_ring f (:1))) /\
              ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) x
                       (ec_fpoly(f,a1,a2,a3,a4,a6) b) =
              ec_fpoly(f,a1,a2,a3,a4,a6) a /\
              MAX (poly_deg f a) (poly_deg f b) = n EXP 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `&n:int`]
    EC_FDEG_GENERIC_ZPOW) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FODD_SUBGROUP) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW; INT_OF_NUM_POW; INT_OF_NUM_EQ] THEN
  DISCH_THEN(MP_TAC o SPECL [`ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `&n:int`] o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_POW] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[EC_FODD_SUBGROUP]; ALL_TAC] THEN
  SPEC_TAC(`group_pow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
                      (ec_generic(f,a1,a2,a3,a4,a6)) n`,
           `p:(ecL#ecL)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_fdeg; ec_height] THEN ASM_REWRITE_TAC[EQ_SYM_EQ; EXP_EQ_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:ecL`; `y:ecL`] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x:ecL,y:ecL)`] EC_FODD_RATIONAL) THEN
  ASM_REWRITE_TAC[ec_rational] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `x:ecL`]
    RATFUN_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`x:ecL`; `y:ecL`; `a:(1->num)->A`; `b:(1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ec_fdeg(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) = n EXP 2` THEN
  REWRITE_TAC[ec_fdeg; ec_height] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RATFUN_HEIGHT_COPRIME THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ratfun]);;

let POLY_COPRIME_ROOT = prove
 (`!f:A ring a b x.
        field f /\ ring_coprime (poly_ring f (:1)) (a,b) /\
        x IN ring_carrier f /\ poly_eval f a x = ring_0 f
        ==> ~(poly_eval f b x = ring_0 f)`,
  MESON_TAC[COPRIME_POLY_NO_COMMON_ROOT_I; FIELD_EXTENSION_REFL]);;

let FIELD_DIV_MUL_CANCEL = prove
 (`!r x w:A. field r /\ x IN ring_carrier r /\ w IN ring_carrier r /\
             ~(w = ring_0 r)
             ==> ring_div r (ring_mul r x w) w = x`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let EC_FAT_RATFUN = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z a b u.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ring_coprime (poly_ring f (:1)) (a,b) /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                 (ec_fpoly(f,a1,a2,a3,a4,a6) b) =
        ec_fpoly(f,a1,a2,a3,a4,a6) a
        ==> (ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z u <=>
             u IN ring_carrier f /\
             poly_eval f a x0 = ring_mul f u (poly_eval f b x0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_coprime]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `a:(1->num)->A`] EC_FAT_FPOLY) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `b:(1->num)->A`] EC_FAT_FPOLY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[EC_FAT_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                         `x0:A`; `y0:A`;
                         `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) a`]
                 EC_FAT_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
      [SYM th]) THEN
    MATCH_MP_TAC EC_FAT_MUL THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ASM_CASES_TAC `poly_eval f b (x0:A) = ring_0 f` THENL
   [MP_TAC(ISPECL [`f:A ring`; `a:(1->num)->A`; `b:(1->num)->A`; `x0:A`]
      POLY_COPRIME_ROOT) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b = ring_0(poly_ring (f:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(poly_eval f (ring_0(poly_ring f (:1))) (x0:A) = ring_0 f)` THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVAL_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `z = ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) a) (ec_fpoly(f,a1,a2,a3,a4,a6) b) /\
    u = ring_div f (poly_eval f a x0) (poly_eval f b x0)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl o SPEC_ALL) o
        check (fun th ->
          rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) a`)) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_MUL_CANCEL THEN
      ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; ring_monomorphism;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FIELD_DIV_MUL_CANCEL THEN ASM_SIMP_TAC[POLY_EVAL]];
    MATCH_MP_TAC EC_FAT_DIV THEN ASM_REWRITE_TAC[]]);;

let ec_fsep = define
 `ec_fsep(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (p:(ecL#ecL)option) <=>
        ec_fodd(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE) /\
        !x y a b. p = SOME(x,y) /\ ring_coprime (poly_ring f (:1)) (a,b) /\
                  ~(b = ring_0(poly_ring f (:1))) /\
                  ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) x
                           (ec_fpoly(f,a1,a2,a3,a4,a6) b) =
                  ec_fpoly(f,a1,a2,a3,a4,a6) a
                  ==> ~(poly_mul f (poly_deriv f a) b =
                        poly_mul f a (poly_deriv f b))`;;

let EC_FSEP_DEG = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) p /\
        ~(ring_char f divides ec_fdeg(f,a1,a2,a3,a4,a6) p)
        ==> ec_fsep(f,a1,a2,a3,a4,a6) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ec_fsep] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_char f divides
                   ec_fdeg(f:A ring,a1,a2,a3,a4,a6) NONE)` THEN
    REWRITE_TAC[ec_fdeg; ec_height; DIVIDES_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:ecL`; `y:ecL`; `a:(1->num)->A`; `b:(1->num)->A`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `p = SOME(x:ecL,y:ecL)` THEN DISCH_THEN SUBST_ALL_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:(1->num)->A`; `b:(1->num)->A`]
    POLY_WRONSKIAN_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(ring_char f divides
                 ec_fdeg(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)))` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fdeg(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) =
    MAX (poly_deg f (a:(1->num)->A)) (poly_deg f (b:(1->num)->A))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_fdeg; ec_height] THEN
    MATCH_MP_TAC RATFUN_HEIGHT_COPRIME THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_fodd(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    ASM_REWRITE_TAC[ec_fodd] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN] THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[IN];
    REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ASM_SMT_TAC[]]);;

let EC_FSEP_GENERIC_POW = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n)
        ==> ec_fsep(f,a1,a2,a3,a4,a6)
             (group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                        (ec_generic(f,a1,a2,a3,a4,a6)) n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_FSEP_DEG THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `&n:int`]
    EC_FDEG_GENERIC_ZPOW) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FODD_SUBGROUP) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW; INT_OF_NUM_POW; INT_OF_NUM_EQ] THEN
  STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[EXP_2; RING_CHAR_DIVIDES_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Counting torsion points: for generic u the points with x(nP) = u are two  *)
(* cosets of E[n] and lie above the roots of a - u b.                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_FIBRE = prove
 (`!G (x:A) n.
        abelian_group G /\ x IN group_carrier G
        ==> {y | y IN group_carrier G /\ group_pow G y n = group_pow G x n} =
            IMAGE (group_mul G x)
                  {z | z IN group_carrier G /\ group_pow G z n = group_id G}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `y:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `group_mul G (group_inv G x) (y:A)` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_LID; ABELIAN_GROUP_MUL_POW] THEN
    ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_MUL_LINV; GROUP_POW];
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL; ABELIAN_GROUP_MUL_POW; GROUP_MUL_RID;
                 GROUP_POW]]);;

let GROUP_POW_FIBRE_CARD = prove
 (`!G (x:A) n.
        abelian_group G /\ x IN group_carrier G /\
        FINITE {y | y IN group_carrier G /\
                    group_pow G y n = group_pow G x n}
        ==> FINITE {z | z IN group_carrier G /\
                        group_pow G z n = group_id G} /\
            CARD {y | y IN group_carrier G /\
                      group_pow G y n = group_pow G x n} =
            CARD {z | z IN group_carrier G /\ group_pow G z n = group_id G}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `n:num`] GROUP_POW_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `!z w. z IN {z | z IN group_carrier G /\ group_pow G z n = group_id G} /\
          w IN {z | z IN group_carrier G /\ group_pow G z n = group_id G} /\
          group_mul G x z = group_mul G x (w:A) ==> z = w`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[GROUP_MUL_LCANCEL];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[ETA_AX] o
    MATCH_MP FINITE_IMAGE_INJ_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]);;

let EC_ROOT_FIBRES = prove
 (`!f a1 a2 a3 a4 a6:A a b.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_coprime (poly_ring f (:1)) (a,b) /\
        ~(MAX (poly_deg f a) (poly_deg f b) = 0)
        ==> ?s. FINITE s /\
                !u. u IN ring_carrier f /\ ~(u IN s)
                    ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6)
                                                 (SOME(x,y)) /\
                                        poly_eval f a x =
                                        ring_mul f u (poly_eval f b x)} /\
                        CARD {(x,y) | ec_curve(f,a1,a2,a3,a4,a6)
                                               (SOME(x,y)) /\
                                      poly_eval f a x =
                                      ring_mul f u (poly_eval f b x)} =
                        2 * CARD {t | t IN ring_carrier f /\
                                      poly_eval f a t =
                                      ring_mul f u (poly_eval f b t)} /\
                        ~({(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                                   poly_eval f a x =
                                   ring_mul f u (poly_eval f b x)} = {})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  EXISTS_TAC
   `{u | u IN ring_carrier f /\
         {t | t IN ring_carrier f /\
              poly_eval f a t = ring_mul f u (poly_eval f b t)} = {}} UNION
    IMAGE (\p. ring_div f (poly_eval f a (FST p)) (poly_eval f b (FST p)))
          {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                   ring_add f (ring_mul f (ring_of_num f 2) y)
                              (ring_add f (ring_mul f a1 x) a3) =
                   ring_0 f}` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; EC_TWO_TORSION_FINITE;
               POLY_ROOTS_EXIST] THEN
  X_GEN_TAC `u:A` THEN REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `~((u:A) IN {u | u IN ring_carrier f /\
                    {t | t IN ring_carrier f /\
                         poly_eval f a t =
                         ring_mul f u (poly_eval f (b:(1->num)->A) t)} =
                    {}})` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ABBREV_TAC `r = {t | t IN ring_carrier f /\
                       poly_eval f a t =
                       ring_mul f u (poly_eval f (b:(1->num)->A) t)}` THEN
  SUBGOAL_THEN `FINITE(r:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_MESON_TAC[POLY_ROOTS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:A. t IN r
          ==> {y:A | ec_curve(f,a1,a2,a3,a4,a6) (SOME(t,y))} HAS_SIZE 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:A` THEN EXPAND_TAC "r" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN REWRITE_TAC[HAS_SIZE] THEN
    MATCH_MP_TAC EC_CURVE_YS_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:A` THEN REPEAT DISCH_TAC THEN
    UNDISCH_TAC
     `~(u IN IMAGE (\p. ring_div f (poly_eval f a (FST p))
                                    (poly_eval f b (FST p)))
                   {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ring_add f (ring_mul f (ring_of_num f 2) y)
                              (ring_add f (ring_mul f a1 x) a3) =
                            ring_0 f})` THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY EXISTS_TAC [`t:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(poly_eval f b (t:A) = ring_0 f)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a:(1->num)->A`; `b:(1->num)->A`; `t:A`]
        POLY_COPRIME_ROOT) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_DIV_MUL_CANCEL THEN
    ASM_SIMP_TAC[POLY_EVAL] THEN ASM_MESON_TAC[ring_coprime; POLY_EVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
             poly_eval f a x = ring_mul f u (poly_eval f b x)} =
    {(x,y) | x IN r /\ y IN {y:A | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))}}`
  SUBST1_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[EXTENSION; FORALL_PAIR_THM;
      IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
    REWRITE_TAC[ec_curve] THEN SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A->bool`; `CARD(r:A->bool)`;
                 `\x:A. {y:A | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))}`; `2`]
    HAS_SIZE_PRODUCT_DEPENDENT) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(r:A->bool = {})` THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[HAS_SIZE]) THEN
  ASM_CASES_TAC `{y | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(t,y))} = {}` THEN
  ASM_REWRITE_TAC[CARD_CLAUSES; ARITH_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM; EXTENSION; NOT_IN_EMPTY; FORALL_PAIR_THM;
              IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[]);;

let EC_TORSION_ROOTS = prove
 (`!f a1 a2 a3 a4 a6:A n x y a b.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6)) n = SOME(x,y) /\
        ring_coprime (poly_ring f (:1)) (a,b) /\
        ~(MAX (poly_deg f a) (poly_deg f b) = 0) /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) x
                 (ec_fpoly(f,a1,a2,a3,a4,a6) b) =
        ec_fpoly(f,a1,a2,a3,a4,a6) a
        ==> ?s. FINITE s /\
                !u. u IN ring_carrier f /\ ~(u IN s)
                    ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                                    group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                              p n = NONE} /\
                        CARD {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                                  group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                            p n = NONE} =
                        CARD {t | t IN ring_carrier f /\
                                  poly_eval f a t =
                                  ring_mul f u (poly_eval f b t)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(1->num)->A`; `b:(1->num)->A`] EC_ROOT_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_FSPEC_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `S = {(x',y') | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x',y')) /\
                   ~(ec_fdef(f,a1,a2,a3,a4,a6) (x',y') (SOME(x,y)) /\
                     ec_fspec(f,a1,a2,a3,a4,a6) (x',y') (SOME(x,y)) =
                     group_pow (ec_group(f,a1,a2,a3,a4,a6))
                               (SOME(x',y')) n)}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_NONSINGULAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN
  ABBREV_TAC `G = ec_group(f:A ring,a1,a2,a3,a4,a6)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_GROUP) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GENERIC_POINT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                   `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `n:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN] THEN REWRITE_TAC[ec_fcurve; ec_generic] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN; ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `(s0:A->bool) UNION
    IMAGE (\p. FST(@q. group_pow (G:((A#A)option)group)
                                  (SOME p) n = SOME q)) (S:A#A->bool) UNION
    IMAGE (\p. ec_fval(f:A ring,a1,a2,a3,a4,a6) p (x:ecL)) S UNION
    IMAGE FST {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                       ring_add f (ring_mul f (ring_of_num f 2) y)
                         (ring_add f (ring_mul f a1 x) a3) = ring_0 f}` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; EC_TWO_TORSION_FINITE] THEN
  X_GEN_TAC `u:A` THEN REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Z = {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                           poly_eval f a x =
                           ring_mul f u (poly_eval f b x)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x' y'. ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x',y'))
            ==> ((x',y') IN Z <=>
                 ?v. group_pow G (SOME(x',y')) n = SOME(u,v))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x':A`; `y':A`; `x:ecL`; `a:(1->num)->A`; `b:(1->num)->A`;
                   `u:A`] EC_FAT_RATFUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXPAND_TAC "Z" THEN REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_iff(concl th) &&
      name_of(fst(strip_comb(lhand(concl th)))) = "ec_fat")) THEN
    ASM_CASES_TAC `(x':A,y':A) IN S` THENL
     [MATCH_MP_TAC(TAUT `~p /\ ~q ==> (p <=> q)`) THEN CONJ_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC
         `~(u IN IMAGE (\p. ec_fval(f:A ring,a1,a2,a3,a4,a6) p x) S)` THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(x':A,y':A)` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC EC_FVAL THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_TAC `v:A`) THEN
        UNDISCH_TAC
         `~(u IN IMAGE (\p. FST(@q. group_pow (G:((A#A)option)group)
                                      (SOME p) n = SOME q)) S)` THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(x':A,y':A)` THEN
        ASM_REWRITE_TAC[option_INJ] THEN
        SUBGOAL_THEN `(@q. (u:A,v:A) = q) = (u,v)` SUBST1_TAC THENL
         [MATCH_MP_TAC SELECT_UNIQUE THEN BETA_TAC THEN MESON_TAC[];
          REWRITE_TAC[]]];
      UNDISCH_TAC `~((x':A,y':A) IN S)` THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_ELIM_PAIR_THM] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ec_fdef; ec_fspec] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[option_INJ; PAIR_EQ] THEN
      ASM_SMT_TAC[EC_FREG; EC_FVAL]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[GSYM MEMBER_NOT_EMPTY; EXISTS_PAIR_THM]
     (ASSUME `~(Z:A#A->bool = {})`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_TAC `y0:A`)) THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(x0:A,y0:A) IN Z` THEN EXPAND_TAC "Z" THEN
    SIMP_TAC[IN_ELIM_PAIR_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP
    (ASSUME `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))`) o
    SPECL [`x0:A`; `y0:A`] o check (is_forall o concl)) THEN
  REWRITE_TAC[ASSUME `(x0:A,y0:A) IN Z`] THEN
  DISCH_THEN(X_CHOOSE_TAC `v0:A`) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2 o check (fun th ->
    is_conj(concl th) && is_eq(lhand(concl th)) &&
    lhs(lhand(concl th)) = `group_carrier(G:((A#A)option)group)`)) THEN
  SUBGOAL_THEN `SOME(x0:A,y0:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(u,v0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x0:A,y0:A)`; `n:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add f (ring_mul f (ring_of_num f 2) v0)
                 (ring_add f (ring_mul f a1 u) a3) = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((u:A) IN IMAGE FST
        {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                 ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3) = ring_0 f})` THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `v0:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `v1 = ring_neg f (ring_add f v0 (ring_add f (ring_mul f a1 u) a3)):A` THEN
  SUBGOAL_THEN
   `IMAGE SOME Z =
    {p | p IN group_carrier G /\ group_pow G p n = SOME(u:A,v0:A)} UNION
    {p | p IN group_carrier G /\ group_pow G p n = SOME(u,v1)}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(!z:A#A. SOME z IN IMAGE SOME Z <=> z IN Z) /\
      ~((NONE:(A#A)option) IN IMAGE SOME Z)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_IMAGE; option_INJ; option_DISTINCT; UNWIND_THM1];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `group_pow G (NONE:(A#A)option) n = NONE` SUBST1_TAC THENL
       [UNDISCH_TAC `group_id(G:((A#A)option)group) = NONE` THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th; GROUP_POW_ID]);
        REWRITE_TAC[option_DISTINCT]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x':A`; `y':A`] THEN
    ASM_CASES_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x',y'))` THENL
     [ALL_TAC;
      EXPAND_TAC "Z" THEN REWRITE_TAC[IN_ELIM_PAIR_THM; IN] THEN
      ASM_REWRITE_TAC[]] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP
      (ASSUME `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x',y'))`) o
      SPECL [`x':A`; `y':A`] o check (is_forall o concl)) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[IN] THEN
    MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x':A,y':A)`; `n:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[IN] THEN
    SPEC_TAC(`group_pow G (SOME(x':A,y':A)) n`,`q:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`s:A`; `t:A`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `s:A = u` THEN ASM_REWRITE_TAC[UNWIND_THM1] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[MESON[] `?v:A. t = v`] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `v0:A`; `t:A`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `v1:A`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve] o
      check (fun th ->
        concl th = `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(u,t))`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve] o
      check (fun th ->
        concl th = `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(u,v0))`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_0(f:A ring)` &&
      can (find_term ((=) `t:A`)) (concl th))) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (group_inv G (SOME(x0:A,y0:A))) n = SOME(u,v1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_INV_POW] THEN
    ASM_REWRITE_TAC[ec_neg];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v0:A = v1)` ASSUME_TAC THENL
   [EXPAND_TAC "v1" THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `v1:A`)) THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_add f (ring_mul f (ring_of_num f 2) v0)
                   (ring_add f (ring_mul f a1 u) a3) = ring_0 (f:A ring))` THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve] o
      check (fun th ->
        concl th = `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(u,v0))`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `v0:A`)) THEN
    RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x0:A,y0:A)`; `n:num`]
    GROUP_POW_FIBRE_CARD) THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`;
                 `group_inv G (SOME(x0:A,y0:A))`; `n:num`]
    GROUP_POW_FIBRE_CARD) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  SUBGOAL_THEN `FINITE(IMAGE SOME (Z:A#A->bool))` MP_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN STRIP_ASSUME_TAC]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN]) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`SOME:A#A->(A#A)option`; `Z:A#A->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[option_INJ] THEN
  ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  REWRITE_TAC[IN] THEN
  MP_TAC(ISPECL
   [`{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
          group_pow G p n = SOME(u:A,v0:A)}`;
    `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
          group_pow G p n = SOME(u:A,v1:A)}`]
   CARD_UNION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN (MP_TAC o CONJUNCT2)) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let INFINITE_AVOID_FINITE = prove
 (`!s t:A->bool. INFINITE s /\ FINITE t ==> ?x. x IN s /\ ~(x IN t)`,
  REWRITE_TAC[INFINITE] THEN MESON_TAC[FINITE_SUBSET; SUBSET]);;

let EC_TORSION_CARD_LE_ALGCLOSED = prove
 (`!f a1 a2 a3 a4 a6:A n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0)
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE} /\
            CARD {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                      group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}
            <= n EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_GENERIC_POW_X) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:ecL`; `y:ecL`; `a:(1->num)->A`; `b:(1->num)->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `x:ecL`; `y:ecL`; `a:(1->num)->A`; `b:(1->num)->A`]
    EC_TORSION_ROOTS) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_carrier f:A->bool`; `s:A->bool`]
    INFINITE_AVOID_FINITE) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:(1->num)->A`; `b:(1->num)->A`; `u:A`]
    POLY_ROOTS_LE) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN SIMP_TAC[]);;

let EC_TORSION_CARD = prove
 (`!f a1 a2 a3 a4 a6:A n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n)
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE} /\
            CARD {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                      group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE} =
            n EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_GENERIC_POW_X) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:ecL`; `y:ecL`; `a:(1->num)->A`; `b:(1->num)->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_FSEP_GENERIC_POW) THEN
  ASM_REWRITE_TAC[ec_fsep] THEN
  DISCH_THEN(MP_TAC o
    SPECL [`x:ecL`; `y:ecL`; `a:(1->num)->A`; `b:(1->num)->A`] o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:(1->num)->A`; `b:(1->num)->A`]
    POLY_ROOTS_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `x:ecL`; `y:ecL`; `a:(1->num)->A`; `b:(1->num)->A`]
    EC_TORSION_ROOTS) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_carrier f:A->bool`;
                 `s UNION
                  {u | u IN ring_carrier f /\
                       ~(CARD {x | x IN ring_carrier f /\
                                   poly_eval f (a:(1->num)->A) x =
                                   ring_mul f u (poly_eval f b x)} =
                         MAX (poly_deg f a) (poly_deg f b))}`]
    INFINITE_AVOID_FINITE) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE; FINITE_UNION] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let EC_TORSION_MAP = prove
 (`!k l (h:A->B) a1 a2 a3 a4 a6 n.
        field k /\ field l /\ ring_monomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> IMAGE (ec_map h)
                  {p | ec_curve(k,a1,a2,a3,a4,a6) p /\
                       group_pow (ec_group(k,a1,a2,a3,a4,a6)) p n = NONE}
            SUBSET
            {p | ec_curve(l,h a1,h a2,h a3,h a4,h a6) p /\
                 group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) p n =
                 NONE} /\
            (!p q. ec_curve(k,a1,a2,a3,a4,a6) p /\
                   ec_curve(k,a1,a2,a3,a4,a6) q /\ ec_map h p = ec_map h q
                   ==> p = q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_DISTINCT;
                option_INJ; PAIR_EQ; ec_curve] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    MESON_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_NONSINGULAR) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_MAP THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_monomorphism]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:(A#A)option`; `n:num`]) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ec_map]]);;

let EC_TORSION_CARD_LE = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0)
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE} /\
            CARD {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                      group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}
            <= n EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring`
   (INST_TYPE [`:A#num`,`:B`] ALGEBRAIC_CLOSURE_EXISTS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INFINITE_CROSS_UNIV; num_INFINITE] THEN
    REWRITE_TAC[le_c; IN_UNIV] THEN EXISTS_TAC `\x:A. (x,0)` THEN
    SIMP_TAC[PAIR_EQ];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`l:(A#num)ring`; `h:A->A#num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                 `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`;
                 `n:num`] EC_TORSION_CARD_LE_ALGCLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    STRIP_TAC] THEN
  ABBREV_TAC
   `t = {p | ec_curve(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) p /\
             group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) p n = NONE}` THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (ec_map(h:A->A#num))
       {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}) /\
    CARD(IMAGE (ec_map(h:A->A#num))
       {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}) <= n EXP 2`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `t:((A#num)#(A#num))option->bool`;
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `CARD(t:((A#num)#(A#num))option->bool)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(p <=> p') /\ (p' ==> (q <=> q')) ==> p /\ q ==> p' /\ q'`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE_INJ_EQ;
    DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The structure of E[n] and of finite subgroups of E(F): products of two    *)
(* cyclic groups.                                                            *)
(* ------------------------------------------------------------------------- *)

let EC_SUBGROUP_TWO_CYCLIC = prove
 (`!f a1 a2 a3 a4 a6:A s.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        s subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE s
        ==> ?m n. m divides n /\
                  subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) s
                  isomorphic_group
                  prod_group (integer_mod_group m) (integer_mod_group n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_ABELIAN_GROUP_TWO_CYCLIC THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
               ABELIAN_EC_GROUP; GROUP_POW_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `l:num`]
    EC_TORSION_CARD_LE) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `CARD {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
              group_pow (ec_group(f,a1,a2,a3,a4,a6)) p l = NONE}` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
  REWRITE_TAC[SUBSET; IN] THEN MESON_TAC[]);;

let EC_TORSION_STRUCTURE = prove
 (`!f a1 a2 a3 a4 a6:A n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n)
        ==> subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
              {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                   group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}
            isomorphic_group
            prod_group (integer_mod_group n) (integer_mod_group n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
         group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}
    subgroup_of ec_group(f,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
           group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE} =
      group_kernel (ec_group(f,a1,a2,a3,a4,a6),ec_group(f,a1,a2,a3,a4,a6))
                   (\x. group_pow (ec_group(f,a1,a2,a3,a4,a6)) x n)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_kernel; EC_GROUP; EC_GROUP_NONSINGULAR;
                   ec_nonsingular] THEN
      REWRITE_TAC[IN];
      MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_EC_GROUP]];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_ABELIAN_GROUP_TWO_CYCLIC_EQ THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
               ABELIAN_EC_GROUP; GROUP_POW_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `l:num`]
    EC_TORSION_CARD_LE) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `CARD {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
              group_pow (ec_group(f,a1,a2,a3,a4,a6)) p l = NONE}` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[EC_GROUP] THEN MESON_TAC[]);;

let EC_FINITE_FIELD_GROUP_STRUCTURE = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ?m n. m divides n /\
                  ec_group(f,a1,a2,a3,a4,a6) isomorphic_group
                  prod_group (integer_mod_group m) (integer_mod_group n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6))`]
    EC_SUBGROUP_TWO_CYCLIC) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; EC_CARD_FIBRES]);;

(* ------------------------------------------------------------------------- *)
(* The torsion subgroup of E(Q), which is finite by the canonical height.    *)
(* ------------------------------------------------------------------------- *)

let EC_RATIONAL_TORSION_STRUCTURE = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?m n. m divides n /\
                  subgroup_generated (ec_group(rational_field,a1,a2,a3,a4,a6))
                    {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                         ?k. ~(k = 0) /\
                             group_pow
                               (ec_group(rational_field,a1,a2,a3,a4,a6))
                               P k = NONE}
                  isomorphic_group
                  prod_group (integer_mod_group m) (integer_mod_group n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_SUBGROUP_TWO_CYCLIC THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES_ALT] THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_GROUP_NONSINGULAR) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_GROUP) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES_ALT; ec_nonsingular] THEN
  ABBREV_TAC `G = ec_group(rational_field,a1,a2,a3,a4,a6)` THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPEC `G:((real#real)option)group` SUBGROUP_OF_TORSION) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `P:(real#real)option` THEN
    ASM_CASES_TAC `P IN group_carrier(G:((real#real)option)group)` THEN
    ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0] THENL
     [ASM_SMT_TAC[IN]; ASM_SMT_TAC[IN]];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                     ec_canheight(rational_field,a1,a2,a3,a4,a6) P <= &0}` THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_CANHEIGHT_FINITE) THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_CANHEIGHT_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[REAL_LE_REFL]]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectors_iface;;
type_invention_error := ellport_ectors_tie;;
