(* ========================================================================= *)
(* Frobenius density without hypotheses, and the mod-3 image bound:          *)
(* FLT/galrepfrob.ml proves Frobenius density, and                           *)
(* FLT/discriminant_bound.ml bounds tame number fields.                      *)
(*                                                                           *)
(*   earlier theorems restated without the frobenius_density hypothesis      *)
(*   (suffix _UNCOND)                                                        *)
(*   if rho_{E,p} is irreducible, some good prime l not dividing M has       *)
(*   a_l <> l + 1 mod p (EC_EXISTS_PRIME_TRACE_NOT_CONG_ADD_ONE)             *)
(*   a Galois number field of degree dividing 48, tame over 3 and            *)
(*   unramified elsewhere, has degree <= 2                                   *)
(*   (NUMBER_FIELD_GALOIS_TAME_THREE_DEGREE)                                 *)
(*   if Gal(Qbar/Q) acts on E[3] unramified outside 3 with inertia images    *)
(*   of at most 2 elements over 3, its image has at most 2 elements          *)
(*   (EC_GALOIS_THREE_IMAGE_CARD_LE_TWO)                                     *)
(*                                                                           *)
(* These files are loaded with type_invention_error off.                     *)
(* FLT/dedekind_zeta.ml uses Z as a variable, so the constant Z is hidden    *)
(* while they load, if it exists; discriminant_bound.ml needs                *)
(* Library/agm.ml, which is loaded first under num priority.                 *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecoddtame.ml";;
needs "Elliptic/ecformalw.ml";;
let ecdensity_iface = !the_interface;;
let ecdensity_tie = !type_invention_error;;
let ecdensity_zhide = not(is_hidden "Z");;
type_invention_error := false;;
prioritize_num();;
(* Upstream: loadt "Library/agm.ml", with the caller's AGM and AGM_2 saved   *)
(* before and rebound after, and agm.ml then removed from loaded_files.      *)
needs "Library/agm.ml";;
the_interface := ecdensity_iface;;
if ecdensity_zhide then hide_constant "Z";;
needs "FLT/galrepfrob.ml";;
needs "FLT/discriminant_bound.ml";;
if ecdensity_zhide then unhide_constant "Z";;
type_invention_error := ecdensity_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecdensity_iface = !the_interface;;
let ellport_ecdensity_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Earlier theorems without the density hypothesis.                          *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_CHARPOLY_EQ_OF_FROBENIUS_TRACE_UNCOND = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n P Q (rho:(A->A)->int^2^2).
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime n /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) n (P,Q) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group (integer_mod_ring n)) rho /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group (integer_mod_ring n)) rho /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring n) (rho g) =
                 cyclotomic_character k n g) /\
        (!l v m f.
            prime l /\ ~(l = n) /\
            ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l f
            ==> ring_matrix_trace (integer_mod_ring n) (rho f) =
                ring_of_int (integer_mod_ring n)
                 (ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,A3 rem &l,
                           A4 rem &l,A6 rem &l)))
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_charpoly (integer_mod_ring n) (rho g) =
                    ring_matrix_charpoly (integer_mod_ring n)
                     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6) n (P,Q) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `n:num`;
    `P:(A#A)option`; `Q:(A#A)option`; `rho:(A->A)->int^2^2`]
   EC_GALOIS_CHARPOLY_EQ_OF_FROBENIUS_TRACE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS THEN
  ASM_REWRITE_TAC[]);;

let EC_INERTIA_IMAGE_COPRIME_MOD3_UNCOND = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 (rho:(A->A)->int^2^2).
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group (integer_mod_ring 3)) rho /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group (integer_mod_ring 3)) rho /\
        IMAGE rho (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group (integer_mod_ring 3)) /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                 cyclotomic_character k 3 g) /\
        (!l v m f.
            prime l /\ ~(l = 3) /\
            ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l f
            ==> ring_matrix_trace (integer_mod_ring 3) (rho f) =
                ring_of_int (integer_mod_ring 3)
                 (ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,A3 rem &l,
                           A4 rem &l,A6 rem &l)))
        ==> !q v m.
              prime q /\ ~(q = 3) /\ valuation_lies_over k (v,m) q
              ==> coprime(CARD(IMAGE rho
                                (group_carrier
                                  (inertia_group(subfield_generated k {},k) I
                                    (subring_generated k v) m))),q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `rho:(A->A)->int^2^2`]
   EC_INERTIA_IMAGE_COPRIME_MOD3) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS THEN
  ASM_REWRITE_TAC[]);;

let EC_INERTIA_IMAGE_THREE_CARD_TWO_UNCOND = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 (rho:(A->A)->int^2^2) v m x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ec_galois_irreducible (subfield_generated k {},k) I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6) 3 /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group (integer_mod_ring 3)) rho /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group (integer_mod_ring 3)) rho /\
        IMAGE rho (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group (integer_mod_ring 3)) /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                 cyclotomic_character k 3 g) /\
        (!l v m f.
            prime l /\ ~(l = 3) /\
            ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l f
            ==> ring_matrix_trace (integer_mod_ring 3) (rho f) =
                ring_of_int (integer_mod_ring 3)
                 (ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,A3 rem &l,
                           A4 rem &l,A6 rem &l))) /\
        valuation_lies_over k (v,m) 3 /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 3 /\
        (!g. g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)
             ==> ec_map g (SOME(x,y)) = SOME(x,y))
        ==> CARD(IMAGE rho
                  (group_carrier
                    (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m))) = 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `rho:(A->A)->int^2^2`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
   EC_INERTIA_IMAGE_THREE_CARD_TWO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS THEN
  ASM_REWRITE_TAC[]);;

let EC_EXISTS_PRIME_TRACE_DVD_ADD_ONE_UNCOND = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\ FINITE S
        ==> ?q. prime q /\ ~(q IN S) /\
                ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
                (&p:int) divides
                  ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                           A4 rem &q,A6 rem &q) /\
                (&p:int) divides &q + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `S:num->bool`]
   EC_EXISTS_PRIME_TRACE_DVD_ADD_ONE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS THEN
  ASM_REWRITE_TAC[]);;

let EC_NOT_FORALL_TRACE_TWO_UNCOND = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p N S0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_galois_irreducible (subfield_generated k {},k) I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = 0) /\ FINITE S0
        ==> ~(!l. prime l /\ ~(l IN S0) /\ (l == 1) (mod (p * N)) /\
                  ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
                  ==> (ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,
                                A3 rem &l,A4 rem &l,A6 rem &l) == &2)
                      (mod &p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `N:num`; `S0:num->bool`]
   EC_NOT_FORALL_TRACE_TWO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A good prime with a_l <> l + 1 mod p.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The diagonal representation diag(1,chi) of a character, and a common      *)
(* fixed nonzero vector makes a rank-2 representation over a field           *)
(* reducible.                                                                *)
(* ------------------------------------------------------------------------- *)

let GPT_DIAG_HOMOMORPHISM = prove
 (`!(G:K group) (a:R ring) (chi:K->R).
        group_homomorphism(G,unit_group a) chi
        ==> group_homomorphism(G,general_linear_group a)
              (\g. ring_mat2 (ring_1 a) (ring_0 a) (ring_0 a) (chi g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM; IN_GENERAL_LINEAR_GROUP_MAT2;
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> (chi:K->R) x IN ring_carrier a`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_LZERO;
                 RING_SUB_RZERO];
    MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_0;
                 RING_1; RING_MUL]]);;

let GPT_FIXED_VECTOR_NOT_IRREDUCIBLE = prove
 (`!(a:R ring) (G:K group) (r:K->R^2^2) u.
        field a /\
        group_homomorphism (G,general_linear_group a) r /\
        u IN group_carrier(FST(free_module a {i | i < 2})) /\
        ~(u = group_id(FST(free_module a {i | i < 2}))) /\
        (!g. g IN group_carrier G ==> matrix_action a r g u = u)
        ==> ~irreducible_group_module a G
              (free_module a {i | i < dimindex(:2)}) (matrix_action a r)`,
  REWRITE_TAC[DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `FST(free_module (a:R ring) {i:num | i < 2})`;
                 `SND(free_module (a:R ring) {i:num | i < 2})`; `u:num->R`]
    MODULE_SPAN_SING) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "span") THEN
  MP_TAC(ISPECL [`a:R ring`; `G:K group`;
                 `free_module (a:R ring) {i:num | i < 2}`;
                 `matrix_action (a:R ring) (r:K->R^2^2)`; `{u:num->R}`]
    GROUP_SUBMODULE_MODULE_SPAN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `G:K group`; `r:K->R^2^2`]
        GROUP_MODULE_MATRIX_ACTION) THEN
      ASM_REWRITE_TAC[DIMINDEX_2];
      REWRITE_TAC[IN_SING] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`a:R ring`;
                     `FST(free_module (a:R ring) {i:num | i < 2})`;
                     `SND(free_module (a:R ring) {i:num | i < 2})`;
                     `{u:num->R}`; `u:num->R`] IN_MODULE_SPAN_SUPERSET) THEN
      ASM_REWRITE_TAC[PAIR; IN_SING; SING_SUBSET]];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `module_span (a:R ring) (free_module a {i:num | i < 2}) {u:num->R}` o
    CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [irreducible_group_module] o
    check (is_comb o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [UNDISCH_TAC
     `~(u = group_id (FST (free_module (a:R ring) {i:num | i < 2})))` THEN
    POP_ASSUM(MP_TAC o SPEC `u:num->R` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q) ==> q`) THEN
    EXISTS_TAC `ring_1 a:R` THEN REWRITE_TAC[RING_1] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`a:R ring`; `FST(free_module (a:R ring) {i:num | i < 2})`;
                   `SND(free_module (a:R ring) {i:num | i < 2})`]
      MODULE_1_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module (a:R ring) {i:num | i < 2}))
        ==> ?c. c IN ring_carrier a /\
                v 0 = ring_mul a c ((u:num->R) 0) /\
                v 1 = ring_mul a c (u 1)`
  MP_TAC THENL
   [X_GEN_TAC `v:num->R` THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [GSYM th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:R` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:R` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R`; `u:num->R`] FRD_FREE2_OPS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `u:num->R`] FRD_FREE2_COMPONENTS) THEN
  MP_TAC(ISPECL [`a:R ring`; `ring_1 a:R`; `ring_0 a:R`]
    FRD_FREE2_VECTOR) THEN
  MP_TAC(ISPECL [`a:R ring`; `ring_0 a:R`; `ring_1 a:R`]
    FRD_FREE2_VECTOR) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  SPEC_TAC(`RESTRICTION {i | i < 2}
             (\i. if i = 0 then ring_0 a else ring_1 (a:R ring))`,
           `e1:num->R`) THEN
  SPEC_TAC(`RESTRICTION {i | i < 2}
             (\i. if i = 0 then ring_1 a else ring_0 (a:R ring))`,
           `e0:num->R`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `e0:num->R` th) THEN
                          MP_TAC(SPEC `e1:num->R` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:R` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:R` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_1 a:R = ring_0 a` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_0 a:R = ring_mul a d ((u:num->R) 0)`;
      `ring_1 a:R = ring_mul a d ((u:num->R) 1)`;
      `ring_1 a:R = ring_mul a c ((u:num->R) 0)`;
      `ring_0 a:R = ring_mul a c ((u:num->R) 1)`;
      `(u:num->R) 0 IN ring_carrier a`; `(u:num->R) 1 IN ring_carrier a`;
      `(c:R) IN ring_carrier a`; `(d:R) IN ring_carrier a`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
    ASM_SMT_TAC[FIELD_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* GL_2(F_2): the elements of trace 0 are 1 and the three transvections,     *)
(* two different transvections have a product of trace 1, so a group of      *)
(* trace-0 matrices fixes a nonzero vector.                                  *)
(* ------------------------------------------------------------------------- *)

let GPT_F2_UNIT = prove
 (`!x. ring_unit (integer_mod_ring 2) x <=> x = &1`,
  GEN_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING_UNIT; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[INT_ARITH `&0 <= x /\ x < &2 <=> x = &0 \/ x = &1:int`] THEN
  ASM_CASES_TAC `x:int = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x:int = &1` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_COPRIME_0; INT_COPRIME_1] THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

let GPT_F2_CASES = prove
 (`!m:int^2^2.
        m IN group_carrier(general_linear_group(integer_mod_ring 2)) /\
        ring_matrix_trace (integer_mod_ring 2) m = ring_0(integer_mod_ring 2)
        ==> m = ring_mat2 (&1) (&0) (&0) (&1) \/
            m = ring_mat2 (&1) (&1) (&0) (&1) \/
            m = ring_mat2 (&1) (&0) (&1) (&1) \/
            m = ring_mat2 (&0) (&1) (&1) (&0)`,
  GEN_TAC THEN SUBST1_TAC(ISPEC `m:int^2^2` RING_MAT2_EXPAND) THEN
  SPEC_TAC(`(m:int^2^2)$2$2`,`d:int`) THEN
  SPEC_TAC(`(m:int^2^2)$2$1`,`c:int`) THEN
  SPEC_TAC(`(m:int^2^2)$1$2`,`b:int`) THEN
  SPEC_TAC(`(m:int^2^2)$1$1`,`a:int`) THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[INT_ARITH `&0 <= x /\ x < &2 <=> x = &0 \/ x = &1:int`] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
  SIMP_TAC[RING_MATRIX_TRACE_MAT2; IN_INTEGER_MOD_RING_CARRIER;
           INT_POS; INT_OF_NUM_LT; ARITH] THEN
  REWRITE_TAC[GPT_F2_UNIT; INTEGER_MOD_RING_CLAUSES; RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV);;

let GPT_F2_PAIR = prove
 (`!m n:int^2^2.
        m IN group_carrier(general_linear_group(integer_mod_ring 2)) /\
        n IN group_carrier(general_linear_group(integer_mod_ring 2)) /\
        ring_matrix_trace (integer_mod_ring 2) m =
        ring_0(integer_mod_ring 2) /\
        ring_matrix_trace (integer_mod_ring 2) n =
        ring_0(integer_mod_ring 2) /\
        ring_matrix_trace (integer_mod_ring 2)
         (ring_matrix_mul (integer_mod_ring 2) m n) =
        ring_0(integer_mod_ring 2)
        ==> m = ring_matrix_1 (integer_mod_ring 2) \/
            n = ring_matrix_1 (integer_mod_ring 2) \/ m = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:int^2^2` GPT_F2_CASES) THEN
  MP_TAC(SPEC `m:int^2^2` GPT_F2_CASES) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_matrix_trace (integer_mod_ring 2)
     (ring_matrix_mul (integer_mod_ring 2) (m:int^2^2) n) =
    ring_0(integer_mod_ring 2)` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GRC_MAT2_MUL_MOD; ARITH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[RING_MATRIX_TRACE_MAT2; IN_INTEGER_MOD_RING_CARRIER; INT_POS;
           INT_OF_NUM_LT; ARITH] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV);;

let GPT_F2_FIXED_VECTOR = prove
 (`!(G:K group) (r:K->int^2^2).
        group_homomorphism(G,general_linear_group(integer_mod_ring 2)) r /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace (integer_mod_ring 2) (r g) =
                 ring_0(integer_mod_ring 2))
        ==> ?u. u IN group_carrier
                      (FST(free_module (integer_mod_ring 2) {i | i < 2})) /\
                ~(u = group_id
                       (FST(free_module (integer_mod_ring 2) {i | i < 2}))) /\
                !g. g IN group_carrier G
                    ==> matrix_action (integer_mod_ring 2) r g u = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (r:K->int^2^2) g IN
            group_carrier(general_linear_group(integer_mod_ring 2))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(G,general_linear_group(integer_mod_ring 2))
                        (r:K->int^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x y. g IN group_carrier G /\ x < 2 /\ y < 2 /\
            (r:K->int^2^2) g = ring_matrix_1 (integer_mod_ring 2)
            ==> matrix_action (integer_mod_ring 2) r g
                 (RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y)) =
                RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`2`; `r:K->int^2^2`; `g:K`; `1`; `0`; `0`; `1`;
                   `x:num`; `y:num`] QGD_FREE2_ACTION) THEN
    ASM_REWRITE_TAC[RING_MATRIX_1_MAT2; INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; MOD_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x y. x < 2 /\ y < 2 /\ ~(x = 0 /\ y = 0) /\
          !g. g IN group_carrier G
              ==> matrix_action (integer_mod_ring 2) (r:K->int^2^2) g
                   (RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y)) =
                  RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y)`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    EXISTS_TAC
     `RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y):num->int` THEN
    ASM_SIMP_TAC[QGD_FREE2_CARRIER; ARITH_EQ] THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:num`; `y:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN
    DISCH_THEN(fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)) THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH; INTEGER_MOD_RING_CLAUSES;
                INT_OF_NUM_EQ] THEN
    ASM_SMT_TAC[]] THEN
  ASM_CASES_TAC
   `!g. g IN group_carrier G
        ==> (r:K->int^2^2) g = ring_matrix_1 (integer_mod_ring 2)` THENL
   [MAP_EVERY EXISTS_TAC [`1`; `0`] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ARITH];
    FIRST_X_ASSUM(X_CHOOSE_THEN `g0:K` STRIP_ASSUME_TAC o
      REWRITE_RULE[NOT_FORALL_THM; NOT_IMP])] THEN
  SUBGOAL_THEN
   `?x y. x < 2 /\ y < 2 /\ ~(x = 0 /\ y = 0) /\
          matrix_action (integer_mod_ring 2) (r:K->int^2^2) g0
           (RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y)) =
          RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y)`
  MP_TAC THENL
   [MP_TAC(SPEC `(r:K->int^2^2) g0` GPT_F2_CASES) THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `~((r:K->int^2^2) g0 = ring_matrix_1 (integer_mod_ring 2))` THEN
    REWRITE_TAC[RING_MATRIX_1_MAT2; INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`1`; `0`];
      MAP_EVERY EXISTS_TAC [`0`; `1`];
      MAP_EVERY EXISTS_TAC [`1`; `1`]] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP QGD_FREE2_ACTION
      (CONJ (ARITH_RULE `~(2 = 0)`) th)]) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `y:num`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`x:num`; `y:num`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`(r:K->int^2^2) g`; `(r:K->int^2^2) g0`] GPT_F2_PAIR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (integer_mod_ring 2) ((r:K->int^2^2) g) (r g0) =
      r(group_mul G g g0)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    SUBGOAL_THEN
     `matrix_action (integer_mod_ring 2) (r:K->int^2^2) g =
      matrix_action (integer_mod_ring 2) r g0`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let EC_EXISTS_PRIME_TRACE_NOT_CONG_ADD_ONE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p M.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ec_galois_irreducible (subfield_generated k {},k) I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6) p /\
        ~(M = 0)
        ==> ?l. prime l /\
                ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
                ~(l divides M) /\
                ~((&p:int) divides
                  ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,A3 rem &l,
                           A4 rem &l,A6 rem &l) - (&l + &1))`,
  REPEAT GEN_TAC THEN INTRO_TAC "kc kz gal disc pp irr nz" THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "tr" o REWRITE_RULE[NOT_EXISTS_THM;
    TAUT `~(a /\ b /\ c /\ ~d) <=> a /\ b /\ c ==> d`]) THEN
  (* The curve, a basis (P,Q) of E[p] and rho = rho_{E,p} *)
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  ABBREV_TAC
   `rho = ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                        p (P,Q)` THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_FINITE_LEVEL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_IRREDUCIBLE_REP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* chi_p and the diagonal representation r2 = diag(1,chi_p) *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `p:num`; `z:A`] CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GPT_DIAG_HOMOMORPHISM) THEN
  ABBREV_TAC
   `r2 = \g. ring_mat2 (ring_1(integer_mod_ring p))
                       (ring_0(integer_mod_ring p))
                       (ring_0(integer_mod_ring p))
                       (cyclotomic_character (k:A ring) p g)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. (r2:(A->A)->int^2^2) g =
        ring_mat2 (ring_1(integer_mod_ring p))
                  (ring_0(integer_mod_ring p))
                  (ring_0(integer_mod_ring p))
                  (cyclotomic_character (k:A ring) p g)`
  (LABEL_TAC "r2") THENL
   [EXPAND_TAC "r2" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `r2:(A->A)->int^2^2`)) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I) /\
        g z = z
        ==> cyclotomic_character (k:A ring) p g =
            ring_1(integer_mod_ring p)`
  (LABEL_TAC "chi1") THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `z:A`]
      CYCLOTOMIC_CHARACTER_KERNEL_Q) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; group_kernel; IN_ELIM_THM; UNIT_GROUP] THEN
    DISCH_TAC THEN X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `(g:A->A) IN group_carrier
              (galois_group(subfield_generated (k:A ring) {},k) I)` THEN
    ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED; IN_SING; NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_finite_level (subfield_generated k {},k) (I:A->A)
     (general_linear_group(integer_mod_ring p)) (r2:(A->A)->int^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[galois_rep_finite_level] THEN EXISTS_TAC `{z:A}` THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; EMPTY_SUBSET; IN_SING;
                    NOT_IN_EMPTY;
                    FORALL_UNWIND_THM2] THEN
    X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
    USE_THEN "r2" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "chi1" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2];
    ALL_TAC] THEN
  (* Equal traces and determinants at Frobenius elements, so everywhere *)
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring p`; `rho:(A->A)->int^2^2`;
    `r2:(A->A)->int^2^2`;
    `{q | q = p \/ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)}
     UNION {q | q divides M}`]
   GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS_UNCOND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CPF_FINITE_BAD THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_DIVISORS THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated k {},k) I (v,m) q
                        (f:A->A)` THEN
      REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(q divides p)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
      VALUATION_LIES_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "frob")) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`;
                   `p:num`; `z:A`; `f:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REMOVE_THEN "frob" MATCH_MP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_SUBRING_RING_OF_INTEGERS) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`; `v:A->bool`; `m:A->bool`; `f:A->A`]
      EC_GALOIS_REP_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REMOVE_THEN "tr" (MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ec_trace; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ] THEN
    DISCH_TAC THEN
    SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_0; RING_1;
             INTEGER_MOD_RING_CARRIER_REM] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REM_DOWN_CONV) THEN
    REWRITE_TAC[INT_MUL_LID; INT_MUL_LZERO; INT_SUB_RZERO; INT_REM_EQ] THEN
    REWRITE_TAC[INT_CONG_REFL] THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`&(CARD(ec_curve(integer_mod_ring q,A1 rem &q,A2 rem &q,
                              A3 rem &q,A4 rem &q,A6 rem &q))):int`,
             `c:int`) THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(LABEL_TAC "eq")] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_CASES_TAC `p = 2` THENL
   [(* p = 2: chi_2 = 1, so all traces are 0 and the image fixes a line *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:A ring) {},k) I`;
      `rho:(A->A)->int^2^2`] GPT_F2_FIXED_VECTOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      REMOVE_THEN "eq" (MP_TAC o SPEC `g:A->A`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      SUBGOAL_THEN `cyclotomic_character (k:A ring) 2 g = &1`
      SUBST1_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [group_homomorphism] o
          check (fun th ->
            rand(concl th) = `cyclotomic_character (k:A ring) 2`)) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM;
                    GPT_F2_UNIT] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_1; IN_INTEGER_MOD_RING_CARRIER;
               INT_POS; INT_OF_NUM_LT; ARITH] THEN
      REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV;
      DISCH_THEN(X_CHOOSE_THEN `u:num->int` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL
     [`integer_mod_ring 2`;
      `galois_group(subfield_generated (k:A ring) {},k) I`;
      `rho:(A->A)->int^2^2`; `u:num->int`]
     GPT_FIXED_VECTOR_NOT_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_2] THEN
    UNDISCH_TAC
     `galois_rep_irreducible (subfield_generated k {},k) (I:A->A)
        (integer_mod_ring 2) (rho:(A->A)->int^2^2)` THEN
    REWRITE_TAC[galois_rep_irreducible] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* p odd: rho is absolutely irreducible (complex conjugation), so r2 is *)
  SUBGOAL_THEN
   `algebraic_extension(subfield_generated k {},k) (I:A->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_IMP_ALGEBRAIC_EXTENSION THEN
    MATCH_MP_TAC GALOIS_IMP_NORMAL_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` QBAR_COMPLEX_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A`
    (X_CHOOSE_THEN `ce:A->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`; `c:A->A`]
   EC_GALOIS_REP_INVOLUTION_TRACE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `rho:(A->A)->int^2^2`; `c:A->A`]
   FRD_GALOIS_REP_ABSOLUTELY_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `rho:(A->A)->int^2^2`; `r2:(A->A)->int^2^2`]
   GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_TRACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    REMOVE_THEN "eq" (MP_TAC o SPEC `g:A->A`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `r2:(A->A)->int^2^2`]
   GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; galois_rep_irreducible] THEN
  (* but r2 is diagonal: (1,0) spans a stable line *)
  MATCH_MP_TAC GPT_FIXED_VECTOR_NOT_IRREDUCIBLE THEN
  EXISTS_TAC
   `RESTRICTION {i | i < 2} (\i. if i = 0 then &1 else &0):num->int` THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
  ASM_SIMP_TAC[QGD_FREE2_CARRIER] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`1`; `0`] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN
    DISCH_THEN(MP_TAC o C AP_THM `0`) THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH; INTEGER_MOD_RING_CLAUSES;
                INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?w. w < p /\ cyclotomic_character (k:A ring) p g = &w`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th ->
        rand(concl th) = `cyclotomic_character (k:A ring) p`)) THEN
    ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `g:A->A`) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `r2:(A->A)->int^2^2`; `g:A->A`; `1`; `0`; `0`;
                 `w:num`; `1`; `0`] QGD_FREE2_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MAT2_EQ; INTEGER_MOD_RING_CLAUSES; INT_OF_NUM_REM;
                    INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `2 <= p ==> 1 < p /\ 0 < p`]);;

(* ------------------------------------------------------------------------- *)
(* Galois number fields tame over 3 and unramified elsewhere.                *)
(* ------------------------------------------------------------------------- *)

let DSB_DIVIDES_48 = prove
 (`!n:num. n divides 48 /\ ~(n <= 16) ==> 3 divides n /\ n <= 48`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n <= 48` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `~(n <= 16)` THEN UNDISCH_TAC `n divides 48` THEN
  MP_TAC(ARITH_RULE `n <= 48 ==> n < 49`) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let DSB_RAMIFICATION_BOUND_SUBFIELD = prove
 (`!(K:A ring) (k:B ring) h.
        field K /\ number_field k /\ ring_homomorphism(K,k) h /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> ramification_index (integer_ring,ring_of_integers k)
                   (ring_of_int k) P
                 <= (if ring_of_num k 3 IN P then 2 else 1))
        ==> !p. prime_ideal (ring_of_integers K) p /\ ~(p = {ring_0 K})
                ==> ramification_index (integer_ring,ring_of_integers K)
                      (ring_of_int K) p
                    <= (if ring_of_num K 3 IN p then 2 else 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `p:A->bool` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `k:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`h:A->B`; `K:A ring`; `k:B ring`; `p:A->bool`;
                 `P:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `k:B ring`; `h:A->B`; `p:A->bool`;
                 `P:B->bool`] NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
  MP_TAC(ISPECL [`K:A ring`; `k:B ring`; `h:A->B`; `p:A->bool`;
                 `P:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_of_num k 3 IN (P:B->bool) <=> ring_of_num K 3 IN (p:A->bool)`
  SUBST1_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [SYM th]) o check (fun th -> is_eq(concl th) &&
                                   rand(concl th) = `p:A->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      th]);
    MATCH_MP_TAC(ARITH_RULE `x <= y ==> y <= c ==> x <= c:num`) THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x:num = 1 * x`] THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL]]);;

let NUMBER_FIELD_GALOIS_TAME_THREE_DEGREE = prove
 (`!k:A ring.
        number_field k /\
        galois_extension(subfield_generated k {},k) I /\
        extension_degree (subfield_generated k {},k) I divides 48 /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> ramification_index (integer_ring,ring_of_integers k)
                   (ring_of_int k) P
                 <= (if ring_of_num k 3 IN P then 2 else 1))
        ==> extension_degree (subfield_generated k {},k) I <= 2`,
  GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `extension_degree (subfield_generated k {},k:A ring) I <= 16`
  THENL
   [MATCH_MP_TAC NUMBER_FIELD_TAME_UNRAMIFIED_OUTSIDE_THREE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC
   `extension_degree (subfield_generated k {},k:A ring) I`
   DSB_DIVIDES_48) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated k {},k:A ring) I`
  ASSUME_TAC THENL [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated k {},k:A ring) I` THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(G:(A->A)group)) /\
    CARD(group_carrier G) =
    extension_degree (subfield_generated k {},k:A ring) I`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[CARD_GALOIS_GROUP_LE; GSYM GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->A)group`; `3`] CAUCHY_GROUP_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A->A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `H = group_carrier(subgroup_generated G {x:A->A})` THEN
  SUBGOAL_THEN `(H:(A->A)->bool) subgroup_of G /\ CARD H = 3`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      lhand(concl th) = `group_element_order G (x:A->A)`)) THEN
    MATCH_MP_TAC CARD_CYCLIC_SUBGROUP_ORDER THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FINITE_SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:(A->A)->bool`] NUMBER_FIELD_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `K = subfield_generated k (fixed_field k (H:(A->A)->bool))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `k:A ring`; `I:A->A`]
    NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `K:A ring`; `k:A ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `extension_degree (subfield_generated K {},K:A ring) I <= 2`
  MP_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_TAME_UNRAMIFIED_OUTSIDE_THREE THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `extension_degree (subfield_generated k {},k:A ring) I
        <= 48` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC(ISPECL [`K:A ring`; `k:A ring`; `I:A->A`]
        DSB_RAMIFICATION_BOUND_SUBFIELD) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]];
    UNDISCH_TAC
     `~(extension_degree (subfield_generated k {},k:A ring) I
        <= 16)` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The image of Gal(Qbar/Q) on E[3] (E7).                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* DSA part 1: the action on E[3] and restriction to the torsion field; a    *)
(* place of k above each nonzero prime of a finite Galois subfield.          *)
(* ------------------------------------------------------------------------- *)

let DSA_ACT_RES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n l g1 g2.
        (!x y. SOME(x,y) IN
               ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) n
               ==> x IN l /\ y IN l) /\
        (!g z. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               (!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) n
                    ==> ec_map g R = R) /\
               z IN l
               ==> g z = z) /\
        g1 IN group_carrier
               (galois_group(subfield_generated k {},k) I) /\
        g2 IN group_carrier
               (galois_group(subfield_generated k {},k) I)
        ==> (RESTRICTION (ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) n) (ec_map g1) =
             RESTRICTION (ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) n) (ec_map g2) <=>
             !z. z IN l ==> g1 z = g2 z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "coords")
   (CONJUNCTS_THEN2 (LABEL_TAC "fix") STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC `tt = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6) n` THEN
  SUBGOAL_THEN
   `(!f g. f IN group_carrier G /\ g IN group_carrier G
           ==> (f:A->A) o g IN group_carrier G) /\
    (!f. f IN group_carrier G ==> inverse(f:A->A) IN group_carrier G) /\
    (!f z. f IN group_carrier G ==> (f:A->A) (inverse f z) = z) /\
    (!f z. f IN group_carrier G ==> inverse (f:A->A) (f z) = z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE] THEN
    MESON_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!R:(A#A)option. ec_map (inverse g1) (ec_map (g1:A->A) R) = R`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "fix"
     (MP_TAC o SPECL [`inverse (g1:A->A) o (g2:A->A)`; `z:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
      REWRITE_TAC[SLN_EC_MAP_O] THEN
      SUBGOAL_THEN `ec_map (g2:A->A) R = ec_map g1 R` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
      REWRITE_TAC[o_THM] THEN DISCH_THEN(MP_TAC o AP_TERM `g1:A->A`) THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    USE_THEN "coords" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    ASM_SIMP_TAC[option_INJ; PAIR_EQ]]);;

let DSA_PLACE_ABOVE = prove
 (`!(k:A ring) l P.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        l IN finite_galois_subfields(subfield_generated k {},k) I /\
        prime_ideal (ring_of_integers(subfield_generated k l)) P /\
        ~(P = {ring_0 k})
        ==> ?q v m. prime q /\ valuation_lies_over k (v,m) q /\
                    ring_of_num k q IN P /\
                    m INTER
                    ring_carrier(ring_of_integers(subfield_generated k l)) =
                    P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k (l:A->bool)`; `P:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; EXISTS_UNIQUE_THM;
                  RING_OF_NUM_SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(ring_of_integers(subfield_generated k l)) subring_of
    (k:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated k
     (ring_carrier(ring_of_integers(subfield_generated k l))) =
    ring_of_integers(subfield_generated (k:A ring) l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RINGS_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_OF_INTEGERS;
                CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_carrier(ring_of_integers(subfield_generated k l)):
                  A->bool`;
                 `P:A->bool`] VALUATION_SUBRING_DOMINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN
  ASM_REWRITE_TAC[valuation_lies_over; RING_OF_INT_OF_NUM] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* DSA part 2: the images of the action and of rho_{E,n} have as many        *)
(* elements as the restrictions to the torsion field.                        *)
(* ------------------------------------------------------------------------- *)

let DSA_CARD_ACT_RES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n l s.
        (!x y. SOME(x,y) IN
               ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) n
               ==> x IN l /\ y IN l) /\
        (!g z. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               (!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) n
                    ==> ec_map g R = R) /\
               z IN l
               ==> g z = z) /\
        s SUBSET group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
        FINITE(IMAGE (\f x. if x IN l then f x else x) s)
        ==> FINITE(IMAGE (\g. RESTRICTION
                               (ec_tors(k,ring_of_int k A1,
                                  ring_of_int k A2,ring_of_int k A3,
                                  ring_of_int k A4,ring_of_int k A6) n)
                               (ec_map g)) s) /\
            CARD(IMAGE (\g. RESTRICTION
                             (ec_tors(k,ring_of_int k A1,
                                ring_of_int k A2,ring_of_int k A3,
                                ring_of_int k A4,ring_of_int k A6) n)
                             (ec_map g)) s) =
            CARD(IMAGE (\f x. if x IN l then f x else x) s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "coords")
   (CONJUNCTS_THEN2 (LABEL_TAC "fix") STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC SSH_CARD_IMAGE_EQ THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`g1:A->A`; `g2:A->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `n:num`; `l:A->bool`; `g1:A->A`; `g2:A->A`]
    DSA_ACT_RES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "coords" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "fix" ACCEPT_TAC; ASM SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]);;

let DSA_CARD_REP_RES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n P Q l s.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ~(n = 0) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) n (P,Q) /\
        (!x y. SOME(x,y) IN
               ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) n
               ==> x IN l /\ y IN l) /\
        (!g z. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               (!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) n
                    ==> ec_map g R = R) /\
               z IN l
               ==> g z = z) /\
        s SUBSET group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
        FINITE(IMAGE (\f x. if x IN l then f x else x) s)
        ==> CARD(IMAGE (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) n (P,Q)) s) =
            CARD(IMAGE (\f x. if x IN l then f x else x) s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "coords")
     (CONJUNCTS_THEN2 (LABEL_TAC "fix") STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`\(f:A->A) x. if x IN l then f x else x`;
                 `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,
                    ring_of_int (k:A ring) A6) n (P:(A#A)option,Q)`;
                 `s:(A->A)->bool`] SSH_CARD_IMAGE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`g1:A->A`; `g2:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `g1 IN group_carrier
             (galois_group(subfield_generated k {},k) (I:A->A)) /\
      g2 IN group_carrier
             (galois_group(subfield_generated k {},k) (I:A->A))`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                   `l:A->bool`; `g1:A->A`; `g2:A->A`] SSH_REP_RES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* DSA part 3: the ramification indices of the torsion field of E[3].        *)
(* ------------------------------------------------------------------------- *)

let DSA_RAM_BOUND = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 l P.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        l IN finite_galois_subfields(subfield_generated k {},k) I /\
        (!x y. SOME(x,y) IN
               ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) 3
               ==> x IN l /\ y IN l) /\
        (!g z. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               (!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) 3
                    ==> ec_map g R = R) /\
               z IN l
               ==> g z = z) /\
        (!q v m g R.
            prime q /\ ~(q = 3) /\ valuation_lies_over k (v,m) q /\
            g IN group_carrier
                  (inertia_group(subfield_generated k {},k) I
                    (subring_generated k v) m) /\
            R IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) 3
            ==> ec_map g R = R) /\
        (!v m. valuation_lies_over k (v,m) 3
               ==> CARD(IMAGE (\g. RESTRICTION
                                    (ec_tors(k,ring_of_int k A1,
                                       ring_of_int k A2,ring_of_int k A3,
                                       ring_of_int k A4,ring_of_int k A6) 3)
                                    (ec_map g))
                         (group_carrier
                           (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m))) <= 2) /\
        prime_ideal (ring_of_integers(subfield_generated k l)) P /\
        ~(P = {ring_0(subfield_generated k l)})
        ==> ramification_index
             (integer_ring,ring_of_integers(subfield_generated k l))
             (ring_of_int(subfield_generated k l)) P
            <= (if ring_of_num (subfield_generated k l) 3 IN P then 2 else 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "coords")
    (CONJUNCTS_THEN2 (LABEL_TAC "fix") (CONJUNCTS_THEN2 (LABEL_TAC "unr")
     (CONJUNCTS_THEN2 (LABEL_TAC "tame") STRIP_ASSUME_TAC))))))) THEN
  UNDISCH_TAC `~(P = {ring_0(subfield_generated k (l:A->bool))})` THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED]
  THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`; `P:A->bool`] DSA_PLACE_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `v:A->bool`
    (X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `l:A->bool`]
    SSH_INERTIA_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`; `l:A->bool`;
                 `group_carrier(inertia_group(subfield_generated k {},
                    k) (I:A->A) (subring_generated k v) m)`]
    DSA_CARD_ACT_RES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[inertia_group] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  ASM_CASES_TAC `q = 3` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tame" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD {RESTRICTION (ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int (k:A ring) A6) 3)
                      (\R:(A#A)option. R)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_SING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_SING; NOT_IN_EMPTY;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "unr" (MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`;
                                    `g:A->A`; `R:(A#A)option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    REWRITE_TAC[CARD_SING] THEN COND_CASES_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* DSA part 4: the main theorem.                                             *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_THREE_IMAGE_CARD_LE_TWO = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q v m g R.
            prime q /\ ~(q = 3) /\ valuation_lies_over k (v,m) q /\
            g IN group_carrier
                  (inertia_group(subfield_generated k {},k) I
                    (subring_generated k v) m) /\
            R IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) 3
            ==> ec_map g R = R) /\
        (!v m. valuation_lies_over k (v,m) 3
               ==> CARD(IMAGE (\g. RESTRICTION
                                    (ec_tors(k,ring_of_int k A1,
                                       ring_of_int k A2,ring_of_int k A3,
                                       ring_of_int k A4,ring_of_int k A6) 3)
                                    (ec_map g))
                         (group_carrier
                           (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m))) <= 2)
        ==> CARD(IMAGE (\g. RESTRICTION
                             (ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) 3)
                             (ec_map g))
                  (group_carrier
                    (galois_group(subfield_generated k {},k) I)))
            <= 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "unr") (LABEL_TAC "tame")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`] SSH_TORSION_FIELD) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "coords") (LABEL_TAC "fix")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(subfield_generated k {},
                                      subfield_generated k l) (I:A->A))) /\
    CARD(group_carrier(galois_group(subfield_generated k {},
                                    subfield_generated k l) (I:A->A))) =
    extension_degree(subfield_generated k {},
                     subfield_generated k l) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GSYM GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`; `l:A->bool`;
                 `group_carrier(galois_group(subfield_generated k {},
                    k) (I:A->A))`] DSA_CARD_ACT_RES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `3`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT; DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:(A#A)option` (X_CHOOSE_TAC `Q0:(A#A)option`))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `3`; `P0:(A#A)option`;
                 `Q0:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[I_THM; ARITH_EQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`; `P0:(A#A)option`; `Q0:(A#A)option`;
                 `l:A->bool`;
                 `group_carrier(galois_group(subfield_generated k {},
                    k) (I:A->A))`] DSA_CARD_REP_RES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL; ARITH_EQ]; ASM_REWRITE_TAC[]]
  THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `extension_degree(subfield_generated k {},
                     subfield_generated k l) (I:A->A) divides 48`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC HAS_SIZE_LINEAR_GROUPS_2_MOD_3 THEN
    REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC LAGRANGE_THEOREM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  MP_TAC(ISPEC `subfield_generated k (l:A->bool)`
    NUMBER_FIELD_GALOIS_TAME_THREE_DEGREE) THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC DSA_RAM_BOUND THEN
  MAP_EVERY EXISTS_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecdensity_iface;;
type_invention_error := ellport_ecdensity_tie;;
