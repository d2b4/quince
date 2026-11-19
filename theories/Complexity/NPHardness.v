(** NP is closed under polynomial-time reductions, and NP-hardness is
    carried along them. A reduction [g] from [p] to [q] turns a
    verifier for [q] into one for [p], which runs [g] on the instance of
    a pair and keeps the certificate; so the program for
    [(x, y) ↦ (g x, y)] is built first. A problem is NP-hard when every
    problem in NP reduces to it, and NP-complete when it is also in NP.

    Original, following Gäher and Kunze, "Mechanising complexity
    theory: the Cook-Levin theorem in Coq", ITP 2021, section 3, p. 6:
    Definition 6 (NP-hardness and NP-completeness) and Lemma 7.1-7.2,
    over the bit strings of [Complexity/ComplexityClasses]. The proofs
    are original.

    Contents:
    1. Running a program on a pair's first component
    2. NP closed under reductions
    3. NP-hardness

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Complexity Require Import WeakCbv WeakCbvMeasures ScottEncoding LComputable
  PolyBound ComplexityClasses.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Running a program on a pair's first component *)

(** [λu. λc. c u b], with [b] the variable [var0] of the scope [S n]. *)
Definition lam_pair_with {n : nat} : Ter (S n)
  := lam_abs (lam_abs (lam_app (lam_app (tvar var0) (tvar var1)) (tvar (inl (inl (@var0 n)) : Fin (S (S (S n))))))).

(** [λab. (λu. λc. c u b) ((λ s) a)]: given [⌜x⌝] and [⌜y⌝], run [λ s]
    on [⌜x⌝] and pair its value with [⌜y⌝]. *)
Definition lam_run_fst {n : nat} (s : Ter 1) : Ter n
  := lam_abs (lam_abs (lam_app lam_pair_with (lam_app (wk0 (lam_abs s)) (tvar var1)))).

(** The program [λz. z (λab. (λu. λc. c u b) ((λ s) a))]. *)
Definition lam_map_fst (s : Ter 1) : Ter 1 := lam_app (tvar var0) (lam_run_fst s).

Example lam_tree_map_fst_id
  : lam_tree (lam_map_fst (tvar var0))
    = lt_app (lt_var 0)
        (lt_abs (lt_abs (lt_app
           (lt_abs (lt_abs (lt_app (lt_app (lt_var 0) (lt_var 1)) (lt_var 2))))
           (lt_app (lt_abs (lt_var 0)) (lt_var 1)))))
  := idpath.

(** [g] applied to a pair's first component. *)
Definition map_fst (g : list Bool -> list Bool) (z : list Bool * list Bool)
  : list Bool * list Bool
  := (g (fst z), snd z).

Example map_fst_ex : map_fst (fun x => true :: x) (nil, [false]) = ([true], [false]) := idpath.

(** Substitution under two binders, by computation. *)
Definition subst_abs2 {m n : nat} (t : Ter (S (S m))) (σ : Fin m -> Ter n)
  : subst (lam_abs (lam_abs t)) σ = lam_abs (lam_abs (subst t (lift_sub 1 (lift_sub 1 σ))))
  := idpath.

Section MapFst.

  Lemma subst_wk0_any
      `{H : Funext} {m n : nat} (t : Ter 0) (σ : Fin m -> Ter n) : subst (wk0 t) σ = wk0 t.
  Proof.
    unfold wk0. refine (subst_rename _ _ _ @ _ @ (rename_as_subst _ _)^).
    apply subst_ext. intros [].
  Qed.

  Lemma rename_enc_list_at `{H : Funext} (x : list Bool) {m n : nat} (ρ : Fin m -> Fin n)
    : rename (enc_list_at x) ρ = enc_list_at x.
  Proof. exact (rename_as_subst _ _ @ subst_enc_list_at x _). Qed.

  Lemma subst_lam_run_fst `{H : Funext} {m n : nat} (s : Ter 1) (σ : Fin m -> Ter n)
    : subst (lam_run_fst s) σ = lam_run_fst s.
  Proof.
    unfold lam_run_fst. refine (subst_abs2 _ _ @ ap (fun u => lam_abs (lam_abs u)) _).
    refine (subst_lam_app _ _ _ @ ap011 lam_app _ (subst_lam_app _ _ _
                                                    @ ap (fun v => lam_app v _) (subst_wk0_any _ _))).
    unfold lam_pair_with.
    exact (subst_abs2 _ _ @ ap (fun u => lam_abs (lam_abs u))
                              (subst_lam_app _ _ _ @ ap (fun v => lam_app v _) (subst_lam_app _ _ _))).
  Qed.

  (** The program runs [λ s_g] on the first component in its own time
      and five steps more: into the program, into the pair, twice into
      [λab. _], and into [λu. λc. c u ⌜y⌝]. *)
  Theorem lcomputable_map_fst `{H : Funext} {g : list Bool -> list Bool} {T : nat -> nat}
    (hmono : forall n m, n <= m -> T n <= T m)
    (cg : IsLComputableIn enc_list enc_list length g T)
    : IsLComputableIn enc_pair enc_pair pair_size (map_fst g) (fun n => 5 + T n).
  Proof.
    destruct cg as [sg cg]. exists (lam_map_fst sg). intros [x y].
    destruct (cg x) as [kg [[pg _] lg]].
    (* [B] is [λc. c u ⌜y⌝], under the binder of [u]. *)
    pose (B := lam_abs (lam_app (lam_app (tvar var0) (tvar var1)) (enc_list_at y)) : Ter 1).
    exists (4 + (kg + 1)). split; [split|].
    2: exact (isabs_enc_pair _).
    2: rewrite (nat_add_comm kg 1);
       exact (nat_add_l_monotone 5 (leq_trans lg (hmono _ _ (leq_add_r _ _)))).
    refine (gpaths_of_length_concat (v := lam_app (lam_abs B) (lam_app (lam_abs sg) (enc_list x)))
              _ (gpaths_of_length_concat (lsteps_appr kg B pg) (lsteps_one _))).
    2: { refine (lstep_to (t' := enc_pair (g x, y)) (lstep_beta_abs B (isabs_enc_list (g x))) _).
         change (lam_abs (subst (lam_app (lam_app (tvar var0) (tvar var1)) (enc_list_at y))
                                (lift_sub 1 (inst_sub (enc_list (g x)))))
                 = lam_abs (lam_app (lam_app (tvar var0) (enc_list_at (g x))) (enc_list_at y))).
         refine (ap lam_abs (subst_lam_app _ _ _ @ _)).
         refine (ap011 lam_app (subst_lam_app _ _ _ @ _) (subst_enc_list_at y _)).
         exact (ap (lam_app (tvar var0)) (rename_enc_list_at (g x) (m := 0) _)). }
    pose (R := lam_run_fst (n := 0) sg).
    refine (_; (lstep_to (t' := lam_app (enc_pair (x, y)) R)
                  (lstep_beta_abs (lam_map_fst sg) (isabs_enc_pair (x, y)))
                  (subst_lam_app _ _ _ @ ap (lam_app _) (subst_lam_run_fst _ _)), _)).
    refine (_; (lstep_to (t' := lam_app (lam_app R (enc_list x)) (enc_list y))
                  (lstep_beta _ (lam_abs _)) _, _)).
    { refine (inst_app2 _ _ _ _ @ _).
      exact (ap011 (fun u v => lam_app (lam_app R u) v)
               (subst_enc_list_at x _) (subst_enc_list_at y _)). }
    refine (_; (lstep_appl _ _ _ (lstep_beta_abs _ (isabs_enc_list x)), _)).
    refine (_; (lstep_to (t' := lam_app (lam_abs B) (lam_app (lam_abs sg) (enc_list x)))
                  (lstep_beta_abs (subst (lam_app lam_pair_with (lam_app (wk0 (lam_abs sg)) (tvar var1)))
                                     (lift_sub 1 (inst_sub (enc_list x))))
                     (isabs_enc_list y)) _, idpath)).
    unfold inst. refine (ap (fun t => subst t _) (subst_lam_app _ _ _) @ subst_lam_app _ _ _ @ _).
    refine (ap011 lam_app _ (ap (fun t => subst t _) (subst_lam_app _ _ _) @ subst_lam_app _ _ _
                             @ ap011 lam_app (ap (fun t => subst t _) (subst_wk0_any _ _)
                                              @ subst_wk0 _ _) _)).
    2: exact (ap (fun t => subst t _) (rename_enc_list_at x _) @ subst_enc_list_at x _).
    unfold lam_pair_with. refine (ap (fun t => subst t _) (subst_abs2 _ _) @ subst_abs2 _ _ @ _).
    refine (ap (fun u => lam_abs (lam_abs u))
              (ap (fun t => subst t _) (subst_lam_app _ _ _) @ subst_lam_app _ _ _ @ _)).
    refine (ap011 lam_app (ap (fun t => subst t _) (subst_lam_app _ _ _) @ subst_lam_app _ _ _) _).
    exact (ap (fun t => rename t _) (rename_enc_list_at y (m := 0) _) @ rename_enc_list_at y _).
  Qed.

  (** With [g] in polynomial time, so is [map_fst g]; its results are
      bounded by [r(n) + n] for a monotone bound [r] of [g]'s. *)
  Lemma polytime_map_fst `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {g : list Bool -> list Bool}
    : IsPolyTime enc_list enc_list length length g
      -> IsPolyTime enc_pair enc_pair pair_size pair_size (map_fst g).
  Proof.
    intro pg. strip_truncations. destruct pg as [T [r [[[cg hT] hr] bg]]].
    pose proof (poly_bounded_le_poly_bound T hT) as qT.
    pose proof (poly_bounded_le_poly_bound r hr) as qr.
    clear hT hr. strip_truncations. destruct qT as [c [d qT]], qr as [c' [d' qr]].
    refine (tr (fun n => 5 + poly_bound c d n; (fun n => poly_bound c' d' n + n; (_, _, _, _)))).
    - exact (lcomputable_map_fst (fun n m l => poly_bound_monotone c d l) (lcomputable_mono qT cg)).
    - exact (poly_bounded_add _ _ (poly_bounded_const 5) (poly_bounded_poly_bound c d)).
    - exact (poly_bounded_add _ _ (poly_bounded_poly_bound c' d') poly_bounded_id).
    - intros [x y]. refine (nat_add_monotone _ (leq_add_l _ _)).
      exact (leq_trans (bg x) (leq_trans (qr _) (poly_bound_monotone c' d' (leq_add_r _ _)))).
  Qed.

End MapFst.

(** * 2. NP closed under reductions *)

Section Closure.

  (** If [q] is in NP and [p] reduces to [q] by [g], then [p] is in NP
      (Lemma 7.1): the verifier of [p] runs [g] on the instance and then
      [q]'s verifier, and a certificate for [g x] serves for [x]. *)
  Theorem inNP_polyreduces `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (p q : list Bool -> Type) : InNP q -> PolyReduces p q -> InNP p.
  Proof.
    intros hq hpq. strip_truncations.
    destruct hq as [R [b [[[vq hR] hc] hb]]], hpq as [g [cg hg]].
    pose proof (poly_bounded_le_poly_bound b hb) as qb. clear hb.
    strip_truncations. destruct qb as [cb [db qb]], vq as [f [cf hf]].
    (* [strip_truncations] also opened [cg]; [tr] gives it back. *)
    pose proof cg as cg'. destruct cg' as [Tg [rg [[[_ _] hrg] bg]]].
    refine (tr (fun x y => R (g x) y; (fun n => poly_bound cb db (rg n); (_, _, _, _)))).
    - exact (tr (f o map_fst g; (polytime_compose isabs_enc_pair cf (polytime_map_fst (tr cg)),
                                 fun z => hf (map_fst g z)))).
    - exact (fun x y h => snd (hg x) (hR (g x) y h)).
    - intros x h. destruct (hc (g x) (fst (hg x) h)) as [y [ly r]].
      exact (y; (leq_trans ly (leq_trans (qb _) (poly_bound_monotone cb db (bg x))), r)).
    - exact (poly_bounded_compose rg _ hrg (poly_bounded_poly_bound cb db)).
  Qed.

End Closure.

(** * 3. NP-hardness *)

(** [p] is NP-hard when every problem in NP reduces to it, and
    NP-complete when it is moreover in NP (Definition 6). *)
Definition NPHard `{lem : ExcludedMiddle} `{ua : Univalence} (p : list Bool -> Type) : Type
  := forall q : list Bool -> Type, InNP q -> PolyReduces q p.

Definition NPComplete `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : list Bool -> Type) : Type := NPHard p * InNP p.

Example npcomplete_nphard `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : list Bool -> Type) : NPComplete p -> NPHard p := fst.

Section Hardness.

  (** Hardness passes along a reduction (Lemma 7.2). *)
  Theorem nphard_polyreduces `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (p q : list Bool -> Type)
    : NPHard p -> PolyReduces p q -> NPHard q.
  Proof. exact (fun hp hpq s hs => polyreduces_trans s p q (hp s hs) hpq). Qed.

  (** An NP-complete problem reducing to a problem in NP makes that
      problem NP-complete. *)
  Corollary npcomplete_polyreduces `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (p q : list Bool -> Type)
    : NPComplete p -> InNP q -> PolyReduces p q -> NPComplete q.
  Proof. exact (fun hp hq hpq => (nphard_polyreduces p q (fst hp) hpq, hq)). Qed.

  (** An NP-hard problem in P puts every problem in NP into P. *)
  Corollary nphard_inP `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (p : list Bool -> Type)
    : NPHard p -> InP p -> forall q, InNP q -> InP q.
  Proof. exact (fun hp hpP q hq => inP_polyreduces q p hpP (hp q hq)). Qed.

End Hardness.
