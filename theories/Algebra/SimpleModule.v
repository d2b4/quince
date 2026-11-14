(** Simple modules, and the simple quotients of a module. A left module
    over a ring is simple when its zero and whole submodules differ and
    every submodule is one of them ([IsSimpleModule]). Under
    Univalence, for a submodule [N] of [M], the quotient [M / N] is
    simple exactly when the whole module covers [N]
    ([issimple_quotient_iff_covers]): a submodule of [M / N] has as
    preimage a submodule of [M] above [N], and a submodule of [M] above
    [N] is the preimage of its image.

    Original; the statements are Mathlib's [IsSimpleModule] and
    [covBy_iff_quot_is_simple] (RingTheory/SimpleModule/Basic.lean, at
    commit [56a00585], lines 61 and 123), where [IsSimpleModule] is
    [IsSimpleOrder] on the submodules. Mathlib's lemma takes [A ≤ B] and
    the quotient [B / A]; here [B] is the whole module, and
    [SubmoduleRestrict] reduces a covering step [y ⋖ t] to it, with [t]
    as the module. Nothing is copied.

    Contents:
    1. Simple modules
    2. The quotient's submodules against those above [N]
    3. Simple quotients and covering

    Layer: Algebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Orders Lattice
  LatticeOfOrder.
From Quince.Algebra Require Import Subgroup KernelImage NormalSubgroup QuotientGroup Module
  ModuleHom Submodule SubmoduleLattice QuotientModule ModuleCompositionExists.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

(** A submodule's predicate is a submodule, for any module. *)
#[local] Instance issubmodule_sm_pr1 {R : Type} `{IsRing R} {M : Type}
  `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M} (P : Submodules (R := R) (M := M))
  : IsSubmodule (R := R) P.1 := P.2.

(** * 1. Simple modules *)

Section Simple.
  Context {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M}.

  (** Zero and whole are the only submodules, and they differ. *)
  Definition IsSimpleModule : Type
    := (submodules_zero (R := R) (M := M) <> submodules_whole)
       * (forall P : Submodules (R := R) (M := M),
            (P = submodules_zero) + (P = submodules_whole)).

  Example issimplemodule_at
    : IsSimpleModule
      = ((submodules_zero (R := R) (M := M) <> submodules_whole)
         * (forall P : Submodules (R := R) (M := M),
              (P = submodules_zero) + (P = submodules_whole)))
    := idpath.

End Simple.

Section SimpleQuotient.
  Context `{Univalence} {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M}.

  Local Notation SM := (Submodules (R := R) (M := M)).

  Context (N : SM).

  Local Notation Q := (qm_carrier N.1).
  Local Notation cls := (qm_class N.1).

  (** * 2. The quotient's submodules against those above [N] *)

  Lemma qm_class_merely_surj (q : Q) : merely {m : M & cls m = q}.
  Proof. revert q. srapply Quotient_ind_hprop. intro m. exact (tr (m; idpath)). Qed.

  (** Two classes agree when the difference lies in [N]. *)
  Lemma qm_class_path (m m' : M) : cls m = cls m' -> N.1 (plus (- m) m').
  Proof. exact (related_quotient_paths _ m m'). Qed.

  (** The preimage of a submodule of the quotient. *)
  Definition qm_preimage (S : Submodules (R := R) (M := Q)) : SM
    := (fun m => S.1 (cls m); issubmodule_preimage (R := R) cls S.1).

  Example qm_preimage_apply (S : Submodules (R := R) (M := Q)) (m : M)
    : (qm_preimage S).1 m = S.1 (cls m) := idpath.

  Lemma qm_preimage_above (S : Submodules (R := R) (M := Q)) : N ≤ qm_preimage S.
  Proof.
    intros m nm. change (S.1 (cls m)). rewrite (qm_class_sub N.1 m nm).
    exact (subgroup_unit S.1).
  Qed.

  (** The image of a submodule of [M] in the quotient. *)
  Definition qm_image (Z : SM) : Submodules (R := R) (M := Q)
    := (image (fun u : submodule_carrier Z.1 => cls u.1); issubmodule_image (R := R) _).

  Example qm_image_in (Z : SM) (m : M) (z : Z.1 m) : (qm_image Z).1 (cls m)
    := tr ((m; z); idpath).

  (** * 3. Simple quotients and covering *)

  Lemma quotient_zero_whole (p : submodules_zero (R := R) (M := Q) = submodules_whole)
    (m : M) : N.1 m.
  Proof.
    apply (kernel_qm_class N.1 m).
    pose proof (transport (fun S : Submodules (R := R) (M := Q) => S.1 (cls m)) p^ tt) as z.
    exact z.
  Qed.

  (** A simple quotient: the whole module covers [N]. *)
  Theorem covers_of_simple_quotient (hs : IsSimpleModule (R := R) (M := Q))
    : SubmoduleCovers N submodules_whole.
  Proof.
    refine (submodules_whole_greatest N, _, _).
    - intro p. apply (fst hs). apply path_submodules. intro q. split.
      + intros _. exact tt.
      + intros _. revert q. srapply Quotient_ind_hprop. intro m. apply (qm_class_sub N.1 m).
        exact (transport (fun P : SM => P.1 m) p^ tt).
    - intros z hz _. destruct (snd hs (qm_image z)) as [p | p].
      + left. apply path_submodules. intro m. split.
        * intro zm. apply (kernel_qm_class N.1 m).
          exact (transport (fun S : Submodules (R := R) (M := Q) => S.1 (cls m)) p
                   (qm_image_in z m zm)).
        * exact (hz m).
      + right. apply path_submodules. intro m. split; [intros _; exact tt |]. intros _.
        pose proof (transport (fun S : Submodules (R := R) (M := Q) => S.1 (cls m)) p^ tt) as w.
        revert w. apply Trunc_rec. intros [[z' hz'] e].
        pose proof (hz _ (qm_class_path z' m e)) as d.
        refine (transport z.1 _ (subgroup_op z.1 _ _ hz' d)).
        rewrite (sg_assoc (op := plus)), (group_inv_r (op := plus)). exact (monoid_unit_l m).
  Qed.

  (** The whole module covering [N]: a simple quotient. *)
  Theorem simple_quotient_of_covers (hc : SubmoduleCovers N submodules_whole)
    : IsSimpleModule (R := R) (M := Q).
  Proof.
    destruct hc as [[_ hne] hmax]. split.
    - intro p. apply hne. apply path_submodules. intro m. split; [intros _; exact tt |].
      intros _. exact (quotient_zero_whole p m).
    - intro S. destruct (hmax (qm_preimage S) (qm_preimage_above S)
                           (submodules_whole_greatest _)) as [p | p].
      + left. apply path_submodules. intro q. split.
        * revert q. srapply Quotient_ind_hprop. intros m sm. apply (qm_class_sub N.1 m).
          exact (transport (fun P : SM => P.1 m) p sm).
        * intro e. change (q = 0) in e. destruct e^. exact (subgroup_unit S.1).
      + right. apply path_submodules. intro q. split; [intros _; exact tt |]. intros _.
        pose proof (qm_class_merely_surj q) as w. revert w. apply Trunc_rec. intros [m e].
        destruct e. exact (transport (fun P : SM => P.1 m) p^ tt).
  Qed.

  Theorem issimple_quotient_iff_covers
    : IsSimpleModule (R := R) (M := Q) <-> SubmoduleCovers N submodules_whole.
  Proof. exact (covers_of_simple_quotient, simple_quotient_of_covers). Qed.

End SimpleQuotient.
