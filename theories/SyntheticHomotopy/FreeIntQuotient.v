(** Quotients by free actions of the integers. An automorphism [f] of
    a set [R] whose iterates are pointwise distinct is a free action of
    [Int]; its coequalizer with the identity, [Coeq f idmap], is then a
    set ([isset_RmodZ]). That it is the set-quotient of [R] by the
    action, with no 0-truncation, is upstream's aim but a TODO there,
    and is not proved here. By the flattening lemma the coequalizer is
    the total space of the family over the circle with fibre [R] and
    monodromy [f]; a path in that total space over [loop^n] gives an
    equation [f^n r = r'], and freeness makes [n] unique.

    Re-proved from Coq-HoTT (commit fd312335), module
    HIT.FreeIntQuotient; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. The quotient of a free action is a set
    2. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.HIT.FreeIntQuotient; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 91 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Spaces.Int Spaces.Circle.
From HoTT Require Import Colimits.Coeq HIT.Flattening Truncations.Core
  Truncations.Connectedness.

Local Open Scope path_scope.

(** * 1. The quotient of a free action is a set *)

Section FreeIntAction.

  Context `{Univalence}.
  Context (R : Type) `{IsHSet R}.

  (** A free action of [Int]: an automorphism [f] (the action of [1])
      whose iterates are pointwise distinct. *)
  Context (f : R <~> R)
          (f_free : forall (r : R) (n m : Int),
                      (int_iter f n r = int_iter f m r) -> (n = m)).

  (** The quotient, the coequalizer of [f] and the identity. *)
  Let RmodZ := Coeq f idmap.

  (** It is the total space of the family over [Circle] with fibre [R]
      and monodromy [f], by flattening, and that total space is a
      set. *)
  #[export] Instance isset_RmodZ : IsHSet RmodZ.
  Proof.
    nrefine (istrunc_equiv_istrunc
              { z : Circle & Circle_rec Type R (path_universe f) z}
              (_ oE (@equiv_flattening _ Unit Unit idmap idmap
                                  (fun _ => R) (fun _ => f))^-1
              oE _));
    try exact _.
    - unshelve rapply equiv_adjointify.
      + simple refine (Wtil_rec _ _ _).
        * intros u r; exact (coeq r).
        * intros u r; cbn. exact ((cglue r)^).
      + simple refine (Coeq_rec _ _ _).
        * exact (cct tt).
        * intros r; exact ((ppt tt r)^).
      + refine (Coeq_ind _ (fun a => 1) _); cbn; intros b.
        rewrite transport_paths_FlFr, concat_p1, ap_idmap.
        apply moveR_Vp; rewrite concat_p1.
        rewrite ap_compose.
        rewrite (Coeq_rec_beta_cglue
                   (Wtil Unit Unit idmap idmap (unit_name R) (unit_name f))
                   (cct tt) (fun r => (ppt tt r)^) b).
        rewrite ap_V; symmetry.
        exact (inverse2
                  (Wtil_rec_beta_ppt
                     RmodZ (unit_name (fun r => coeq r))
                     (unit_name (fun r => (cglue r)^)) tt b) @ inv_V _).
      + simple refine (Wtil_ind _ _ _); cbn.
        { intros [] ?; reflexivity. }
        intros [] r; cbn.
        rewrite transport_paths_FlFr, concat_p1, ap_idmap.
        apply moveR_Vp; rewrite concat_p1.
        rewrite ap_compose.
        refine (_ @ ap (ap _) (Wtil_rec_beta_ppt
                   RmodZ (unit_name (fun r => coeq r))
                   (unit_name (fun r => (cglue r)^)) tt r)^).
        rewrite ap_V.
        rewrite (Coeq_rec_beta_cglue
                   (Wtil Unit Unit idmap idmap (unit_name R) (unit_name f))
                   (cct tt) (fun r0 : R => (ppt tt r0)^) r).
        symmetry; apply inv_V.
    - apply equiv_functor_sigma_id; intros x.
      apply equiv_path.
      revert x; refine (Circle_ind _ 1 _); cbn.
      rewrite transport_paths_FlFr, concat_p1.
      apply moveR_Vp; rewrite concat_p1.
      rewrite Circle_rec_beta_loop.
      unfold loop.
      exact (Coeq_rec_beta_cglue _ _ _ _).
    - apply istrunc_S.
      intros xu yv.
      nrefine (istrunc_equiv_istrunc (n := -1) _ (equiv_path_sigma _ xu yv)).
      destruct xu as [x u], yv as [y v]; cbn.
      apply hprop_allpath.
      intros [p r] [q s].
      set (P := Circle_rec Type R (path_universe f)) in *.
      assert (forall z, IsHSet (P z)).
      { simple refine (Circle_ind _ _ _); cbn beta.
        - exact _.
        - apply path_ishprop. }
      apply path_sigma_hprop; cbn.
      assert (t := r @ s^); clear r s.
      assert (xb := merely_path_is0connected Circle base x).
      assert (yb := merely_path_is0connected Circle base y).
      strip_truncations. destruct xb, yb.
      revert p q t.
      equiv_intro (equiv_loopCircle_int^-1) n.
      equiv_intro (equiv_loopCircle_int^-1) m.
      subst P.
      rewrite !Circle_action_is_iter.
      intros p. apply ap.
      exact (f_free u n m p).
  Qed.

End FreeIntAction.

(** * 2. Examples *)

(** The empty type has a free action, by its identity; the quotient
    is a set. *)
Example isset_empty_mod `{Univalence}
  : IsHSet (Coeq (idmap : Empty -> Empty) idmap)
  := isset_RmodZ Empty (equiv_idmap Empty) (fun r => Empty_rec r).

(** The [n]-th iterate of the successor adds [n]. *)
Example int_iter_succ_add (n r : Int) : int_iter int_succ n r = (n + r)%int.
Proof.
  induction n as [|n IH|n IH] using Int_ind.
  - reflexivity.
  - rewrite int_iter_succ_l, IH. symmetry; apply int_add_succ_l.
  - rewrite int_iter_pred_l, IH. symmetry; apply int_add_pred_l.
Qed.

(** So the integers act freely on themselves by the successor, and
    the quotient is a set. *)
Example isset_int_mod_succ `{Univalence}
  : IsHSet (Coeq int_succ (idmap : Int -> Int)).
Proof.
  refine (isset_RmodZ Int (Build_Equiv _ _ int_succ _) _).
  intros r n m p; cbn in p.
  rewrite !int_iter_succ_add in p.
  apply (ap (fun k => (k + - r)%int)) in p.
  rewrite <- !int_add_assoc, !int_add_neg_r, !int_add_0_r in p.
  exact p.
Qed.
