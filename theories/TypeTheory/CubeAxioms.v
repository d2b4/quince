(** Orton and Pitts's axioms for the Cartesian cubical sets, with the
    decidable sieves as cofibrations. ax1, connectedness of the interval:
    at stage [[n]] a predicate on the interval that is decidable is a
    decidable sieve on [[n + 1]] whose complement is also a sieve, and
    such a sieve on any cube is all of it or none of it, as the identity
    is in it or not. ax2: the faces [z = 0] and [z = 1] are disjoint, and
    the two ends of the interval differ ([interval_end_ne]). ax7: the
    conjunction [φ ∧ ψ] of a decidable sieve [φ] and a family [ψ] of
    decidable sieves given only where [φ] holds, stable under pullback,
    with the conjunction of [CubeSieve] the case of a total [ψ]. ax5,
    ax6 and ax8 are [CubeCofibration]'s [ds_eq] at the ends, [ds_or] and
    [ds_forall], with [ds_holds_eq], [ds_holds_or] and [ds_holds_forall];
    the connection axioms ax3 and ax4 do not hold for the Cartesian cubes
    and are replaced, as by Angiuli et al., by the diagonal [ds_eq r r'].

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Figure 1, page 4 (ax1 to ax8; ax9, strictness, which Theorem 8.4,
    page 28, gives for [Cof] within [Ω_dec], is not proved here), and
    Theorem 8.2, page 27 (a
    representable interval satisfies ax1 over a cosifted category, as one
    with finite products is); Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), pages 433 and 434: the connection axioms replaced by
    the diagonal cofibration, over [Ω_dec] closed under [=], [∨] and [∀].

    Contents:
    1. Connectedness
    2. Distinct ends
    3. Dependent conjunction

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration.

Section CubeAxioms.

  Context `{Funext}.

  (** Two Booleans true together are equal. *)
  Lemma path_bool_true {b b' : Bool} (p : b = true -> b' = true) (q : b' = true -> b = true)
    : b = b'.
  Proof.
    destruct b, b'; try reflexivity.
    - exact (p idpath)^.
    - exact (q idpath).
  Qed.

  (** * 1. Connectedness *)

  (** The complement of [φ] is a sieve: [φ] holds at [f] when it holds
      at any [g · f]. *)
  Definition ds_complemented {c : cart_cube} (φ : DSieve c) : Type
    := forall (d e : cart_cube) (g : hom e d) (f : hom d c),
       ds_holds φ (cat_comp g f) -> ds_holds φ f.

  Example ds_complemented_top (c : cart_cube) : ds_complemented (ds_top c)
    := fun _ _ _ _ _ => idpath.

  (** ax1: a complemented decidable sieve is all or nothing. *)
  Theorem ds_connected {c : cart_cube} (φ : DSieve c) (hφ : ds_complemented φ)
    : (φ = ds_top c) + (φ = ds_bot c).
  Proof.
    pose (top := fun (p : ds_mem φ (cat_id c) = true) =>
      path_dsieve φ (ds_top c)
        (fun d f => ap (ds_mem φ) (id_right f)^ @ ds_closed φ f (cat_id c) p)).
    pose (bot := fun (p : ds_mem φ (cat_id c) = false) =>
      path_dsieve φ (ds_bot c)
        (fun d f => path_bool_true
           (fun q => p^ @ hφ _ _ f (cat_id c) (ap (ds_mem φ) (id_right f) @ q))
           (fun q => Empty_rec (false_ne_true q)))).
    clearbody top bot. destruct (ds_mem φ (cat_id c)); [left; exact (top idpath) | right; exact (bot idpath)].
  Qed.

  (** At stage [[n]], a decidable predicate on the interval. *)
  Corollary ds_connected_interval {n : nat} (φ : DSieve (cube (S n)))
    (hφ : ds_complemented φ) : (φ = ds_top (cube (S n))) + (φ = ds_bot (cube (S n))).
  Proof. exact (ds_connected φ hφ). Qed.

  (** * 2. Distinct ends *)

  (** ax2: no map lies in both faces [z = 0] and [z = 1]. *)
  Theorem ds_faces_disjoint (n : nat)
    : ds_and (ds_eq (inl (inr tt) : dim_term (S n)) (inr false))
        (ds_eq (inl (inr tt) : dim_term (S n)) (inr true))
      = ds_bot (cube (S n)).
  Proof.
    apply path_dsieve. intros d f. apply path_bool_true; [|intro q; destruct (false_ne_true q)].
    intro q. destruct (fst (ds_holds_and _ _ f) q) as [q0 q1].
    pose ((fst (ds_holds_eq _ _ f) q0)^ @ fst (ds_holds_eq _ _ f) q1) as e.
    exact (Empty_rec (false_ne_true (ap (fun z : _ + Bool =>
                                           match z with inr b => b | inl _ => false end) e))).
  Qed.

  (** * 3. Dependent conjunction *)

  (** A decidable sieve on each [d] where [φ] holds at [f : d -> c],
      natural in [f]: [φ ⇒ cof ψ]. *)
  Record DFam {c : cart_cube} (φ : DSieve c) := {
    df_sieve : forall (d : cart_cube) (f : hom d c), ds_holds φ f -> DSieve d ;
    df_natural : forall (d e : cart_cube) (g : hom e d) (f : hom d c) (p : ds_holds φ f)
      (p' : ds_holds φ (cat_comp g f)),
      df_sieve e (cat_comp g f) p' = ds_pull (df_sieve d f p) g }.

  Arguments df_sieve {c φ} _ {d} f p.
  Arguments df_natural {c φ} _ {d e} g f p p'.

  Lemma df_sieve_path {c : cart_cube} {φ : DSieve c} (ψ : DFam φ) {d : cart_cube}
    {f f' : hom d c} (q : f = f') (p : ds_holds φ f) (p' : ds_holds φ f')
    : df_sieve ψ f p = df_sieve ψ f' p'.
  Proof. destruct q. exact (ap (df_sieve ψ f) (path_ishprop p p')). Qed.

  Definition dand_mem {c : cart_cube} {φ : DSieve c} (ψ : DFam φ) {d : cart_cube}
    (f : hom d c) (b : Bool) (e : ds_mem φ f = b) : Bool
    := match b as b0 return (ds_mem φ f = b0 -> Bool) with
       | true => fun p => ds_mem (df_sieve ψ f p) (cat_id d)
       | false => fun _ => false
       end e.

  Lemma dand_mem_true {c : cart_cube} {φ : DSieve c} (ψ : DFam φ) {d : cart_cube}
    (f : hom d c) (b : Bool) (e : ds_mem φ f = b)
    : dand_mem ψ f b e = true <-> {p : ds_holds φ f & ds_holds (df_sieve ψ f p) (cat_id d)}.
  Proof.
    destruct b; cbn; split.
    - intro q. exact (e; q).
    - intros [p q]. exact (ap (fun p0 => ds_mem (df_sieve ψ f p0) (cat_id d)) (path_ishprop e p)
                           @ q).
    - intro q. destruct (false_ne_true q).
    - intros [p _]. destruct (false_ne_true (e^ @ p)).
  Qed.

  (** ax7: [φ ∧ ψ] holds at [f] when [φ] does and [ψ] holds at the identity there. *)
  Definition ds_dand {c : cart_cube} {φ : DSieve c} (ψ : DFam φ) : DSieve c.
  Proof.
    refine (Build_DSieve c (fun d f => dand_mem ψ f _ idpath) _).
    intros d e g f q. apply (snd (dand_mem_true ψ _ _ _)).
    destruct (fst (dand_mem_true ψ _ _ _) q) as [p r].
    pose (p' := ds_closed φ g f p). exists p'.
    refine (transport (fun S => ds_holds S (cat_id e)) (df_natural ψ g f p p')^ _).
    change (ds_holds (df_sieve ψ f p) (cat_comp (cat_id e) g)).
    refine (transport (fun k => ds_holds (df_sieve ψ f p) k) (id_right g @ (id_left g)^) _).
    exact (ds_closed (df_sieve ψ f p) g (cat_id d) r).
  Defined. (* data: the members, which [ds_dand_value] computes *)

  Lemma ds_holds_dand {c : cart_cube} {φ : DSieve c} (ψ : DFam φ) {d : cart_cube}
    (f : hom d c)
    : ds_holds (ds_dand ψ) f <-> {p : ds_holds φ f & ds_holds (df_sieve ψ f p) (cat_id d)}.
  Proof. exact (dand_mem_true ψ f _ idpath). Qed.

  (** A sieve [ψ] on [c] restricted to where [φ] holds. *)
  Definition dfam_total {c : cart_cube} (φ ψ : DSieve c) : DFam φ.
  Proof.
    refine (Build_DFam c φ (fun d f _ => ds_pull ψ f) _).
    intros d e g f p p'. exact (ap10 (ds_pull_comp _ _ _ f g) ψ).
  Defined. (* data: the restricted sieves, which [ds_dand_total] uses *)

  Example ds_dand_value (c : cart_cube) (ψ : DSieve c) {d : cart_cube} (f : hom d c)
    : ds_mem (ds_dand (dfam_total (ds_top c) ψ)) f = ds_mem ψ (cat_comp (cat_id d) f)
    := idpath.

  (** With [ψ] given everywhere, [φ ∧ ψ] is [CubeSieve]'s conjunction. *)
  Lemma ds_dand_total {c : cart_cube} (φ ψ : DSieve c)
    : ds_dand (dfam_total φ ψ) = ds_and φ ψ.
  Proof.
    apply path_dsieve. intros d f. apply path_bool_true.
    - intro q. destruct (fst (ds_holds_dand _ f) q) as [p r].
      apply (snd (ds_holds_and _ _ f)). refine (p, _).
      exact (transport (fun k => ds_holds ψ k) (id_left f) r).
    - intro q. destruct (fst (ds_holds_and _ _ f) q) as [p r].
      apply (snd (ds_holds_dand _ f)). exists p.
      exact (transport (fun k => ds_holds ψ k) (id_left f)^ r).
  Qed.

  (** The family pulled back along [h]. *)
  Definition dfam_pull {c c' : cart_cube} {φ : DSieve c} (ψ : DFam φ) (h : hom c' c)
    : DFam (ds_pull φ h).
  Proof.
    refine (Build_DFam c' (ds_pull φ h) (fun d f p => df_sieve ψ (cat_comp f h) p) _).
    intros d e g f p p'.
    exact (df_sieve_path ψ (assoc g f h)^ p' (ds_closed φ g _ p) @ df_natural ψ g _ p _).
  Defined. (* data: the pulled back sieves, which [ds_pull_dand] uses *)

  Lemma ds_pull_dand {c c' : cart_cube} {φ : DSieve c} (ψ : DFam φ) (h : hom c' c)
    : ds_pull (ds_dand ψ) h = ds_dand (dfam_pull ψ h).
  Proof. apply path_dsieve. reflexivity. Qed.

End CubeAxioms.
