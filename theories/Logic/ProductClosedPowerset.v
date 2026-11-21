(** The powerset hyperdoctrine on a family of sets closed under
    products. A map [j : X -> HSet] with a binary operation [pr] on [X],
    equivalences [pe : j (pr a b) ≃ j a × j b] and a member [t] with
    [j t] contractible induces a category ([pcp_base]): its objects are
    those of [X], its morphisms [a -> b] the functions [j a -> j b]. It
    has binary products [pr a b], with the projections and pairing
    read through [pe] ([pcp_bp]), and the terminal object [t]. The
    subsets of each [j a], reindexed by preimage, with the quantifier
    along the projection [pr a b -> a] and equality read through [pe],
    form a first-order hyperdoctrine on it ([pcp_hyperdoctrine]), so
    the total category of its subsets is a first-order fibration over
    it ([pcp_first_order]); under excluded middle each fibre is
    Boolean ([pcp_lem], [pcp_dneg]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Example 4.2.3, pp. 235-236, read rendered from a
    scan: the construction there for the sets [A_σ₁ × ⋯ × A_σₙ] of a
    model, made here for any family closed under products, which
    [Logic/SetModelFibration] specialises. The quantifiers and equality
    are those of [Logic/PowersetHyperdoctrine] with [pe] in place of the
    pairing of sets; the total category is [Logic/IndexedFibration]'s.

    Contents:
    1. The base category and its products
    2. Quantifiers and equality
    3. The hyperdoctrine and the first-order fibration
    4. Boolean fibres
    5. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Categories Require Import Category BinProduct Terminal.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine FirstOrderFibration PowersetHyperdoctrine
  IndexedFibration.

Local Open Scope hierarchy_scope.

Local Instance pcp_le (Y : Type) : Le (Y -> HProp) | 0 := subset.

Section ProductClosed.

  Context `{Funext} {X : Type} (j : X -> HSet) (pr : X -> X -> X)
    (pe : forall a b : X, j (pr a b) <~> j a * j b) (t : X) (tc : Contr (j t)).

  (** * 1. The base category and its products *)

  Definition pcp_base : PreCategory := induced_precategory hset_precategory j.

  Definition pcp_pr1 {a b : X} (z : j (pr a b)) : j a := fst (pe a b z).
  Definition pcp_pr2 {a b : X} (z : j (pr a b)) : j b := snd (pe a b z).
  Definition pcp_pair {a b : X} (x : j a) (y : j b) : j (pr a b) := (pe a b)^-1 (x, y).

  Lemma pcp_pr1_pair {a b : X} (x : j a) (y : j b) : pcp_pr1 (pcp_pair x y) = x.
  Proof. exact (ap fst (eisretr (pe a b) (x, y))). Qed.

  Lemma pcp_pr2_pair {a b : X} (x : j a) (y : j b) : pcp_pr2 (pcp_pair x y) = y.
  Proof. exact (ap snd (eisretr (pe a b) (x, y))). Qed.

  Lemma pcp_pair_eta {a b : X} (z : j (pr a b)) : pcp_pair (pcp_pr1 z) (pcp_pr2 z) = z.
  Proof. exact (eissect (pe a b) z). Qed.

  Lemma pcp_pair_unique {c a b : X} (f : j c -> j a) (g : j c -> j b) (h : j c -> j (pr a b))
    (p1 : (fun x => pcp_pr1 (h x)) = f) (p2 : (fun x => pcp_pr2 (h x)) = g)
    : (fun x => pcp_pair (f x) (g x)) = h.
  Proof.
    apply path_forall. intro x.
    refine (_ @ pcp_pair_eta (h x)).
    exact (ap011 pcp_pair (ap10 p1 x)^ (ap10 p2 x)^).
  Qed.

  (** The pairing of [f] and [g] is [x ↦ pe⁻¹ (f x, g x)], by
      definition. *)
  Definition pcp_isbinproduct (a b : X)
    : @IsBinProduct pcp_base a b (pr a b) (@pcp_pr1 a b) (@pcp_pr2 a b).
  Proof.
    intros c f g. snapply Build_Contr.
    - exists (fun x => pcp_pair (f x) (g x)). split; apply path_forall; intro x.
      + exact (pcp_pr1_pair (f x) (g x)).
      + exact (pcp_pr2_pair (f x) (g x)).
    - intros [h [p1 p2]]. apply path_sigma_hprop. exact (pcp_pair_unique f g h p1 p2).
  Defined. (* data: the pairing computes *)

  Definition pcp_bp (a b : pcp_base) : BinProduct a b
    := Build_BinProduct pcp_base a b (pr a b) (@pcp_pr1 a b) (@pcp_pr2 a b) (pcp_isbinproduct a b).

  Lemma pcp_terminal : IsTerminal (C := pcp_base) t.
  Proof. intro a. exact _. Qed.

  (** [s × 1] and the diagonal [⟨1, π₂⟩] on pairs. *)
  Lemma pcp_times_pair {c a : X} (b : X) (s : j c -> j a) (x : j c) (y : j b)
    : hd_times pcp_bp b (s : @hom pcp_base _ c a) (pcp_pair x y) = pcp_pair (s x) y.
  Proof.
    exact (ap011 pcp_pair (ap s (pcp_pr1_pair x y)) (pcp_pr2_pair x y)).
  Qed.

  Example pcp_diag_unfold (a b : X) (z : j (pr a b))
    : hd_diag pcp_bp a b z = pcp_pair z (pcp_pr2 z) := idpath.

  (** * 2. Quantifiers and equality *)

  Definition pcp_ex {a b : X} (U : j (pr a b) -> HProp) : j a -> HProp
    := fun x => Build_HProp (merely {y : j b & U (pcp_pair x y)}).

  Definition pcp_all {a b : X} (U : j (pr a b) -> HProp) : j a -> HProp
    := fun x => Build_HProp (forall y : j b, U (pcp_pair x y)).

  Definition pcp_eq {a b : X} (U : j (pr a b) -> HProp) : j (pr (pr a b) b) -> HProp
    := fun w => hprop_and (U (pcp_pr1 w)) (Build_HProp (pcp_pr2 (pcp_pr1 w) = pcp_pr2 w)).

  (** * 3. The hyperdoctrine and the first-order fibration *)

  Theorem pcp_hyperdoctrine
    : @IsFoHyperdoctrine pcp_base pcp_bp (fun a : X => j a -> HProp)
        (fun a => pcp_le (j a)) (fun _ => _) (fun _ => _) (fun _ => _) (fun _ => _)
        (fun a b f => preimage f) (fun a => pow_imp) (@pcp_ex) (@pcp_all) (@pcp_eq).
  Proof.
    snapply Build_IsFoHyperdoctrine.
    1: snapply Build_IsIndexedPreorder.
    1: (intro a; exact _).
    1: (intros a b f U V p x; exact (p (f x))).
    1-4: (intros; exact (subset_refl _)).
    1: (intro a; exact _).
    1: (intros a b f x u; exact u).
    1: (intros a b f U V x u; exact u).
    1: (intros a b f x u; exact u).
    1-2: (intros a b f U V x u; exact u).
    - intros a b U V. split.
      + intros p z u. apply (p (pcp_pr1 z)). apply tr. exists (pcp_pr2 z).
        exact (transport U (pcp_pair_eta z)^ u).
      + intros p x. apply Trunc_rec. intros [y u].
        exact (transport V (pcp_pr1_pair x y) (p _ u)).
    - intros a b U V. split.
      + intros p z v. exact (transport U (pcp_pair_eta z) (p _ v _)).
      + intros p x v y. apply p. exact (transport V (pcp_pr1_pair x y)^ v).
    - intros a b U V. split.
      + intros p z u. apply p. split.
        * exact (transport U (pcp_pr1_pair z _)^ u).
        * exact (ap pcp_pr2 (pcp_pr1_pair z _) @ (pcp_pr2_pair z _)^).
      + intros p w [u q].
        refine (transport V _ (p _ u)). cbn.
        exact (ap (pcp_pair (pcp_pr1 w)) q @ pcp_pair_eta w).
    - intros c a b s U x. apply Trunc_functor. intros [y u]. exists y.
      exact (transport U (pcp_times_pair b s x y)^ u).
    - intros c a b s U x v y.
      exact (transport U (pcp_times_pair b s x y) (v y)).
    - intros c a b s U w [u q]. cbn in u, q |- *.
      set (z := pcp_pr1 w) in *.
      assert (k1 : pcp_pr1 (hd_times pcp_bp b (hd_times pcp_bp b (s : @hom pcp_base _ c a)) w)
                   = hd_times pcp_bp b (s : @hom pcp_base _ c a) z)
        by exact (pcp_pr1_pair _ _).
      assert (k2 : pcp_pr2 (hd_times pcp_bp b (hd_times pcp_bp b (s : @hom pcp_base _ c a)) w)
                   = pcp_pr2 w)
        by exact (pcp_pr2_pair _ _).
      split.
      + exact (transport U k1 u).
      + refine (_ @ q @ k2).
        refine (_ @ (ap pcp_pr2 k1)^).
        exact (pcp_pr2_pair _ _)^.
  Qed.

  Local Notation PI := (hd_indexed pcp_hyperdoctrine).

  (** The total category of pairs [(a, U ⊆ j a)] is a first-order
      fibration over [pcp_base]. *)
  Theorem pcp_first_order
    : IsFirstOrderFibration (ipf_cleaving _ PI) pcp_bp t
        (ipf_top _ PI (H2 := fun _ => _)) (@ipf_meet _ _ _ _ PI (fun _ => _))
        (ipf_bot _ PI (H3 := fun _ => _)) (@ipf_join _ _ _ _ PI (fun _ => _))
        (@ipf_imp _ _ _ _ PI (fun a => pow_imp)) (@ipf_eq _ _ _ _ PI pcp_bp (@pcp_eq))
        (@ipf_ex _ _ _ _ PI pcp_bp (@pcp_ex)) (@ipf_all _ _ _ _ PI pcp_bp (@pcp_all)).
  Proof. exact (ipf_first_order _ PI _ _ _ _ _ pcp_hyperdoctrine pcp_terminal). Qed.

  (** * 4. Boolean fibres *)

  (** Under excluded middle every subset has a complement: [⊤ ≤ U ∨ ¬U]
      and [¬¬U ≤ U], so the fibres are Boolean. *)
  Lemma pcp_lem `{ExcludedMiddle} {a : X} (U : j a -> HProp) : ⊤ ≤ U ⊔ pow_imp U ⊥.
  Proof.
    intros x _. apply tr. destruct (LEM (U x) _) as [u | n].
    - exact (inl u).
    - exact (inr n).
  Qed.

  Lemma pcp_dneg `{ExcludedMiddle} {a : X} (U : j a -> HProp)
    : pow_imp (pow_imp U ⊥) ⊥ ≤ U.
  Proof.
    intros x nn. destruct (LEM (U x) _) as [u | n].
    - exact u.
    - exact (Empty_rec (nn n)).
  Qed.

End ProductClosed.

(** * 5. Examples *)

Section Examples.

  Context `{Funext}.

  (** Sets themselves, with their products and the unit: the
      existential quantifier of [U ⊆ A × B] is its projection. *)
  Let hset_e (A B : HSet) : prod_hset A B <~> A * B := equiv_idmap.

  Example pcp_ex_hset {A B : HSet} (U : A * B -> HProp) (x : A)
    : @pcp_ex HSet idmap prod_hset hset_e A B U x = Build_HProp (merely {y : B & U (x, y)})
    := idpath.

  Example pcp_pair_hset {A B : HSet} (x : A) (y : B)
    : @pcp_pair HSet idmap prod_hset hset_e A B x y = (x, y)
    := idpath.

  Example pcp_all_hset {A B : HSet} (U : A * B -> HProp) (x : A)
    : @pcp_all _ HSet idmap prod_hset hset_e A B U x = Build_HProp (forall y : B, U (x, y))
    := idpath.

  Example pcp_eq_hset {A B : HSet} (U : A * B -> HProp) (x : A) (y z : B)
    : @pcp_eq HSet idmap prod_hset hset_e A B U ((x, y), z) = hprop_and (U (x, y)) (Build_HProp (y = z))
    := idpath.

End Examples.
