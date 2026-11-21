(** The normaliser of a subgroup. The normaliser of [H] holds at [g]
    when conjugating by [g] keeps [H]: [g x g⁻¹ ∈ H] exactly when
    [x ∈ H]. It is a subgroup containing [H], and [H] is a normal
    subgroup of it. For a finite group and a finite subgroup [H], one
    inclusion is enough: if [g⁻¹ h g ∈ H] for every [h ∈ H], conjugation
    by [g] sends [H] onto a subset of [H] with as many elements, so onto
    [H]; and membership in the normaliser is decidable.

    Original, under Univalence. The statement shapes are Mathlib's
    [Subgroup.normalizer] and [Subgroup.le_normalizer]
    (Algebra.Group.Subgroup.Defs), [Subgroup.normal_in_normalizer]
    (Algebra.Group.Subgroup.Basic) and [Subgroup.mem_normalizer_fintype]
    (Algebra.Group.Subgroup.Finite), the last for a finite group where
    Mathlib needs only [H] finite, and with [g⁻¹Hg ⊆ H] in place of
    [gHg⁻¹ ⊆ H]; nothing is copied.

    Contents:
    1. The normaliser
    2. [H] is normal in its normaliser
    3. The finite case

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes ClassCount.
From Quince.Algebra Require Import Subgroup NormalSubgroup NormalClosure LeftCoset.

Section Normaliser.
  Context {ua : Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (H : A -> Type) `{!IsSubgroup op e inv H}.

  Local Notation conj := (conj_by (op := op) (inv := inv)).

  (** * 1. The normaliser *)

  Definition normaliser (g : A) : Type := forall x, H (conj g x) <-> H x.

  Global Instance ishprop_normaliser (g : A) : IsHProp (normaliser g) := _.

  Lemma conj_unit (x : A) : conj e x = x.
  Proof. unfold conj_by. group_paths op e inv. Qed.

  Lemma conj_op (g h x : A) : conj (op g h) x = conj g (conj h x).
  Proof. unfold conj_by. group_paths op e inv. Qed.

  Lemma conj_inv_r (g x : A) : conj g (conj (inv g) x) = x.
  Proof. unfold conj_by. group_paths op e inv. Qed.

  Lemma conj_inv_l (g x : A) : conj (inv g) (conj g x) = x.
  Proof. unfold conj_by. group_paths op e inv. Qed.

  Global Instance issubgroup_normaliser : IsSubgroup op e inv normaliser.
  Proof.
    srefine (Build_IsSubgroup A op e inv normaliser _ _ _ _).
    - intro x. rewrite conj_unit. exact (idmap, idmap).
    - intros g h ng nh x. rewrite conj_op.
      exact (fst (nh x) o fst (ng _), snd (ng _) o snd (nh x)).
    - intros g ng x. pose proof (ng (conj (inv g) x)) as c. rewrite conj_inv_r in c.
      exact (snd c, fst c).
  Qed.

  Example normaliser_unit : normaliser e := subgroup_unit normaliser.

  Lemma subgroup_normaliser (g : A) (hg : H g) : normaliser g.
  Proof.
    intro x. split.
    - intro c. refine (transport H _ (subgroup_op H _ _ (subgroup_op H _ _ (subgroup_inv H g hg) c) hg)).
      unfold conj_by. group_paths op e inv.
    - intro hx. unfold conj_by. exact (subgroup_op H _ _ hg (subgroup_op H _ _ hx (subgroup_inv H g hg))).
  Qed.

  (** * 2. [H] is normal in its normaliser *)

  Local Notation N := (subgroup_carrier normaliser).

  Definition normaliser_restrict (u : N) : Type := H u.1.

  Global Instance isnormal_normaliser_restrict
    : IsNormalSubgroup (subgroup_mul normaliser) (subgroup_one normaliser)
        (subgroup_neg normaliser) normaliser_restrict.
  Proof.
    srefine {| normal_subgroup := issubgroup_preimage (opB := op) (eB := e) (invB := inv)
                                    (pr1 : N -> A) H |}.
    intros u n hn. exact (snd (u.2 n.1) hn).
  Defined. (* data: an instance whose fields are computed with *)

  Example normaliser_restrict_one : normaliser_restrict (subgroup_one normaliser) = H e := idpath.

  (** * 3. The finite case *)

  Context `{!Finite A} `{!Finite (subgroup_carrier H)}.

  Global Instance decidable_normaliser (g : A) : Decidable (normaliser g).
  Proof.
    unfold normaliser, iff.
    pose proof (fun x => decidable_subgroup (op := op) (e := e) (inv := inv) H x) as d.
    pose proof (fun x => finite_decidable_hprop (H x)) as f.
    exact (decidable_finite_hprop _).
  Defined. (* computes: the decision *)

  Global Instance finite_normaliser : Finite N := _.

  Definition conj_equiv (g : A) : A <~> A
    := equiv_adjointify (conj g) (conj (inv g)) (conj_inv_r g) (conj_inv_l g).

  Example conj_equiv_apply (g x : A) : conj_equiv g x = op g (op x (inv g)) := idpath.

  (** If conjugating by [g⁻¹] keeps [H] inside [H], then [g] normalises [H]. *)
  Theorem normaliser_of_sub (g : A) (s : forall h, H h -> H (op (inv g) (op h g)))
    : normaliser g.
  Proof.
    assert (back : forall x, H (conj g x) -> H x).
    { intros x c. refine (transport H _ (s _ c)). unfold conj_by. group_paths op e inv. }
    intro x. split. 1: exact (back x).
    refine (subset_fcard_eq H (fun y => H (conj g y)) back _ x).
    exact (fcard_equiv' (equiv_functor_sigma_pb (Q := H) (conj_equiv g)))^.
  Qed.
End Normaliser.
