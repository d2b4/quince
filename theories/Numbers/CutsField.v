(** Dedekind cuts are an Archimedean ordered field, under the section
    hypotheses [ExcludedMiddle] and [Univalence]. Hierarchy/OrderedRing's
    ordered fields carry decidable trichotomy, which is classical for
    cuts: excluded middle decides [0 < x] and [x < 0], and when neither
    holds, [x = 0] follows constructively. The reciprocal is that of
    CutsInv on positive cuts, its negation on negative cuts, and zero at
    zero. Excluded middle is the kernel's, taken as a hypothesis here
    and never as a global axiom. The constructive ordered field, over
    an apartness rather than decidable trichotomy, is left for later.

    Original. The statement is the HoTT Book's (section 11.2), cited for
    its statement only; the proofs are written fresh.

    Contents:
    1. Constructive order facts
    2. Trichotomy and the reciprocal
    3. The decidable field
    4. The strictly ordered ring
    5. The Archimedean ordered field

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, Linarith, Cuts, CutsAdd, CutsAddLaws,
    CutsMult, CutsMultLaws, CutsOrder, CutsOrderAlg, CutsInv,
    CutsInvLaw, CutsRing, Hierarchy Operations, Notations, Orders,
    Monoid, Ring, Field, OrderedRing; HoTT Basics, Types,
    Truncations, ExcludedMiddle; Stdlib Setoid, Morphisms, Ring.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Linarith Cuts CutsAdd CutsAddLaws
  CutsMult CutsMultLaws CutsOrder CutsOrderAlg CutsInv CutsInvLaw CutsRing.
From Stdlib Require Import Setoid Morphisms Ring.
Local Open Scope hierarchy_scope.

(** * 1. Constructive order facts *)

Lemma cut_not_lt_le (x y : Cut) : ~ cut_lt x y -> cut_le y x.
Proof.
  intros n q l. refine (Trunc_rec _ (fst (cut_lower_rounded y q) l)). intros [r [p l']].
  refine (Trunc_rec _ (cut_located x q r p)). intros [lx | ux].
  - exact lx.
  - exact (Empty_rec (n (tr (r; (ux, l'))))).
Qed.

Lemma cut_neg_pos (x : Cut) : cut_lt x cut_zero -> cut_lt cut_zero (cut_neg x).
Proof.
  intro h. refine (Trunc_functor (-1) _ h). intros [q [u l]]. change (q < 0) in l.
  exists (- q). split.
  - change (0 < - q). linarith.
  - change (upper x (- - q)). refine (transport (upper x) _ u). q_ring.
Qed.

Section Field.

  Context `{ExcludedMiddle} `{Univalence}.

  (** * 2. Trichotomy and the reciprocal *)

  Lemma cut_zero_of_not_lt (x : Cut) : ~ cut_lt cut_zero x -> ~ cut_lt x cut_zero -> x = cut_zero.
  Proof.
    intros n1 n2. exact (cut_le_antisym _ _ (cut_not_lt_le _ _ n1) (cut_not_lt_le _ _ n2)).
  Qed.

  Definition cut_trichotomy (x y : Cut) : ((cut_lt x y) + (x = y)) + (cut_lt y x).
  Proof.
    destruct (LEM (cut_lt x y) _) as [l | nl]; [exact (inl (inl l)) |].
    destruct (LEM (cut_lt y x) _) as [g | ng]; [exact (inr g) |].
    exact (inl (inr (cut_le_antisym _ _ (cut_not_lt_le _ _ ng) (cut_not_lt_le _ _ nl)))).
  Defined. (* data: its value is computed with *)

  Definition cut_inv (x : Cut) : Cut
    := match LEM (cut_lt cut_zero x) _ with
       | inl p => cut_inv_pos x p
       | inr _ => match LEM (cut_lt x cut_zero) _ with
                  | inl n => cut_neg (cut_inv_pos (cut_neg x) (cut_neg_pos x n))
                  | inr _ => cut_zero
                  end
       end.

  #[local] Instance inv_cut : Inv Cut := cut_inv.

  Example inv_cut_unfold (x : Cut) : / x = cut_inv x := idpath.

  Local Ltac destruct_lem :=
    match goal with |- context [LEM ?P ?h] => destruct (LEM P h) end.

  Local Tactic Notation "destruct_lem" "as" simple_intropattern(pat) :=
    match goal with |- context [LEM ?P ?h] => destruct (LEM P h) as pat end.

  Lemma cut_inv_zero : cut_inv cut_zero = cut_zero.
  Proof.
    unfold cut_inv; cbv beta. destruct_lem; [exact (Empty_rec (cut_lt_irrefl _ c)) |].
    reflexivity.
  Qed.

  Lemma cut_mult_inv (x : Cut) : x <> cut_zero -> cut_mult x (cut_inv x) = cut_one.
  Proof.
    intro nz. unfold cut_inv; cbv beta. destruct_lem as [p | n1]; [exact (cut_mult_inv_pos x p) |].
    destruct_lem as [m | n2].
    - refine (ring_neg_mult_r (A := Cut) x _ @ _).
      refine ((ring_neg_mult_l (A := Cut) x _)^ @ _).
      exact (cut_mult_inv_pos (cut_neg x) _).
    - exact (Empty_rec (nz (cut_zero_of_not_lt x n1 n2))).
  Qed.

  (** * 3. The decidable field *)

  Global Instance isdecfield_cut : IsDecField Cut.
  Proof.
    snapply Build_IsDecField.
    - exact _.
    - intro e. exact (cut_lt_irrefl cut_zero (transport (cut_lt cut_zero) e cut_zero_lt_one)).
    - exact cut_inv_zero.
    - exact cut_mult_inv.
  Qed.

  (** * 4. The strictly ordered ring *)

  Lemma cut_sub_pos (y z : Cut) : cut_lt y z -> cut_lt cut_zero (cut_plus z (cut_neg y)).
  Proof.
    intro h. exact (transport (fun w => cut_lt w _) (cut_plus_neg_r y) (cut_plus_lt_r _ _ _ h)).
  Qed.

  Lemma cut_mult_lt_l (x y z : Cut) : cut_lt cut_zero x -> cut_lt y z -> cut_lt (x * y) (x * z).
  Proof.
    intros px h.
    pose proof (cut_plus_lt_r _ _ (x * y) (cut_mult_pos x _ px (cut_sub_pos y z h))) as k.
    refine (transport (fun w => cut_lt w _) (cut_plus_zero_l _)
              (transport (fun w => cut_lt _ w) _ k)).
    change (x * (z + - y) + x * y = x * z).
    refine (ap (fun w => w + x * y) (ring_distr_l x z (- y)) @ _).
    refine ((sg_assoc (op := plus) _ _ _)^ @ _).
    refine (ap (plus (x * z)) (ring_distr_l x (- y) y)^ @ _).
    refine (ap (fun w => x * z + x * w) (group_inv_l (op := plus) (unit := zero) y) @ _).
    refine (ap (plus (x * z)) (ring_mult_0_r x) @ _).
    exact (monoid_unit_r (op := plus) (unit := zero) _).
  Qed.

  #[local] Instance isstrictorder_cut : IsStrictOrder Cut.
  Proof.
    snapply Build_IsStrictOrder.
    - intros x y. exact _.
    - exact cut_lt_irrefl.
    - exact cut_lt_trans.
  Qed.

  Global Instance isstrictorderedring_cut : IsStrictOrderedRing Cut.
  Proof.
    snapply Build_IsStrictOrderedRing.
    - snapply Build_IsOrderedRing.
      + exact _.
      + snapply Build_IsPartialOrder; [snapply Build_IsPreOrder |].
        * intros x y. exact _.
        * exact cut_le_refl.
        * exact cut_le_trans.
        * exact cut_le_antisym.
      + exact cut_plus_le_l.
      + exact (cut_lt_le _ _ cut_zero_lt_one).
      + exact cut_mult_nonneg.
    - exact isstrictorder_cut.
    - intros x y. split.
      + intro h. exact (cut_lt_le x y h, fun k => cut_lt_irrefl x (cut_lt_le_trans x y x h k)).
      + intros [k nk]. destruct (LEM (cut_lt x y) _) as [l | nl]; [exact l |].
        exact (Empty_rec (nk (cut_not_lt_le x y nl))).
    - exact cut_zero_lt_one.
    - exact cut_mult_lt_l.
    - intros x y z px h.
      exact (transport (fun w => cut_lt w _) (cut_mult_comm x y)
               (transport (fun w => cut_lt _ w) (cut_mult_comm x z) (cut_mult_lt_l x y z px h))).
  Qed.

  (** * 5. The Archimedean ordered field *)

  Global Instance isarchimedeanfield_cut : IsArchimedeanField Cut.
  Proof.
    snapply Build_IsArchimedeanField.
    - snapply Build_IsOrderedField.
      + exact isdecfield_cut.
      + exact isstrictorderedring_cut.
      + exact cut_trichotomy.
    - intro x. refine (Trunc_functor (-1) _ (cut_archimedean x)). intros [n h].
      exists n. exact (transport (cut_lt x) (of_nat_cut n)^ h).
  Defined. (* data: an instance whose fields are computed with *)

End Field.
