(** Linearity of the wedge of [Tensor/Wedge] in its factors, and the
    maps on families that sums and reindexings keep multilinear and
    alternating. The wedge [a ∧ b] is additive in [b], so it carries
    finite sums in [b] to finite sums, and negating [a] negates it.
    Reading the family of [b] through [transport Fin p] reads the
    family of the wedge through [transport Fin] along the matching
    path. Any two paths between the same sizes are equal, so two
    reindexings by [transport Fin] compose to a third. Sums of
    multilinear or alternating maps are again so, and so is a map read
    through [transport Fin p]. These are the steps [Differential/ExtDeriv]
    takes with [d w = Σⱼ dxⱼ ∧ ∂ⱼ w].

    Original, over [Tensor/Wedge].

    Contents:
    1. Reindexing along paths of sizes
    2. The wedge linear in its factors
    3. Sums and reindexings of multilinear and alternating maps

    Layer: Tensor.
    Dependencies: Wedge, Multilinear, Alternating; Analysis TaylorPoly;
    Algebra Module; Combinatorics FiniteSum, FiniteSumRing, ListSum;
    Reals Axioms, Ring; Hierarchy Operations, Notations, Monoid, Ring,
    FinSets, Update; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring Update.
From Quince.Reals Require Import Axioms Ring.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing ListSum.
From Quince.Algebra Require Import Module.
From Quince.Analysis Require Import TaylorPoly.
From Quince.Tensor Require Import Multilinear Alternating Wedge.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

(** Sums of reals use the ring's commutative monoid, as in [Wedge]. *)
#[local] Hint Extern 0 (@IsCommutativeMonoid R _ _) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** * 1. Reindexing along paths of sizes *)

(** [nat] is a set, so [transport Fin] depends only on the endpoints. *)
Lemma transport_fin_path {a b : nat} (p q : a = b) (i : Fin a)
  : transport Fin p i = transport Fin q i.
Proof. exact (ap (fun r => transport Fin r i) (path_ishprop p q)). Qed.

Lemma transport_fin_compose {a b c : nat} (p : a = b) (q : b = c) (r : a = c) (i : Fin a)
  : transport Fin q (transport Fin p i) = transport Fin r i.
Proof. exact ((transport_pp Fin p q i)^ @ transport_fin_path _ r i). Qed.

Lemma transport_fin_square {a b b' c : nat} (p : a = b) (q : b = c) (p' : a = b')
  (q' : b' = c) (i : Fin a)
  : transport Fin q (transport Fin p i) = transport Fin q' (transport Fin p' i).
Proof. exact (transport_fin_compose p q (p' @ q') i @ transport_pp Fin p' q' i). Qed.

(** * 2. The wedge linear in its factors *)

Section WedgeLinear.

  Context `{Funext} {V : Type}.

  Lemma wedge_alt_plus_r {k l : nat} (a : (Fin k -> V) -> R) (b c : (Fin l -> V) -> R)
    (v : Fin (l + k)%nat -> V)
    : wedge_alt a (fun u => b u + c u) v = wedge_alt a b v + wedge_alt a c v.
  Proof.
    unfold wedge_alt.
    match goal with |- ?c * fsum ?f = ?c * fsum ?g + ?c * fsum ?h =>
      transitivity (c * (fsum g + fsum h)); [apply ap | ring_paths] end.
    refine (_ @ fsum_plus _ _). apply fsum_ext. intro s. ring_paths.
  Qed.

  Lemma wedge_alt_zero_r {k l : nat} (a : (Fin k -> V) -> R) (v : Fin (l + k)%nat -> V)
    : wedge_alt (l := l) a (fun _ => 0) v = 0.
  Proof.
    unfold wedge_alt.
    transitivity (/ (Rfact k * Rfact l) * fsum (fun _ : Fin (l + k)%nat <~> Fin (l + k)%nat => 0)).
    - apply ap. apply fsum_ext. intro s. ring_paths.
    - rewrite fsum_zero. ring_paths.
  Qed.

  (** Finite sums in the right factor. *)
  Lemma wedge_alt_sum_r {k l : nat} (a : (Fin k -> V) -> R) {m : nat}
    (B : Fin m -> (Fin l -> V) -> R) (v : Fin (l + k)%nat -> V)
    : wedge_alt a (fun u => sum_fin m (fun j => B j u)) v
      = sum_fin m (fun j => wedge_alt a (B j) v).
  Proof.
    induction m as [| m IH].
    - exact (wedge_alt_zero_r a v).
    - cbn. rewrite wedge_alt_plus_r. exact (ap (fun x => x + _) (IH (fun j => B (inl j)))).
  Qed.

  Lemma wedge_alt_neg_l {k l : nat} (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R)
    (v : Fin (l + k)%nat -> V)
    : wedge_alt (fun u => - a u) b v = - wedge_alt a b v.
  Proof.
    unfold wedge_alt.
    match goal with |- ?c * fsum ?f = - (?c * fsum ?g) =>
      transitivity (c * - fsum g); [apply ap | ring_paths] end.
    rewrite <- fsum_neg. apply fsum_ext. intro s. ring_paths.
  Qed.

  (** Reading the right factor's family through [transport Fin p]. *)
  Lemma wedge_alt_transport_r {k m m' : nat} (p : m = m') (a : (Fin k -> V) -> R)
    (b : (Fin m -> V) -> R) (v : Fin (m' + k)%nat -> V)
    : wedge_alt a (fun u => b (fun i => u (transport Fin p i))) v
      = wedge_alt a b (fun i => v (transport Fin (ap (fun z => (z + k)%nat) p) i)).
  Proof. destruct p. reflexivity. Qed.

End WedgeLinear.

(** * 3. Sums and reindexings of multilinear and alternating maps *)

Section Closure.

  Context `{Funext} {V : Type} `{Plus V} `{Scalar R V}.

  Global Instance ismultilinear_fn_plus {m : nat} (f g : (Fin m -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) f}
    `{!IsMultilinear (R := R) (M := fun _ => V) g}
    : IsMultilinear (R := R) (M := fun _ => V) (fun v => f v + g v).
  Proof.
    constructor.
    - intros v i x y.
      rewrite (@multilinear_plus R m (fun _ => V) _ _ R _ _ f _ v i x y),
        (@multilinear_plus R m (fun _ => V) _ _ R _ _ g _ v i x y).
      ring_paths.
    - intros v i r x.
      rewrite (@multilinear_scalar R m (fun _ => V) _ _ R _ _ f _ v i r x),
        (@multilinear_scalar R m (fun _ => V) _ _ R _ _ g _ v i r x).
      change (scalar r ?w) with (r * w). ring_paths.
  Qed.

  Lemma ismultilinear_sum_fin {m n : nat} (F : Fin n -> (Fin m -> V) -> R)
    (hF : forall j, IsMultilinear (R := R) (M := fun _ => V) (F j))
    : IsMultilinear (R := R) (M := fun _ => V) (fun v => sum_fin n (fun j => F j v)).
  Proof.
    induction n as [| n IH].
    - constructor; intros; cbn; [ring_paths | change (scalar r ?w) with (r * w); ring_paths].
    - exact (ismultilinear_fn_plus _ _ (IsMultilinear0 := IH (fun j => F (inl j)) (fun j => hF (inl j)))
               (IsMultilinear1 := hF (inr tt))).
  Qed.

  Lemma ismultilinear_transport {m m' : nat} (p : m = m') (f : (Fin m -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) f}
    : IsMultilinear (R := R) (M := fun _ => V) (fun v : Fin m' -> V => f (fun i => v (transport Fin p i))).
  Proof. destruct p. exact _. Qed.

End Closure.

Section AlternatingClosure.

  Context {V : Type}.

  Global Instance isalternating_fn_plus {m : nat} (f g : (Fin m -> V) -> R)
    `{!IsAlternating f} `{!IsAlternating g}
    : IsAlternating (fun v => f v + g v).
  Proof.
    intros v a b nab e. rewrite (alternating_eq f v a b nab e), (alternating_eq g v a b nab e).
    ring_paths.
  Qed.

  Lemma isalternating_sum_fin {m n : nat} (F : Fin n -> (Fin m -> V) -> R)
    (hF : forall j, IsAlternating (F j))
    : IsAlternating (fun v => sum_fin n (fun j => F j v)).
  Proof.
    induction n as [| n IH]; [intros v a b _ _; reflexivity |].
    exact (isalternating_fn_plus _ _ (IsAlternating0 := IH (fun j => F (inl j)) (fun j => hF (inl j)))
             (IsAlternating1 := hF (inr tt))).
  Qed.

  Lemma isalternating_transport {m m' : nat} (p : m = m') (f : (Fin m -> V) -> R)
    `{!IsAlternating f}
    : IsAlternating (fun v : Fin m' -> V => f (fun i => v (transport Fin p i))).
  Proof. destruct p. exact _. Qed.

End AlternatingClosure.
