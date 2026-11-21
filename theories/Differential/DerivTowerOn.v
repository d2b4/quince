(** Derivative towers on a subset of a normed space. A tower of order
    [n] of [f : E -> F] on [U] is a family [D k : E -> L^k(E, F)] with
    [D 0 x] the constant [f x] at the points [x] of [U], and, for
    [k < n], [D (k + 1) x] the derivative of [D k] at those points, curried
    in its last argument ([IsDerivTowerOn]). On the whole space it is a
    tower of Differential/DerivTower ([isderivtower_on_iff]); a tower on
    [U] is one on every part of [U], of every lower order, and of every
    map that agrees with [f] on [U] ([derivtoweron_ext]). A tower
    of every order is a smooth tower ([IsSmoothTowerOn]).

    Composites: if [f] has a tower on [U], [g] one on [V] of the same
    order, and [f] maps [U] into [V], then the sums of Faà di Bruno's
    formula (Differential/FaaDiBrunoTower) are a tower of [g ∘ f] on [U]
    ([derivtoweron_compose]), and smooth towers give a smooth one
    ([smoothtoweron_compose]). The formula is taken with
    [x ↦ D 0 x] in place of [f], which agrees with [f] on [U] only.

    Only the points of [U] enter, so the notion is meant for an open
    [U], where a derivative at [x] depends on the values near [x]; the
    results here do not use openness.

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Original. The composite is Hardy's Proposition 1 in the form of
    Differential/FaaDiBrunoTower (Hardy, "Combinatorics of Partial
    Derivatives", Electron. J. Combin. 13 (2006) #R1, arXiv
    math/0601149v1, section 2), applied at each point of [U].

    Contents:
    1. Towers on a subset
    2. Composites
    3. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations.
From Quince.Reals Require Import Axioms Abs.
From Quince.Algebra Require Import Module.
From Quince.Functional Require Import Normed NormedInstances BoundedMultilinearSpace
  BoundedMultilinearCurry.
From Quince.Differential Require Import FDeriv FDerivMultilinear DerivTower FaaDiBrunoTower.

Local Open Scope hierarchy_scope.

(** * 1. Towers on a subset *)

Section TowerOn.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    (nE : E -> R) (nF : F -> R) {hE : IsNormedModule E Rabs nE} {hF : IsNormedModule F Rabs nF}.

  Local Notation L k := (BoundedMultilinear R nE nF k).

  (** [D 0 x] is [f x] on [U], and for [k < n] the derivative of [D k]
      at each point [x] of [U] is [D (k + 1) x] curried in its last
      argument. *)
  Definition IsDerivTowerOn (U : E -> HProp) (n : nat) (f : E -> F)
      (D : forall k : nat, E -> L k) : Type
    := prod (forall x, U x -> bml0_eval nE nF (D 0%nat x) = f x)
         (forall (k : nat) (x : E), U x -> (k < n)%nat
            -> HasFDerivAt nE (bml_norm nE nF) (D k) x (bml_curry Rabs nE nF (D (S k) x))).

  (** A tower of every order. *)
  Definition IsSmoothTowerOn (U : E -> HProp) (f : E -> F) (D : forall k : nat, E -> L k) : Type
    := forall n : nat, IsDerivTowerOn U n f D.

  (** On the whole space, a tower on a subset is a tower. *)
  Lemma isderivtower_on_iff (U : E -> HProp) (hU : forall x, U x) (n : nat) (f : E -> F)
      (D : forall k : nat, E -> L k)
    : iff (IsDerivTower nE nF n f D) (IsDerivTowerOn U n f D).
  Proof.
    split.
    - intro hD. exact (fun x _ => fst hD x, fun k x _ hk => snd hD k x hk).
    - intro hD. exact (fun x => fst hD x (hU x), fun k x hk => snd hD k x (hU x) hk).
  Qed.

  (** A tower is one on every subset. *)
  Lemma derivtoweron_of_tower (U : E -> HProp) (n : nat) (f : E -> F)
      (D : forall k : nat, E -> L k) (hD : IsDerivTower nE nF n f D)
    : IsDerivTowerOn U n f D.
  Proof.
    exact (fun x _ => fst hD x, fun k x _ hk => snd hD k x hk).
  Qed.

  (** A tower on [U] is one on every part of [U]. *)
  Lemma derivtoweron_subset (U U' : E -> HProp) (hU : forall x, U' x -> U x) (n : nat)
      (f : E -> F) (D : forall k : nat, E -> L k) (hD : IsDerivTowerOn U n f D)
    : IsDerivTowerOn U' n f D.
  Proof.
    exact (fun x hx => fst hD x (hU x hx), fun k x hx hk => snd hD k x (hU x hx) hk).
  Qed.

  (** A tower of [f] on [U] is one of every map that agrees with [f] on
      [U]. *)
  Lemma derivtoweron_ext (U : E -> HProp) (n : nat) (f g : E -> F)
      (p : forall x, U x -> f x = g x) (D : forall k : nat, E -> L k)
      (hD : IsDerivTowerOn U n f D)
    : IsDerivTowerOn U n g D.
  Proof.
    exact (fun x hx => fst hD x hx @ p x hx, snd hD).
  Qed.

  (** A tower of order [n] on [U] is one of every lower order. *)
  Lemma derivtoweron_le (U : E -> HProp) (n m : nat) (hm : (m <= n)%nat) (f : E -> F)
      (D : forall k : nat, E -> L k) (hD : IsDerivTowerOn U n f D)
    : IsDerivTowerOn U m f D.
  Proof.
    exact (fst hD, fun k x hx hk => snd hD k x hx (leq_trans hk hm)).
  Qed.

  (** At a point of [U], below a positive order, [D 1 x] is the
      derivative of [y ↦ D 0 y] at [x]. *)
  Lemma derivtoweron_one (U : E -> HProp) (n : nat) (f : E -> F)
      (D : forall k : nat, E -> L k) (hD : IsDerivTowerOn U (S n) f D) (x : E) (hx : U x)
    : HasFDerivAt nE nF (fun y => bml0_eval nE nF (D 0%nat y)) x (fun v => D 1%nat x (fun _ => v)).
  Proof.
    pose proof (fderiv_bml_apply nE nF (D 0%nat) x _ (snd hD 0%nat x hx (leq_succ (leq_zero_l n)))
                  fin_zero_vec) as d.
    refine (fderiv_ext _ _ _ _ _ _ _ (fun _ => idpath) (fun v => _) d).
    change (D 1%nat x (fin_snoc fin_zero_vec v) = D 1%nat x (fun _ => v)).
    apply ap. apply path_forall. intros [[] | []]. reflexivity.
  Qed.
End TowerOn.

(** * 2. Composites *)

Section Compose.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {E F G : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{Plus G, Zero G, Neg G, Scalar R G} (nE : E -> R) (nF : F -> R) (nG : G -> R)
    {hE : IsNormedModule E Rabs nE} {hF : IsNormedModule F Rabs nF}
    {hG : IsNormedModule G Rabs nG}.
  Context (U : E -> HProp) (V : F -> HProp) (f : E -> F) (g : F -> G)
    (Df : forall k : nat, E -> BoundedMultilinear R nE nF k)
    (Dg : forall k : nat, F -> BoundedMultilinear R nF nG k)
    (hUV : forall x, U x -> V (f x)).

  (** Faà di Bruno's sums, with [x ↦ D 0 x] for [f]. *)
  Local Notation fdb := (fdb_bml nE nF nG (fun y => bml0_eval nE nF (Df 0%nat y)) Df Dg).

  (** Towers of order [N] of [f] on [U] and of [g] on [V] give one of
      [g ∘ f] on [U]. *)
  Theorem derivtoweron_compose (N : nat)
      (hDf : IsDerivTowerOn nE nF U N f Df) (hDg : IsDerivTowerOn nF nG V N g Dg)
    : IsDerivTowerOn nE nG U N (fun x => g (f x)) fdb.
  Proof.
    split.
    - intros x hx. refine (fdb_bml_zero nE nF nG _ Df Dg x @ _).
      rewrite (fst hDf x hx). exact (fst hDg (f x) (hUV x hx)).
    - intros k x hx hk.
      destruct N as [| N]; [destruct (not_lt_zero_r _ hk) |].
      refine (fdb_bml_fderiv_at nE nF nG _ Df Dg N.+1 x
                (derivtoweron_one nE nF U N f Df hDf x hx)
                (fun i hi => snd hDf i x hx hi) (fun i hi => _) k hk).
      refine (transport (fun y => HasFDerivAt nF (bml_norm nF nG) (Dg i) y
                                    (bml_curry Rabs nF nG (Dg (S i) y)))
                (fst hDf x hx)^ _).
      exact (snd hDg i (f x) (hUV x hx) hi).
  Qed.

  (** Smooth towers of [f] on [U] and of [g] on [V] give one of [g ∘ f]
      on [U]. *)
  Corollary smoothtoweron_compose
      (hDf : IsSmoothTowerOn nE nF U f Df) (hDg : IsSmoothTowerOn nF nG V g Dg)
    : IsSmoothTowerOn nE nG U (fun x => g (f x)) fdb.
  Proof.
    intro N. exact (derivtoweron_compose N (hDf N) (hDg N)).
  Qed.
End Compose.

(** * 3. Examples *)

(** A constant has a smooth tower on every subset of [R]. *)
Example smoothtoweron_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (U : R -> HProp) (c : R)
  : IsSmoothTowerOn Rabs Rabs U (fun _ => c) (derivtower_const Rabs Rabs c)
  := fun n => derivtoweron_of_tower Rabs Rabs U n _ _ (isderivtower_const Rabs Rabs n c).

(** At order [0] a tower on [U] asks only [D 0 x = f x] on [U]: the
    constants [f x] at each [x] are one, by computation. *)
Example derivtoweron_order_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (U : R -> HProp) (f : R -> R)
  : IsDerivTowerOn Rabs Rabs U 0%nat f (fun k x => derivtower_const Rabs Rabs (f x) k x)
  := (fun _ _ => idpath, fun k x _ hk => Empty_rec (not_lt_zero_r _ hk)).
