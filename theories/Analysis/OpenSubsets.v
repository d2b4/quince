(** Calculus on an open subset [U] of [Rⁿ], first part: open sets and
    the chain rule on them. Maps stay total on [Rⁿ], and an open set
    [U] ([Analysis/OpenVec]'s [IsOpenVec]) says where a hypothesis
    holds; derivatives are passed as data beside the map. The meet of
    two open sets is open, and so is [U ⊓ f⁻¹ V] for [V] open and [f]
    continuous at each point of [U]. A derivative looks only near its
    point: maps equal on a ball have the same derivatives there. A map
    whose partials exist and are continuous on [U] has the matrix of
    those partials as its derivative at each point of [U] (Lebl's
    Proposition 8.4.6, the direction from partials; for a map into [R],
    its gradient), so is continuous there, and the partials
    of [g ∘ f], for [f] mapping [U] into an open [V], [f] and [g] with
    continuous partials on [U] and [V], are
    [∂ⱼ(g ∘ f) = Σₗ (∂ₗ g ∘ f) ∂ⱼ fₗ]: Lebl's Theorem 8.3.7 asks only
    that [f] be differentiable at [p] and [g] at [f p], and concludes
    that [g ∘ f] is differentiable at [p] with [(g ∘ f)' (p) =
    g' (f p) f' (p)]; here the hypotheses are [C¹] on open sets and the
    conclusion is the partials only. Example: [MapsInto] unfolds to its statement.

    Original, following Lebl, *Basic Analysis II*, version 6.3,
    Theorem 8.3.7 (p. 38) and Proposition 8.4.6 (p. 48), for the
    statements; the proofs are [ContinuousPartials]' and
    [VecChainRule]'s applied on a ball inside [U].

    Contents:
    1. Open sets: meets and preimages
    2. The derivative is local
    3. Continuous partials on an open set
    4. The chain rule for partials on open sets

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order MinMax.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FrechetDerivative VecChainRule
  DirectionalDerivative Gradient PartialIncrement ContinuousPartials OpenVec.

Local Open Scope hierarchy_scope.

(** [f] sends the points of [U] into [V]. *)
Definition MapsInto {n m : nat} (U : fvec (R := R) n -> HProp) (V : fvec (R := R) m -> HProp)
  (f : fvec (R := R) n -> fvec (R := R) m) : Type
  := forall x, U x -> V (f x).

Example mapsinto_at {n m : nat} (U : fvec (R := R) n -> HProp) (V : fvec (R := R) m -> HProp)
  (f : fvec (R := R) n -> fvec (R := R) m)
  : MapsInto U V f = forall x, U x -> V (f x)
  := idpath.

(** * 1. Open sets: meets and preimages *)

(** The meet of two open sets is open: the smaller radius serves. *)
Lemma isopenvec_meet `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U V : fvec (R := R) n -> HProp)
  (oU : IsOpenVec U) (oV : IsOpenVec V) : IsOpenVec (U ⊓ V).
Proof.
  intros y [u v].
  pose proof (oU y u) as hu; pose proof (oV y v) as hv.
  strip_truncations.
  destruct hu as [r [pr hr]], hv as [s [ps hs]].
  apply tr; exists (Rmin r s); split.
  - exact (Rmin_pos _ _ pr ps).
  - intros k hk. split.
    + exact (hr k (Rlt_le_trans _ _ _ hk (Rmin_l r s))).
    + exact (hs k (Rlt_le_trans _ _ _ hk (Rmin_r r s))).
Qed.

Section OpenSubsets.

  (** [U ⊓ f⁻¹ V] is open when [U] and [V] are and [f] is continuous at
      each point of [U]: continuity at [y] for the radius of [V] at
      [f y] gives the radius. *)
  Lemma isopenvec_preimage `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp)
    (V : fvec (R := R) m -> HProp) (f : fvec (R := R) n -> fvec (R := R) m)
    (oU : IsOpenVec U) (oV : IsOpenVec V) (hc : forall x, U x -> continuous_at_vec f x)
    : IsOpenVec (U ⊓ preimage f V).
  Proof.
    intros y [u v].
    pose proof (oU y u) as hu; pose proof (oV (f y) v) as hv.
    strip_truncations.
    destruct hu as [r [pr hr]], hv as [s [ps hs]].
    pose proof (hc y u s ps) as hd. strip_truncations.
    destruct hd as [d [pd hd]].
    apply tr; exists (Rmin r d); split.
    - exact (Rmin_pos _ _ pr pd).
    - intros k hk. split.
      + exact (hr k (Rlt_le_trans _ _ _ hk (Rmin_l r d))).
      + assert (e : f y + (f (y + k) - f y) = f (y + k)).
        { apply path_forall; intro i.
          change (f y i + (f (y + k) i - f y i) = f (y + k) i :> R). cring_paths. }
        change (V (f (y + k))). rewrite <- e.
        exact (hs _ (hd k (Rlt_le_trans _ _ _ hk (Rmin_r r d)))).
  Qed.

  (** * 2. The derivative is local *)

  (** Maps equal on a ball [dot k k < r] around [x] have the same
      derivatives at [x]: the remainders agree for [dot h h < r]. *)
  Lemma hasderivativeat_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (f g : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (L : fvec n -> fvec m) (r : R) (pr : 0 < r)
    (h : forall k, dot k k < r -> f (x + k) = g (x + k))
    : HasDerivativeAt f x L -> HasDerivativeAt g x L.
  Proof.
    intros [hL hf]. split; [exact hL|].
    assert (e0 : f x = g x).
    { assert (z : x + 0 = x)
        by (apply path_forall; intro i; change (x i + 0 = x i :> R); cring_paths).
      rewrite <- z. apply h. rewrite (dot_zero_l 0). exact pr. }
    intros eps pe. pose proof (hf eps pe) as hd. strip_truncations.
    destruct hd as [d [pd hd]].
    apply tr; exists (Rmin d r); split.
    - exact (Rmin_pos _ _ pd pr).
    - intros k hk.
      assert (e : remainder g x L k = remainder f x L k).
      { unfold remainder. rewrite e0, (h k (Rlt_le_trans _ _ _ hk (Rmin_r d r))).
        reflexivity. }
      rewrite e. exact (hd k (Rlt_le_trans _ _ _ hk (Rmin_l d r))).
  Qed.

End OpenSubsets.

Section PartialsOn.

  (** * 3. Continuous partials on an open set *)

  (** Partials that exist and are continuous on an open [U] form the
      derivative at each point of [U]: [continuous_partials_deriv] on a
      ball inside [U]. *)
  Theorem deriv_of_partials_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f : fvec (R := R) n -> fvec (R := R) m) (D : fvec n -> matrix (R := R) m n)
    (hD : forall y, U y -> forall i j, rpartial (fun z => f z i) y j (D y i j))
    (hc : forall y, U y -> forall i, continuous_at_vec (fun z => D z i) y)
    : forall x, U x -> HasDerivativeAt f x (matrix_apply (D x)).
  Proof.
    intros x u. split; [exact (ismodulehom_matrix_apply (D x))|].
    intros eps pe. pose proof (oU x u) as hr. strip_truncations.
    destruct hr as [r [pr hr]].
    exact (snd (continuous_partials_deriv f x D r pr
                  (fun k hk => hD (x + k) (hr k hk)) (hc x u)) eps pe).
  Qed.

  (** So such a map is continuous at each point of [U]. *)
  Lemma continuous_of_partials_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp)
    (oU : IsOpenVec U) (f : fvec (R := R) n -> fvec (R := R) m)
    (D : fvec n -> matrix (R := R) m n)
    (hD : forall y, U y -> forall i j, rpartial (fun z => f z i) y j (D y i j))
    (hc : forall y, U y -> forall i, continuous_at_vec (fun z => D z i) y)
    : forall x, U x -> continuous_at_vec f x.
  Proof.
    intros x u. exact (deriv_continuous f x _ (deriv_of_partials_on U oU f D hD hc x u)).
  Qed.

  (** The same for a map into [R]: its vector of partials is its
      gradient at each point of [U]. *)
  Lemma grad_of_partials_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (g : fvec (R := R) n -> R) (D : fvec n -> fvec (R := R) n)
    (hD : forall y, U y -> forall j, rpartial g y j (D y j))
    (hc : forall y, U y -> continuous_at_vec D y)
    : forall x, U x -> HasGradientAt g x (D x).
  Proof.
    intros x u. split; [exact (ismodulehom_grad_map (D x))|].
    intros eps pe. pose proof (oU x u) as hr. strip_truncations.
    destruct hr as [r [pr hr]].
    exact (snd (continuous_partials_gradient g x D r pr
                  (fun k hk => hD (x + k) (hr k hk)) (hc x u)) eps pe).
  Qed.

  (** * 4. The chain rule for partials on open sets *)

  (** For [f] with continuous partials [Df] on [U], mapping [U] into
      [V], and [g] with continuous partials [Dg] on [V],
      [∂ⱼ(g ∘ f) x = Σₗ Dg (f x) l · Df x l j] at each [x] in [U]. *)
  Lemma rpartial_compose_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
    (f : fvec (R := R) n -> fvec (R := R) m) (g : fvec (R := R) m -> R)
    (hfU : MapsInto U V f) (Df : fvec n -> matrix (R := R) m n) (Dg : fvec m -> fvec (R := R) m)
    (hDf : forall y, U y -> forall i j, rpartial (fun z => f z i) y j (Df y i j))
    (hcf : forall y, U y -> forall i, continuous_at_vec (fun z => Df z i) y)
    (hDg : forall y, V y -> forall l, rpartial g y l (Dg y l))
    (hcg : forall y, V y -> continuous_at_vec Dg y)
    (x : fvec n) (u : U x) (j : Fin n)
    : rpartial (fun z => g (f z)) x j (sum_fin m (fun l => Dg (f x) l * Df x l j)).
  Proof.
    pose proof (deriv_of_partials_on U oU f Df hDf hcf x u) as hf.
    pose proof (grad_of_partials_on V oV g Dg hDg hcg (f x) (hfU x u)) as hg.
    pose proof (deriv_partial _ x _ (deriv_compose f (as_vec1 g) x _ _ hf hg) j fin_last)
      as hp.
    rewrite matrix_of_hom_at in hp.
    rewrite rpartial_at.
    refine (transport (fun l => partial _ x j fin_last l) _ hp).
    change (dot (Dg (f x)) (matrix_apply (Df x) (fbasis n j))
            = sum_fin m (fun l => Dg (f x) l * Df x l j)).
    unfold dot. apply ap. apply path_forall; intro l. apply ap.
    exact (dot_fbasis_r (Df x l) j).
  Qed.

End PartialsOn.
