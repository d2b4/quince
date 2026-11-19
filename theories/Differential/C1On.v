(** [C¹] maps on an open set [U] of [Rⁿ], in their two forms. Differential/CkOn's
    [IsCkMapOn U 1 g] asks for continuous first partials of each coordinate,
    under a truncated existential; Differential/C1Diffeo's [IsC1DiffeoOn]
    asks for a derivative [matrix_apply (Dg x)] at each [x] in [U] whose
    matrix has continuous rows. They agree. A derivative gives the partials
    [∂ⱼ gᵢ = Dg x i j] (Analysis/DirectionalDerivative's [deriv_partial]),
    so [IsCkMapOn U 1 g] ([isckmapon_of_deriv]); conversely, under
    [ExcludedMiddle], the first partials of a [C¹] map, chosen for every
    coordinate at once, are the matrix of a derivative there
    (Analysis/OpenSubsets's [deriv_of_partials_on]), so such a [Dg] merely
    exists ([deriv_of_isckmapon]). For a diffeomorphism: [IsC1DiffeoOn]
    makes [g] and [h] [C¹] on [U] and [V] ([isc1diffeoon_isckmapon]), and
    two maps inverse to each other between open sets, each [C¹] there by
    CkOn's closure lemmas, merely carry Jacobians making them a
    [IsC1DiffeoOn] ([isc1diffeoon_of_isckmapon]). Example: the identity of
    [Rⁿ] is [C¹].

    Original. The two forms are Lebl's, *Basic Analysis II*, version 6.3,
    Definition 8.6.1 (p. 60), as cited in Differential/CkOn, and the
    hypothesis of Sjamaar's, *Manifolds and Differential Forms*, revised
    edition (2017), Theorem B.9 (p. 151), the change of variables formula,
    as cited in Differential/C1Diffeo. Their agreement is Lebl's
    Proposition 8.4.6 (p. 48) with the derivative continuous row by row,
    where Lebl asks [f'] continuous into [L(Rⁿ, Rᵐ)].

    Contents:
    1. A derivative with continuous rows is [C¹]
    2. A [C¹] map has such a derivative
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import FiniteTypes FiniteDecidable.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FrechetDerivative DirectionalDerivative OpenVec
  ContinuityVec PartialIncrement OpenSubsets.
From Quince.Differential Require Import CkOn C1Diffeo.

Local Open Scope hierarchy_scope.

Section C1On.

  (** * 1. A derivative with continuous rows is [C¹] *)

  (** The [(i, j)] entry of a derivative's matrix is the [j]th partial of
      the [i]th coordinate. *)
  Lemma rpartial_of_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (g : fvec (R := R) n -> fvec (R := R) m)
    (A : matrix (R := R) m n) (x : fvec (R := R) n) (hd : HasDerivativeAt g x (matrix_apply A))
    (i : Fin m) (j : Fin n)
    : rpartial (fun z => g z i) x j (A i j).
  Proof.
    refine (transport (fun l => rpartial (fun z => g z i) x j l) _
              (deriv_partial g x _ hd j i)).
    exact (ap (fun B => B i j) (matrix_apply_of_hom A)).
  Qed.

  Theorem isckmapon_of_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (g : fvec (R := R) n -> fvec (R := R) m) (Dg : fvec (R := R) n -> matrix (R := R) m n)
    (hd : forall x, U x -> HasDerivativeAt g x (matrix_apply (Dg x)))
    (hc : forall x, U x -> forall i, continuous_at_vec (fun z => Dg z i) x)
    : IsCkMapOn U 1 g.
  Proof.
    intro i. apply (isckon_of_partials U oU 0 _ (fun j z => Dg z i j)).
    - intros y u j. exact (rpartial_of_deriv g (Dg y) y (hd y u) i j).
    - intros y u. exact (hc y u i).
    - intro j. exact (isckon_zero U _).
  Qed.

  (** A diffeomorphism and its inverse are [C¹]. *)
  Corollary isc1diffeoon_isckmapon `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U V : fvec (R := R) n -> HProp)
    (g h : fvec (R := R) n -> fvec n) (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
    `{!IsC1DiffeoOn U V g h Dg Dh}
    : prod (IsCkMapOn U 1 g) (IsCkMapOn V 1 h).
  Proof.
    split.
    - exact (isckmapon_of_deriv U diffeo_open_dom g Dg diffeo_deriv_g diffeo_cont_g).
    - exact (isckmapon_of_deriv V diffeo_open_cod h Dh diffeo_deriv_h diffeo_cont_h).
  Qed.

End C1On.

(** * 2. A [C¹] map has such a derivative *)

Section C1OnLEM.

  Theorem deriv_of_isckmapon `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (K : nat) (g : fvec (R := R) n -> fvec (R := R) m) (hg : IsCkMapOn U (S K) g)
    : merely {Dg : fvec (R := R) n -> matrix (R := R) m n
              & prod (forall x, U x -> HasDerivativeAt g x (matrix_apply (Dg x)))
                     (forall x, U x -> forall i, continuous_at_vec (fun z => Dg z i) x)}.
  Proof.
    pose proof (finite_choice _ (fun _ => tt) (fun i => partials_of_isckon U oU K _ (hg i)))
      as hD.
    strip_truncations.
    apply tr. exists (fun z i j => (hD i).1 j z). split.
    - exact (deriv_of_partials_on U oU g (fun z i j => (hD i).1 j z)
               (fun y u i j => fst (hD i).2 y u j) (fun y u i => snd (hD i).2 y u)).
    - intros x u i. exact (snd (hD i).2 x u).
  Qed.

  (** Two [C¹] maps inverse to each other between open sets merely
      carry Jacobians making them a [C¹] diffeomorphism. *)
  Theorem isc1diffeoon_of_isckmapon `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U V : fvec (R := R) n -> HProp)
    (oU : IsOpenVec U) (oV : IsOpenVec V) (g h : fvec (R := R) n -> fvec n)
    (gUV : MapsInto U V g) (hVU : MapsInto V U h)
    (hg : forall x, U x -> h (g x) = x) (gh : forall y, V y -> g (h y) = y)
    (cg : IsCkMapOn U 1 g) (ch : IsCkMapOn V 1 h)
    : merely {Dg : fvec (R := R) n -> matrix (R := R) n n
              & {Dh : fvec (R := R) n -> matrix (R := R) n n & IsC1DiffeoOn U V g h Dg Dh}}.
  Proof.
    pose proof (deriv_of_isckmapon U oU 0 g cg) as dg.
    pose proof (deriv_of_isckmapon V oV 0 h ch) as dh.
    strip_truncations. destruct dg as [Dg [dg cDg]], dh as [Dh [dh cDh]].
    exact (tr (Dg; (Dh; Build_IsC1DiffeoOn _ _ U V g h Dg Dh oU oV gUV hVU hg gh dg dh cDg cDh))).
  Qed.

End C1OnLEM.

(** * 3. Examples *)

Example isckmapon_idmap `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (n : nat)
  : IsCkMapOn (fun _ : fvec (R := R) n => Build_HProp Unit) 1 idmap
  := fst (isc1diffeoon_isckmapon _ _ _ _ _ _ (IsC1DiffeoOn0 := isc1diffeoon_idmap n)).
