(** The exterior derivative of a differential form on [R]ⁿ, and
    [d ∘ d = 0]. For a [k]-form [w] with first partials [D j] along the
    coordinates, [d w = Σⱼ dxⱼ ∧ D j], a [k + 1]-form, the [k + 1]
    places of the wedge read in order as [k.+1]. The partials of a
    [k]-form on an open set [U] are again [k]-forms on [U]: their values
    are limits of multilinear alternating maps, and a limit is fixed by
    the map on a ball inside [U]. So [d w] is a form on [U]. [d] is
    linear in the family [D], so the partials of [d w] along a word [u]
    are [d] of the family [j ↦ P (u ++ [j])], and [d w] is of class
    [C^K] when [w] is of class [C^(K+1)]. Twice: [d (d w)] is the sum
    over [l] and [j] of [(dx_l ∧ dx_j) ∧ P [l, j]], by associativity;
    exchanging [l] and [j] negates [dx_l ∧ dx_j] (graded commutativity)
    and keeps [P [l, j]] (the symmetry of second partials on [U]), so
    the sum is its own negative.

    Original, over [Differential/Forms], [FormPartials],
    [Tensor/WedgeLinear] and [IteratedPartialsOpen].
    Sjamaar, *Manifolds and Differential Forms*, revised edition (2017),
    section 2.2, p. 20: [d α = Σ_I d f_I dx_I] with
    [d f = Σᵢ (∂f/∂xᵢ) dxᵢ], which is [Σᵢ dxᵢ ∧ ∂α/∂xᵢ];
    Proposition 2.5(i), p. 21, linearity; Proposition 2.6, p. 22,
    [d (d α) = 0], read in the rendered pages.

    Contents:
    1. The exterior derivative
    2. The partials of [d w]
    3. [d ∘ d = 0]
    4. Examples

    Layer: Differential.
    Dependencies: Forms, FormPartials; Tensor WedgeLinear, Wedge, WedgeComm,
    WedgeAssoc, IteratedPartialsOpen, Multilinear, Alternating; Analysis
    Derivatives, FrechetDerivative, OpenVec, PartialIncrement,
    LineDerivative, ContinuityVec, TaylorPoly; LinearAlgebra PermSum;
    Algebra Module, FreeModule, Sign; Combinatorics ListSum, FiniteTypes,
    FiniteSum, FiniteSumRing; Numbers Linarith; Reals Axioms, Ring, Pow;
    Hierarchy List, ListSnoc, FinSets, Operations, Notations, Orders,
    Monoid, Ring, Update; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListSnoc FinSets Operations Notations Orders
  Monoid Ring Update.
From Quince.Reals Require Import Axioms Ring Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule SymmetricGroup Sign.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import Derivatives FrechetDerivative OpenVec PartialIncrement
  LineDerivative ContinuityVec TaylorPoly.
From Quince.Tensor Require Import Multilinear Alternating IteratedPartialsOpen Wedge
  WedgeComm WedgeAssoc WedgeLinear.
From Quince.Differential Require Import Forms FormPartials.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** Sums of reals use the ring's commutative monoid, as in [Tensor/Wedge]. *)
#[local] Hint Extern 0 (@IsCommutativeMonoid R _ _) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** * 1. The exterior derivative *)

Section ExtDeriv.

  Context `{Funext}.

  (** [d w = Σⱼ dxⱼ ∧ D j], for [D j] the partial of [w] along [j]. *)
  Definition ext_deriv {n k : nat} (D : Fin n -> form n k) : form n k.+1
    := fun x v => sum_fin n (fun j => wedge (dx j) (D j) x
                                        (fun i => v (transport Fin (nat_add_comm k 1) i))).

  (** [d] of a family of forms on [U] is a form on [U]. *)
  Lemma isformon_ext_deriv {n k : nat} (U : fvec (R := R) n -> HProp)
    (D : Fin n -> form n k) (hD : forall j, IsFormOn U (D j))
    : IsFormOn U (ext_deriv D).
  Proof.
    intros x u.
    pose (hW := fun j => isformon_wedge U (dx j) (D j) (isformon_dx U j) (hD j) x u).
    split.
    - exact (ismultilinear_sum_fin
               (fun j v => wedge (dx j) (D j) x (fun i => v (transport Fin (nat_add_comm k 1) i)))
               (fun j => ismultilinear_transport (nat_add_comm k 1) _
                           (IsMultilinear0 := fst (hW j)))).
    - exact (isalternating_sum_fin
               (fun j v => wedge (dx j) (D j) x (fun i => v (transport Fin (nat_add_comm k 1) i)))
               (fun j => isalternating_transport (nat_add_comm k 1) _
                           (IsAlternating0 := snd (hW j)))).
  Qed.

  (** [d w] at [x] reads [D] only at [x]. *)
  Lemma ext_deriv_at {n k : nat} (D D' : Fin n -> form n k) (x : fvec (R := R) n)
    (h : forall j, D j x = D' j x)
    : ext_deriv D x = ext_deriv D' x.
  Proof.
    apply path_forall. intro v. unfold ext_deriv, wedge.
    apply sum_fin_ext. intro j. rewrite (h j). reflexivity.
  Qed.

  (** [d] is linear in [D], so it carries partials of [D] to partials. *)
  Lemma rpartial_ext_deriv {n k : nat} (D D' : Fin n -> form n k) (y : fvec (R := R) n)
    (i : Fin n) (v : Fin k.+1 -> fvec (R := R) n)
    (h : forall j u, rpartial (fun z => D j z u) y i (D' j y u))
    : rpartial (fun z => ext_deriv D z v) y i (ext_deriv D' y v).
  Proof.
    unfold rpartial, ext_deriv, wedge, wedge_alt.
    refine (derivable_pt_lim_sum_fin n (fun j t => _) _ 0 _). intro j.
    refine (derivable_pt_lim_scal _ _ 0 _ _).
    refine (derivable_pt_lim_fsum (fun s t => _) _ 0 _). intro s.
    refine (derivable_pt_lim_scal _ _ 0 _ _). refine (derivable_pt_lim_scal _ _ 0 _ _).
    exact (h j _).
  Qed.

  Lemma continuous_at_vec_ext_deriv {n k m : nat} (D : Fin m -> Fin n -> form n k)
    (y : fvec (R := R) n) (v : Fin k.+1 -> fvec (R := R) n)
    (h : forall j u, continuous_at_vec (fun z i => D i j z u) y)
    : continuous_at_vec (fun z i => ext_deriv (D i) z v) y.
  Proof.
    unfold ext_deriv, wedge, wedge_alt.
    refine (continuous_at_vec_sum (fun j z i => _) y _). intro j.
    refine (continuous_at_vec_scale (fun _ => _) (fun z i => fsum _) y
              (continuous_at_vec_const _ y) _).
    refine (continuous_at_vec_fsum (fun s z i => _) y _). intro s.
    refine (continuous_at_vec_scale (fun _ => _) _ y (continuous_at_vec_const _ y) _).
    refine (continuous_at_vec_scale (fun _ => _) _ y (continuous_at_vec_const _ y) _).
    exact (h j _).
  Qed.

  (** [d w] of a form [w] of class [C¹] on [U] is a form on [U]. *)
  Corollary isformon_ext_deriv_partials {n k : nat} (U : fvec (R := R) n -> HProp)
    (oU : IsOpenVec U) (w : form n k) (P : list (Fin n) -> form n k) (hw : IsFormOn U w)
    (hP : IsFormPartialsOn U 1 w P)
    : IsFormOn U (ext_deriv (fun j => P [j])).
  Proof.
    exact (isformon_ext_deriv U _ (fun j => isformon_partials U oU 1 w P hw hP [j] (leq_refl _))).
  Qed.

  (** * 2. The partials of [d w] *)

  (** The partials of [d w] along [u] are [d] of [j ↦ P (u ++ [j])]. *)
  Theorem ext_deriv_partials {n k : nat} (U : fvec (R := R) n -> HProp) (K : nat)
    (w : form n k) (P : list (Fin n) -> form n k) (hP : IsFormPartialsOn U (S K) w P)
    : IsFormPartialsOn U K (ext_deriv (fun j => P [j]))
        (fun u => ext_deriv (fun j => P (u ++ [j]))).
  Proof.
    intro v. split; [split |].
    - intros y _. reflexivity.
    - intros u hu y uy i. apply rpartial_ext_deriv. intros j v'.
      refine (snd (fst (hP v')) (u ++ [j]) _ y uy i).
      rewrite length_snoc. exact (leq_succ hu).
    - intros u hu y uy.
      refine (continuous_at_vec_ext_deriv (fun i j => P (i :: u ++ [j])) y v _).
      intros j v'. refine (snd (hP v') (u ++ [j]) _ y uy).
      rewrite length_snoc. exact (leq_succ hu).
  Qed.

End ExtDeriv.

(** * 3. [d ∘ d = 0] *)

Section ExtDerivExtDeriv.

  Context `{ExcludedMiddle} `{Funext}.

  (** [dx_l ∧ dx_j = - dx_j ∧ dx_l]. *)
  Lemma wedge_alt_dx_anti {n : nat} (l j : Fin n) (u : Fin (1 + 1)%nat -> fvec (R := R) n)
    : wedge_alt (fun a : Fin 1 -> fvec (R := R) n => a fin_zero l)
        (fun b : Fin 1 -> fvec (R := R) n => b fin_zero j) u
      = - wedge_alt (fun a : Fin 1 -> fvec (R := R) n => a fin_zero j)
            (fun b : Fin 1 -> fvec (R := R) n => b fin_zero l) u.
  Proof.
    pose proof (wedge_alt_comm (fun a : Fin 1 -> fvec (R := R) n => a fin_zero j)
                  (fun b : Fin 1 -> fvec (R := R) n => b fin_zero l) u) as e.
    assert (q : (fun i => u (transport Fin (nat_add_comm 1 1) i)) = u)
      by (apply path_forall; intro i; exact (ap u (transport_fin_path _ idpath i))).
    rewrite q in e. rewrite e. cbn. ring_paths.
  Qed.

  (** Sjamaar's Proposition 2.6 at a point of [U], for the second
      partials [P [l, j]] of a form of class [C²]. *)
  Theorem ext_deriv_ext_deriv {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (w : form n k) (P : list (Fin n) -> form n k) (hP : IsFormPartialsOn U 2 w P)
    (y : fvec (R := R) n) (uy : U y)
    : ext_deriv (fun l => ext_deriv (fun j => P [l, j])) y = fun _ => 0.
  Proof.
    apply path_forall. intro v.
    assert (sym : forall l j, P [l, j] y = P [j, l] y).
    { intros l j. apply path_forall. intro u.
      exact (partials_swap_on U oU 2 (fun z => w z u) (fun q z => P q z u) (fst (hP u))
               (snd (hP u)) nil l j nil (leq_refl _) y uy). }
    set (dxa := fun (j : Fin n) (a : Fin 1 -> fvec (R := R) n) => a fin_zero j).
    set (v' := fun i : Fin (k + (1 + 1))%nat => v (transport Fin (nat_add_comm k 2) i)).
    set (G := fun l j => wedge_alt (wedge_alt (dxa l) (dxa j)) (P [l, j] y) v').
    transitivity (sum_fin n (fun l => sum_fin n (fun j => G l j))).
    { unfold ext_deriv at 1. apply sum_fin_ext. intro l. unfold wedge at 1.
      change (ext_deriv (fun j => P [l, j]) y)
        with (fun u => sum_fin n (fun j => wedge_alt (dxa j) (P [l, j] y)
                                            (fun i => u (transport Fin (nat_add_comm k 1) i)))).
      rewrite wedge_alt_sum_r. apply sum_fin_ext. intro j.
      rewrite (wedge_alt_transport_r (nat_add_comm k 1) (dxa l) (wedge_alt (dxa j) (P [l, j] y))).
      unfold G. rewrite <- (wedge_alt_assoc (dxa l) (dxa j) (P [l, j] y) v').
      apply ap. apply path_forall. intro i. unfold v'. apply ap.
      apply transport_fin_square. }
    assert (anti : forall l j, G l j = - G j l).
    { intros l j. unfold G. rewrite (sym l j).
      refine (_ @ wedge_alt_neg_l _ _ v').
      apply (ap (fun a => wedge_alt a _ v')). apply path_forall. intro u.
      exact (wedge_alt_dx_anti l j u). }
    set (S := sum_fin n (fun l => sum_fin n (fun j => G l j))).
    assert (e : S = - S).
    { transitivity (sum_fin n (fun l => sum_fin n (fun j => - G j l))).
      - apply sum_fin_ext. intro l. apply sum_fin_ext. intro j. exact (anti l j).
      - rewrite (sum_fin_swap n n (fun l j => - G j l)).
        rewrite <- sum_fin_neg. apply sum_fin_ext. intro j. exact (sum_fin_neg _ _). }
    unfold S in e |- *. linarith.
  Qed.

  (** The same for any family [Q] of first partials of [d w] on [U]. *)
  Corollary ext_deriv_ext_deriv_on {n k : nat} (U : fvec (R := R) n -> HProp)
    (oU : IsOpenVec U) (w : form n k) (P : list (Fin n) -> form n k)
    (hP : IsFormPartialsOn U 2 w P) (Q : list (Fin n) -> form n k.+1)
    (hQ : IsFormPartialsOn U 1 (ext_deriv (fun j => P [j])) Q)
    (y : fvec (R := R) n) (uy : U y)
    : ext_deriv (fun l => Q [l]) y = fun _ => 0.
  Proof.
    refine (_ @ ext_deriv_ext_deriv U oU w P hP y uy).
    apply ext_deriv_at. intro l. apply path_forall. intro v.
    exact (iterated_partials_on_unique U oU 1 _ _ (fun u z => Q u z v)
             (fun u z => ext_deriv (fun j => P (u ++ [j])) z v) (fun _ _ => idpath)
             (fst (hQ v)) (fst (ext_deriv_partials U 1 w P hP v)) [l] (leq_refl _) y uy).
  Qed.

End ExtDerivExtDeriv.

(** * 4. Examples *)

Section Examples.

  Context `{Funext}.

  (** On [0]-forms, [d f = Σⱼ Dⱼ f · dxⱼ]. *)
  Example ext_deriv_zero_form {n : nat} (D : Fin n -> form n 0) (x : fvec (R := R) n)
    (v : Fin 1 -> fvec (R := R) n)
    : ext_deriv D x v = sum_fin n (fun j => v fin_zero j * D j x (fun i => Empty_rec i)).
  Proof.
    unfold ext_deriv, wedge. apply sum_fin_ext. intro j. unfold wedge_alt.
    rewrite (fsum_single _ perm_id).
    2: { intros s ns. destruct (ns (path_perm (fun i => path_contr _ _))). }
    unfold sign_ring. rewrite sign_id, Rfact_S, Rfact_O.
    assert (e : (fun i : Fin 0 => v (transport Fin (nat_add_comm 0 1)
                                     (perm_id (FinArith.equiv_fin_add 0 1 (inl i)))))
                = fun i => Empty_rec i)
      by (apply path_forall; intros []).
    rewrite e. unfold dx. rewrite (path_contr (transport Fin (nat_add_comm 0 1) _) fin_zero).
    assert (f1 : INR 1 * 1 * 1 = 1) by (cbn; ring_paths). rewrite f1.
    pose proof (Rinv_l 1 R1_neq_R0) as e1. rewrite Rmult_1_l in e1. rewrite e1. ring_paths.
  Qed.

End Examples.
