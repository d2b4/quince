(** Weil structures: structure constants for a nilpotent product. Over a
    commutative ring [A], constants [γ : Fin r -> Fin r -> Fin r -> A]
    give a bilinear product [weil_nu γ] on [Aʳ],
    [e_j e_l = Σ_i γ i j l e_i], and the iterated product [weil_nu_prod].
    They are a Weil structure ([IsWeilStructure]) when the product is
    commutative and associative on basis vectors and every product of
    [r + 1] basis vectors is zero; the product is then commutative and
    associative ([weil_nu_comm], [weil_nu_assoc]) and every product of
    [r + 1] vectors is zero ([weil_nu_prod_zero]). A ring homomorphism
    takes a Weil structure to one ([isweilstructure_map]), and the zero
    constants are one for every [r] ([isweilstructure_zero]).

    Original. Kock, Synthetic Differential Geometry, 2nd ed. (2006),
    I.16, pp. 61–62: a Weil algebra structure on [kⁿ] is a [k]-bilinear
    [μ] making [kⁿ] a commutative [k]-algebra with unit [(1, 0, …, 0)]
    whose elements with first coordinate zero form an ideal [I] with
    [Iⁿ = 0]; [μ(e_j, e_k) = Σ_i γ_ijk e_i], and (16.1) in coordinates;
    [Iⁿ = 0] is an equational condition on the [γ_ijk]; (16.2), the
    [n]-fold product is zero on [R ⊗ I]. The differences: Kock's [n] is
    [r + 1] here, and the constants are given on the ideal [I = Aʳ] only,
    since the unit and the ideal fix every constant with an index [1];
    the nilpotency is required of basis vectors and proved for all
    vectors. The route follows docs/hints/09-algebra.md, "Weil algebras".

    Contents:
    1. The product by structure constants
    2. Weil structures and nilpotency
    3. Base change of the constants
    4. The zero constants

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Fin CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import RingHom FreeModule.

Local Open Scope hierarchy_scope.

(** * 1. The product by structure constants *)

Section Nu.
  Context {A : Type} `{IsCommutativeRing A} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A).

  (** [weil_nu gam x y] is [Σ_j Σ_l x j · y l · e_j e_l]. *)
  Definition weil_nu (x y : Fin r -> A) : Fin r -> A
    := fun i => sum_fin r (fun j => sum_fin r (fun l => gam i j l * (x j * y l))).

  Example weil_nu_at (x y : Fin r -> A) (i : Fin r)
    : weil_nu x y i = sum_fin r (fun j => sum_fin r (fun l => gam i j l * (x j * y l)))
    := idpath.

  (** The product of [x 0, …, x m], [m + 1] factors, bracketed to the left. *)
  Fixpoint weil_nu_prod (x : nat -> Fin r -> A) (m : nat) : Fin r -> A
    := match m with
       | O => x O
       | S m => weil_nu (weil_nu_prod x m) (x (S m))
       end.

  Example weil_nu_prod_one (x : nat -> Fin r -> A)
    : weil_nu_prod x 1 = weil_nu (x 0%nat) (x 1%nat) := idpath.

End Nu.

Arguments weil_nu : simpl never.

Section NuLaws.
  Context {A : Type} `{IsCommutativeRing A} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A).

  Local Notation nu := (weil_nu gam).

  Lemma weil_nu_ext (x x' y y' : Fin r -> A) (hx : forall j, x j = x' j)
    (hy : forall l, y l = y' l) (i : Fin r) : nu x y i = nu x' y' i.
  Proof.
    apply sum_fin_ext; intro j. apply sum_fin_ext; intro l. rewrite hx, hy. reflexivity.
  Qed.

  Lemma weil_nu_plus_l (x x' y : Fin r -> A) (i : Fin r)
    : nu (fun j => x j + x' j) y i = nu x y i + nu x' y i.
  Proof.
    unfold weil_nu. rewrite <- sum_fin_plus. apply sum_fin_ext; intro j.
    rewrite <- sum_fin_plus. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  Lemma weil_nu_plus_r (x y y' : Fin r -> A) (i : Fin r)
    : nu x (fun l => y l + y' l) i = nu x y i + nu x y' i.
  Proof.
    unfold weil_nu. rewrite <- sum_fin_plus. apply sum_fin_ext; intro j.
    rewrite <- sum_fin_plus. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  Lemma weil_nu_scal_l (a : A) (x y : Fin r -> A) (i : Fin r)
    : nu (fun j => a * x j) y i = a * nu x y i.
  Proof.
    unfold weil_nu. rewrite sum_fin_mult_l. apply sum_fin_ext; intro j.
    rewrite sum_fin_mult_l. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  Lemma weil_nu_scal_r (a : A) (x y : Fin r -> A) (i : Fin r)
    : nu x (fun l => a * y l) i = a * nu x y i.
  Proof.
    unfold weil_nu. rewrite sum_fin_mult_l. apply sum_fin_ext; intro j.
    rewrite sum_fin_mult_l. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  Lemma weil_nu_zero_l (y : Fin r -> A) (i : Fin r) : nu (fun _ => 0) y i = 0.
  Proof.
    apply sum_fin_vanish; intro j. apply sum_fin_vanish; intro l. cring_paths.
  Qed.

  Lemma weil_nu_zero_r (x : Fin r -> A) (i : Fin r) : nu x (fun _ => 0) i = 0.
  Proof.
    apply sum_fin_vanish; intro j. apply sum_fin_vanish; intro l. cring_paths.
  Qed.

  (** Linearity in a finite combination, in each argument. *)
  Lemma weil_nu_sum_l (n : nat) (c : Fin n -> A) (y : Fin n -> Fin r -> A) (z : Fin r -> A)
    (i : Fin r)
    : nu (fun a => sum_fin n (fun j => c j * y j a)) z i = sum_fin n (fun j => c j * nu (y j) z i).
  Proof.
    induction n as [| n IH].
    - exact (weil_nu_zero_l z i).
    - cbn. rewrite weil_nu_plus_l, weil_nu_scal_l.
      exact (ap (fun t => t + _) (IH (fun j => c (inl j)) (fun j => y (inl j)))).
  Qed.

  Lemma weil_nu_sum_r (n : nat) (c : Fin n -> A) (x : Fin r -> A) (y : Fin n -> Fin r -> A)
    (i : Fin r)
    : nu x (fun a => sum_fin n (fun j => c j * y j a)) i = sum_fin n (fun j => c j * nu x (y j) i).
  Proof.
    induction n as [| n IH].
    - exact (weil_nu_zero_r x i).
    - cbn. rewrite weil_nu_plus_r, weil_nu_scal_r.
      exact (ap (fun t => t + _) (IH (fun j => c (inl j)) (fun j => y (inl j)))).
  Qed.

  (** The product of two basis vectors is a column of constants. *)
  Lemma weil_nu_basis (j l i : Fin r) : nu (fbasis r j) (fbasis r l) i = gam i j l.
  Proof.
    unfold weil_nu. refine (sum_fin_single r _ j _ @ _).
    - intros a q. apply sum_fin_vanish; intro b.
      rewrite fbasis_at, (kronecker_neq _ _ _ q). cring_paths.
    - refine (sum_fin_single r _ l _ @ _).
      + intros b q. rewrite (fbasis_at r b l), (kronecker_neq _ _ _ q). cring_paths.
      + rewrite !fbasis_at, !kronecker_refl. cring_paths.
  Qed.

End NuLaws.

(** * 2. Weil structures and nilpotency *)

(** The product is commutative and associative on basis vectors, and every
    product of [r + 1] basis vectors is zero. *)
Class IsWeilStructure {A : Type} `{IsCommutativeRing A} {r : nat}
  (gam : Fin r -> Fin r -> Fin r -> A) := {
  weil_comm : forall i j l : Fin r, gam i j l = gam i l j ;
  weil_assoc : forall i j l p : Fin r,
    sum_fin r (fun m => gam m j l * gam i m p) = sum_fin r (fun m => gam m l p * gam i j m) ;
  weil_nilpotent : forall (w : nat -> Fin r) (i : Fin r),
    weil_nu_prod gam (fun m => fbasis r (w m)) r i = 0 }.

Arguments weil_comm {A _ _ _ _ _ _ r} gam {_} i j l.
Arguments weil_assoc {A _ _ _ _ _ _ r} gam {_} i j l p.
Arguments weil_nilpotent {A _ _ _ _ _ _ r} gam {_} w i.

Section Nilpotency.
  Context {A : Type} `{IsCommutativeRing A} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A).

  Local Notation nu := (weil_nu gam).

  Lemma weil_nu_comm `{!IsWeilStructure gam} (x y : Fin r -> A) (i : Fin r)
    : nu x y i = nu y x i.
  Proof.
    unfold weil_nu. refine (_ @ (sum_fin_swap r r (fun j l => gam i j l * (y j * x l)))^).
    apply sum_fin_ext; intro j. apply sum_fin_ext; intro l.
    rewrite (weil_comm gam i j l). cring_paths.
  Qed.

  Lemma weil_nu_assoc `{!IsWeilStructure gam} (x y z : Fin r -> A) (i : Fin r)
    : nu (nu x y) z i = nu x (nu y z) i.
  Proof.
    (* Both sides as quadruple sums, then the sum over [m] innermost. *)
    transitivity (sum_fin r (fun m => sum_fin r (fun p => sum_fin r (fun j => sum_fin r
                    (fun l => gam m j l * gam i m p * (x j * y l * z p)))))).
    { unfold weil_nu at 1. apply sum_fin_ext; intro m; apply sum_fin_ext; intro p.
      unfold weil_nu. rewrite sum_fin_mult_r, sum_fin_mult_l. apply sum_fin_ext; intro j.
      rewrite sum_fin_mult_r, sum_fin_mult_l. apply sum_fin_ext; intro l. cring_paths. }
    transitivity (sum_fin r (fun j => sum_fin r (fun m => sum_fin r (fun l => sum_fin r
                    (fun p => gam m l p * gam i j m * (x j * y l * z p)))))).
    2: { unfold weil_nu at 1. apply sum_fin_ext; intro j; apply sum_fin_ext; intro m.
         unfold weil_nu. rewrite sum_fin_mult_l, sum_fin_mult_l. apply sum_fin_ext; intro l.
         rewrite sum_fin_mult_l, sum_fin_mult_l. apply sum_fin_ext; intro p. cring_paths. }
    assert (reorder : forall F : Fin r -> Fin r -> Fin r -> Fin r -> A,
      sum_fin r (fun j => sum_fin r (fun m => sum_fin r (fun l => sum_fin r (fun p => F j m l p))))
      = sum_fin r (fun j => sum_fin r (fun l => sum_fin r (fun p => sum_fin r (fun m => F j m l p))))).
    { intro F. apply sum_fin_ext; intro j. refine (sum_fin_swap r r _ @ _).
      apply sum_fin_ext; intro l. apply sum_fin_swap. }
    refine (_ @ (reorder _)^).
    refine (sum_fin_ext _ _ _ (fun m => sum_fin_swap r r _
              @ sum_fin_ext _ _ _ (fun j => sum_fin_swap r r _)) @ _).
    refine (sum_fin_swap r r _ @ reorder _ @ _).
    apply sum_fin_ext; intro j; apply sum_fin_ext; intro l; apply sum_fin_ext; intro p.
    rewrite <- !sum_fin_mult_r. apply (ap (fun t => t * _)). exact (weil_assoc gam i j l p).
  Qed.

  Lemma weil_nu_prod_ext (x y : nat -> Fin r -> A) (m : nat)
    (h : forall k, (k <= m)%nat -> forall i, x k i = y k i) (i : Fin r)
    : weil_nu_prod gam x m i = weil_nu_prod gam y m i.
  Proof.
    revert i h. induction m as [| m IH]; intros i h.
    - exact (h 0%nat (leq_refl 0) i).
    - cbn. apply weil_nu_ext.
      + intro j. apply IH. intros k hk. exact (h k (leq_succ_r hk)).
      + intro l. exact (h _ (leq_refl _) l).
  Qed.

  (** Linearity of an iterated product in its factor [n], from the [n]th
      product on. *)
  Lemma weil_nu_prod_slot (n : nat) (x : nat -> Fin r -> A) (c : Fin r -> A)
    (y : Fin r -> nat -> Fin r -> A) (hy : forall j k, k <> n -> forall i, y j k i = x k i)
    (hx : forall i, x n i = sum_fin r (fun j => c j * y j n i))
    (m : nat) (hm : (n <= m)%nat) (i : Fin r)
    : weil_nu_prod gam x m i = sum_fin r (fun j => c j * weil_nu_prod gam (y j) m i).
  Proof.
    revert i. induction hm as [| m hm IH]; intro i.
    - destruct n as [| n].
      + exact (hx i).
      + cbn. refine (weil_nu_ext gam _ _ _ _ (fun _ => idpath) hx i @ _).
        refine (weil_nu_sum_r gam r c _ _ i @ _).
        apply sum_fin_ext; intro j. apply ap.
        apply weil_nu_ext; [| intro; reflexivity].
        intro a. apply weil_nu_prod_ext. intros k hk a'. symmetry. apply hy.
        intro p. rewrite p in hk. exact (lt_irrefl n hk).
    - cbn. refine (weil_nu_ext gam _ (fun a => sum_fin r (fun j => c j * weil_nu_prod gam (y j) m a))
                     _ _ IH (fun _ => idpath) i @ _).
      refine (weil_nu_sum_l gam r c _ _ i @ _).
      apply sum_fin_ext; intro j. apply ap. apply weil_nu_ext; [intro; reflexivity |].
      intro a. symmetry. apply hy. intro p. rewrite <- p in hm. exact (lt_irrefl m hm).
  Qed.

  Lemma weil_fbasis_expand (v : Fin r -> A) (i : Fin r)
    : v i = sum_fin r (fun j => v j * fbasis r j i).
  Proof.
    symmetry.
    exact (sum_fin_ext _ _ _ (fun j => ap (fun t => v j * t) (fbasis_at r i j)) @ sum_kronecker r v i).
  Qed.

  (** Factors [n] to [r] basis vectors, the others any. *)
  Lemma weil_nu_prod_basis_from `{!IsWeilStructure gam} (n : nat)
    : forall (x : nat -> Fin r -> A) (w : nat -> Fin r),
      (forall k, (n <= k)%nat -> (k <= r)%nat -> forall i, x k i = fbasis r (w k) i) ->
      (n <= S r)%nat -> forall i, weil_nu_prod gam x r i = 0.
  Proof.
    induction n as [| n IH]; intros x w hx hn i.
    - refine (weil_nu_prod_ext x (fun k => fbasis r (w k)) r _ i @ weil_nilpotent gam w i).
      intros k hk. exact (hx k (leq_zero_l k) hk).
    - pose (y := fun j k => match dec_paths k n with inl _ => fbasis r j | inr _ => x k end).
      refine (weil_nu_prod_slot n x (x n) y _ _ r (leq_pred' hn) i @ _).
      + intros j k q i'. unfold y. destruct (dec_paths k n) as [p | p];
          [destruct (q p) | reflexivity].
      + intro i'. refine (weil_fbasis_expand (x n) i' @ _). apply sum_fin_ext; intro j.
        apply ap. unfold y. destruct (dec_paths n n) as [p | p]; [reflexivity | destruct (p idpath)].
      + apply sum_fin_vanish; intro j.
        refine (ap (fun t => x n j * t)
                  (IH (y j) (fun k => match dec_paths k n with inl _ => j | inr _ => w k end)
                     _ (leq_succ_r (leq_pred' hn)) i) @ _).
        * intros k hk hkr i'. unfold y. destruct (dec_paths k n) as [p | p]; [reflexivity |].
          apply hx; [| exact hkr].
          destruct (equiv_leq_lt_or_eq hk) as [q | q]; [exact q | destruct (p q^)].
        * cring_paths.
  Qed.

  (** Every product of [r + 1] vectors is zero: [Iⁿ = 0], with Kock's [n]
      equal to [r + 1]. *)
  Theorem weil_nu_prod_zero `{!IsWeilStructure gam} (x : nat -> Fin r -> A) (i : Fin r)
    : weil_nu_prod gam x r i = 0.
  Proof.
    refine (weil_nu_prod_basis_from (S r) x (fun _ => i) _ (leq_refl _) i).
    intros k hk hkr. destruct (lt_irrefl r (leq_trans hk hkr)).
  Qed.

End Nilpotency.

(** * 3. Base change of the constants *)

Section Base.
  Context {A B : Type} `{IsCommutativeRing A} `{IsCommutativeRing B} (f : A -> B)
    `{!IsRingHom f} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A).

  Local Notation fgam := (fun i j l => f (gam i j l)).

  Lemma weil_nu_map (x y : Fin r -> A) (i : Fin r)
    : f (weil_nu gam x y i) = weil_nu fgam (fun j => f (x j)) (fun l => f (y l)) i.
  Proof.
    unfold weil_nu. rewrite (sum_fin_hom f (ringhom_zero f) (ringhom_plus f)).
    apply sum_fin_ext; intro j. rewrite (sum_fin_hom f (ringhom_zero f) (ringhom_plus f)).
    apply sum_fin_ext; intro l. rewrite !(ringhom_mult f). reflexivity.
  Qed.

  Lemma weil_nu_prod_map (x : nat -> Fin r -> A) (m : nat) (i : Fin r)
    : f (weil_nu_prod gam x m i) = weil_nu_prod fgam (fun k j => f (x k j)) m i.
  Proof.
    revert i. induction m as [| m IH]; intro i; [reflexivity |].
    cbn. rewrite weil_nu_map. apply weil_nu_ext; [exact IH | reflexivity].
  Qed.

  Lemma weil_fbasis_map (j i : Fin r) : f (fbasis r j i) = fbasis r j i.
  Proof.
    rewrite !fbasis_at. unfold kronecker.
    destruct (dec_paths i j); [exact (ringhom_one f) | exact (ringhom_zero f)].
  Qed.

  (** Kock's [R ⊗ W := (Rⁿ, μ_R)]: the same constants, read in [B]. *)
  Global Instance isweilstructure_map `{!IsWeilStructure gam} : IsWeilStructure fgam.
  Proof.
    constructor.
    - intros i j l. exact (ap f (weil_comm gam i j l)).
    - intros i j l p.
      transitivity (f (sum_fin r (fun m => gam m j l * gam i m p))).
      { rewrite (sum_fin_hom f (ringhom_zero f) (ringhom_plus f)).
        apply sum_fin_ext; intro m. symmetry. exact (ringhom_mult f _ _). }
      rewrite (weil_assoc gam i j l p), (sum_fin_hom f (ringhom_zero f) (ringhom_plus f)).
      apply sum_fin_ext; intro m. exact (ringhom_mult f _ _).
    - intros w i.
      transitivity (weil_nu_prod fgam (fun k j => f (fbasis r (w k) j)) r i).
      + apply weil_nu_prod_ext. intros k _ j. symmetry. apply weil_fbasis_map.
      + rewrite <- weil_nu_prod_map, (weil_nilpotent gam w i). exact (ringhom_zero f).
  Qed.

End Base.

(** * 4. The zero constants *)

(** At [r = 0] the algebra is [A]; at [r = 1] the dual numbers; at [r = n]
    the algebra whose points are the [c] with every [c j · c l] zero. *)
Definition weil_zero_consts (A : Type) `{Zero A} (r : nat) : Fin r -> Fin r -> Fin r -> A
  := fun _ _ _ => 0.

Global Instance isweilstructure_zero {A : Type} `{IsCommutativeRing A} (r : nat)
  : IsWeilStructure (weil_zero_consts A r).
Proof.
  constructor.
  - reflexivity.
  - intros i j l p. apply sum_fin_ext; intro m. reflexivity.
  - intros w i. destruct r as [| r]; [destruct i |]. cbn. unfold weil_nu.
    apply sum_fin_vanish; intro j. apply sum_fin_vanish; intro l. unfold weil_zero_consts.
    cring_paths.
Qed.
