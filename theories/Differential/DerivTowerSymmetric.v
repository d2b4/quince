(** The higher derivatives of a derivative tower are symmetric: for a
    tower [D] of order [n] ([Differential/DerivTower]) and [k ≤ n],
    [D k x] is unchanged by every permutation of its arguments
    ([derivtower_perm]).

    The proof is by induction on [k]. A permutation of [Fin (k + 1)] is
    one fixing the last place followed by a transposition with the last
    place ([Hierarchy/FinEquiv.fin_equiv_hfiber]). For the first, the
    maps [y ↦ D k y (vs ∘ τ)] and [y ↦ D k y vs] are equal by the
    induction hypothesis, so their derivatives, [D (k + 1) x] with the
    new argument last, agree ([derivtower_perm_extend]). The
    transposition of a place [a] with the last is the exchange of the
    last two conjugated by the transposition of [a] with the second to
    last ([swap_through]), and Schwarz ([Differential/Schwarz]) exchanges
    the last two ([derivtower_swap_with_last]).

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National
    Taiwan University (dated 2012-04-26), 2.3.2, Exercise 10, p. 8, for
    the statement: [f⁽ᵖ⁾(x)] is symmetric for [f] in [Cᵖ(U, F)]. Here
    [f] need only have a tower of order [p], with no continuity of the
    derivatives, as for (c2).

    Contents:
    1. Conjugating a transposition
    2. Permutations fixing the last argument
    3. Transpositions with the last argument
    4. Every permutation

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations.
From Quince.Reals Require Import Axioms Abs.
From Quince.Algebra Require Import Module SymmetricGroup Transpositions.
From Quince.Functional Require Import Normed BoundedMultilinear
  BoundedMultilinearSpace.
From Quince.Differential Require Import FDeriv DerivTower Schwarz.

Local Open Scope hierarchy_scope.

(** * 1. Conjugating a transposition *)

(** [(a z) = (a c) (c z) (a c)] when [z] differs from [a] and [c];
    [a] and [c] may be equal. *)
Lemma swap_through `{Funext} {X : Type} `{DecidablePaths X} (a c z x : X)
    (naz : a <> z) (ncz : c <> z)
  : swap a z x = swap a c (swap c z (swap a c x)).
Proof.
  destruct (dec_paths a c) as [p | nac].
  { destruct p. rewrite !swap_self_pointwise. reflexivity. }
  pose proof (ap (fun g : perm X => g x)
    (swap_conj z c a (fun q => ncz q^) (fun q => naz q^) (fun q => nac q^))) as e.
  change (swap c a (swap z c (swap c a x)) = swap z a x) in e.
  rewrite (swap_comm_pointwise a z), (swap_comm_pointwise a c), (swap_comm_pointwise a c),
    (swap_comm_pointwise c z).
  exact e^.
Qed.

Section Symmetric.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{lem : ExcludedMiddle} `{ua : Univalence}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E Rabs nE} `{!IsNormedModule F Rabs nF}.

  Local Notation L k := (BoundedMultilinear R nE nF k).

  (** * 2. Permutations fixing the last argument *)

  (** If [D m y] is unchanged by [τ] at every [y], then [D (m + 1) x] is
      unchanged by [τ] extended by the last place: both are the
      derivative of the same map [y ↦ D m y us]. *)
  Lemma derivtower_perm_extend (n : nat) (f : E -> F) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE nF n f D) (m : nat) (hm : (S m <= n)%nat) (t : perm (Fin m))
      (ht : forall (y : E) (us : Fin m -> E), D m y (fun l => us (t l)) = D m y us)
      (x : E) (ws : Fin (S m) -> E)
    : D (S m) x (fun i => ws (perm_extend t i)) = D (S m) x ws.
  Proof.
    set (us := fun l => ws (inl l)).
    pose proof (fderiv_bml_apply nE nF (D m) x _ (snd hD m x hm) (fun l => us (t l))) as d1.
    pose proof (fderiv_bml_apply nE nF (D m) x _ (snd hD m x hm) us) as d2.
    assert (e : (fun y => D m y (fun l => us (t l))) = (fun y => D m y us)).
    { apply path_forall; intro y. exact (ht y us). }
    pose proof (fderiv_unique nE nF _ x _ _ (transport (fun g => HasFDerivAt nE nF g x _) e d1) d2)
      as u.
    refine (_ @ ap10 u (ws (inr tt)) @ ap (D (S m) x) (fin_snoc_eta ws)).
    apply (ap (D (S m) x)). apply path_forall. intros [l | []]; reflexivity.
  Qed.

  (** * 3. Transpositions with the last argument *)

  (** If [D m y] is unchanged by every permutation, then [D (m + 1) x]
      is unchanged by the transposition of any place with the last. *)
  Lemma derivtower_swap_with_last (n : nat) (f : E -> F) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE nF n f D) (m : nat) (hm : (S m <= n)%nat)
      (hp : forall (t : perm (Fin m)) (y : E) (us : Fin m -> E),
              D m y (fun l => us (t l)) = D m y us)
      (j : Fin (S m)) (x : E) (ws : Fin (S m) -> E)
    : D (S m) x (fun i => ws (swap j fin_last i)) = D (S m) x ws.
  Proof.
    destruct j as [a | []].
    2: { apply (ap (D (S m) x)), path_forall; intro i. exact (ap ws (swap_self_pointwise _ i)). }
    destruct m as [| p]; [destruct a |].
    set (c := inl fin_last : Fin (S (S p))).
    set (w1 := fun i => ws (swap (inl a) c i)).
    set (w2 := fun i => w1 (swap c fin_last i)).
    refine (ap (D _ x) (path_forall _ (fun i => w2 (perm_extend (swap a fin_last) i)) _) @ _).
    { intro i. refine (ap ws (swap_through _ _ _ i (inl_ne_inr _ _) (inl_ne_inr _ _)) @ _).
      exact (ap (fun g : perm _ => w2 (g i)) (perm_extend_swap a fin_last)^). }
    refine (derivtower_perm_extend n f D hD (S p) hm _ (hp _) x w2 @ _).
    refine (_ @ derivtower_perm_extend n f D hD (S p) hm (swap a fin_last) (hp _) x ws).
    refine (_ @ ap (D _ x) (path_forall _ _
                  (fun i => ap (fun g : perm _ => ws (g i)) (perm_extend_swap a fin_last)^))).
    change (D (S (S p)) x w2 = D (S (S p)) x w1).
    assert (e2 : w2 = fin_snoc (fin_snoc (fun l => w1 (inl (inl l))) (w1 (inr tt)))
                        (w1 (inl (inr tt)))).
    { apply path_forall. intros [[l | []] | []].
      - exact (ap w1 (swap_other _ _ _ (fun q => inl_ne_inr l tt (path_sum_inl _ q))
                        (inl_ne_inr _ _))).
      - exact (ap w1 (swap_l _ _)).
      - exact (ap w1 (swap_r _ _)). }
    rewrite e2. refine (derivtower_swap_last nE nF n f D hD p hm x _ _ _ @ _).
    apply (ap (D _ x)), path_forall. intros [[l | []] | []]; reflexivity.
  Qed.

  (** * 4. Every permutation *)

  (** Wang's Exercise 10: [D k x] is symmetric for [k ≤ n]. *)
  Theorem derivtower_perm (n : nat) (f : E -> F) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE nF n f D)
    : forall (k : nat), (k <= n)%nat -> forall (s : perm (Fin k)) (x : E) (vs : Fin k -> E),
      D k x (fun i => vs (s i)) = D k x vs.
  Proof.
    intro k. induction k as [| m IH]; intros hk s x vs.
    - apply (ap (D 0%nat x)), path_forall. intros [].
    - pose proof (IH (leq_trans (leq_succ_r (leq_refl m)) hk)) as hp.
      destruct (fin_equiv_hfiber m m s) as [[j t] h].
      refine (ap (D _ x) (path_forall _
                (fun i => (fun i' => vs (swap j fin_last i')) (perm_extend t i)) _) @ _).
      { intro i. refine (ap vs ((h i)^ @ _)). exact (transpose_last_with_swap m j _). }
      refine (derivtower_perm_extend n f D hD m hk t (hp t) x
                (fun i' => vs (swap j fin_last i')) @ _).
      exact (derivtower_swap_with_last n f D hD m hk hp j x vs).
  Qed.

  (** In particular, exchanging any two arguments. *)
  Corollary derivtower_swap (n : nat) (f : E -> F) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE nF n f D) (k : nat) (hk : (k <= n)%nat) (a b : Fin k) (x : E)
      (vs : Fin k -> E)
    : D k x (fun i => vs (swap a b i)) = D k x vs.
  Proof. exact (derivtower_perm n f D hD k hk (swap a b) x vs). Qed.

End Symmetric.

