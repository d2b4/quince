(** Combinatorial classes and their ordinary generating functions. A
    class is a type [A] with a size [size : A -> nat] whose fibres are
    finite ([IsCombClass]); its counting sequence is [n ↦ fcard (hfiber
    size n)] ([comb_count]) and its generating function the series of
    those counts in a commutative ring ([CombClassOgf]). An isomorphism of
    classes is an equivalence that keeps sizes ([CombIso]); it gives
    equal counts ([comb_count_iso]). The one-object class of size [k]
    ([comb_point]) gives the neutral class ([k = 0]) and the atomic
    class ([k = 1]). The disjoint union adds counts ([comb_count_sum]);
    the product, sized by [|(β, γ)| = |β| + |γ|], has the fibre at [n]
    equivalent to [Σ_(k ≤ n) B_k × C_(n-k)] ([comb_fiber_prod]), so its
    counts are the convolution ([comb_count_prod]). The generating
    functions are [CombClassOgf].

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), chapter I: Definitions I.1 and I.2,
    p. 16 (class, counting sequence); Definition I.3, p. 19
    (isomorphism); Definition I.4, p. 19, (7) (the generating function);
    the neutral and atomic classes with [E(z) = 1] and [Z(z) = z],
    p. 24; Definition I.6 with (12)–(14) and the union with (15)–(18),
    p. 23, and the sum and product parts of Theorem I.1, p. 27 (pages
    rendered 2026-11-17). Differences:
    the book's class is a finite or denumerable set; here it is any type
    with finite fibres, and no enumeration is asked. The book calls two
    classes isomorphic when their counting sequences are equal, and
    adds that this is the same as a size-preserving bijection; here an
    isomorphism is the bijection, and only the direction to equal counts
    is proved, since the converse would choose a bijection for every
    size. docs/hints/30-analytic-combinatorics.md, Combinatorial
    classes (a), lemmas 1–6, gives the route.

    Contents:
    1. Classes, counts and isomorphisms
    2. The one-object classes
    3. Sum
    4. Product
    5. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import RangeSum Fin FinNat.
From Quince.Numbers Require Import Nat.
From Quince.Combinatorics Require Import FiniteType FiniteClosure FiniteSigma ListSum
  Counting.

Local Open Scope hierarchy_scope.

(** * 1. Classes, counts and isomorphisms *)

(** A combinatorial class: finitely many objects of each size. *)
Class IsCombClass {A : Type} (size : A -> nat) :=
  comb_finite : forall n, Finite (hfiber size n).

Global Existing Instance comb_finite.

Global Instance ishprop_iscombclass `{Funext} {A : Type} (size : A -> nat)
  : IsHProp (IsCombClass size).
Proof. unfold IsCombClass. exact _. Qed.

(** The counting sequence [Aₙ], the number of objects of size [n]. *)
Definition comb_count {A : Type} (size : A -> nat) `{IsCombClass A size} (n : nat) : nat
  := fcard (hfiber size n).

(** An isomorphism of classes: an equivalence keeping sizes. *)
Definition CombIso {A B : Type} (sA : A -> nat) (sB : B -> nat) : Type
  := {e : A <~> B & forall a, sB (e a) = sA a}.

(** It restricts to each fibre. *)
Definition comb_iso_fiber {A B : Type} {sA : A -> nat} {sB : B -> nat}
  (e : CombIso sA sB) (n : nat)
  : hfiber sA n <~> hfiber sB n
  := equiv_functor_sigma' e.1 (fun a => equiv_concat_l (e.2 a) n).

(** Isomorphic classes have the same counting sequence. *)
Lemma comb_count_iso {A B : Type} {sA : A -> nat} {sB : B -> nat}
  `{IsCombClass A sA} `{IsCombClass B sB} (e : CombIso sA sB) (n : nat)
  : comb_count sA n = comb_count sB n.
Proof. exact (fcard_equiv' (comb_iso_fiber e n)). Qed.

(** An isomorphism carries the class structure. *)
Definition iscombclass_iso {A B : Type} {sA : A -> nat} {sB : B -> nat}
  `{IsCombClass A sA} (e : CombIso sA sB)
  : IsCombClass sB
  := fun n => finite_equiv' _ (comb_iso_fiber e n) _.

(** * 2. The one-object classes *)

(** One object, of size [k]. *)
Definition comb_point (k : nat) : Unit -> nat := fun _ => k.

Definition comb_point_fiber (k n : nat) : hfiber (comb_point k) n <~> (k = n)
  := equiv_contr_sigma (fun _ : Unit => k = n).

Global Instance iscombclass_point (k : nat) : IsCombClass (comb_point k)
  := fun n => finite_equiv' _ (comb_point_fiber k n)^-1 (finite_decidable_hprop (k = n)).

Lemma comb_count_point (k n : nat)
  : comb_count (comb_point k) n = if dec (k = n) then 1%nat else 0%nat.
Proof.
  refine (fcard_equiv' (comb_point_fiber k n) (H0 := finite_decidable_hprop _) @ _).
  exact (fcard_decidable_hprop (k = n)).
Qed.

(** * 3. Sum *)

(** The size on [A + B]. *)
Definition comb_sum_size {A B : Type} (sA : A -> nat) (sB : B -> nat) : A + B -> nat
  := fun x => match x with inl a => sA a | inr b => sB b end.

Definition comb_fiber_sum {A B : Type} (sA : A -> nat) (sB : B -> nat) (n : nat)
  : hfiber (comb_sum_size sA sB) n <~> hfiber sA n + hfiber sB n
  := equiv_sigma_sum A B (fun x => comb_sum_size sA sB x = n).

Global Instance iscombclass_sum {A B : Type} (sA : A -> nat) (sB : B -> nat)
  `{IsCombClass A sA} `{IsCombClass B sB}
  : IsCombClass (comb_sum_size sA sB)
  := fun n => finite_equiv' _ (comb_fiber_sum sA sB n)^-1 _.

(** (15)–(18): [Aₙ = Bₙ + Cₙ]. *)
Lemma comb_count_sum {A B : Type} (sA : A -> nat) (sB : B -> nat)
  `{IsCombClass A sA} `{IsCombClass B sB} (n : nat)
  : comb_count (comb_sum_size sA sB) n = (comb_count sA n + comb_count sB n)%nat.
Proof.
  refine (fcard_equiv' (comb_fiber_sum sA sB n) @ _).
  exact (fcard_sum _ _).
Qed.

(** * 4. Product *)

(** The size on [A × B], (12): [|(α, β)| = |α| + |β|]. *)
Definition comb_prod_size {A B : Type} (sA : A -> nat) (sB : B -> nat) : prod A B -> nat
  := fun x => (sA (fst x) + sB (snd x))%nat.

(** The objects of size [n] split by the size [k ≤ n] of the first part. *)
Definition comb_prod_split {A B : Type} (sA : A -> nat) (sB : B -> nat) (n : nat)
  : nat -> Type
  := fun k => prod (hfiber sA k) (hfiber sB (n - k)%nat).

Global Instance finite_comb_prod_split {A B : Type} (sA : A -> nat) (sB : B -> nat)
  `{IsCombClass A sA} `{IsCombClass B sB} (n k : nat)
  : Finite (comb_prod_split sA sB n k)
  := finite_prod _ _.

Lemma comb_fiber_prod {A B : Type} (sA : A -> nat) (sB : B -> nat) (n : nat)
  : hfiber (comb_prod_size sA sB) n
    <~> {k : Fin (S n) & comb_prod_split sA sB n (fin_to_nat k)}.
Proof.
  refine ((equiv_functor_sigma_pb
             (Q := fun u : FinNat (S n) => comb_prod_split sA sB n u.1)
             (equiv_fin_finnat (S n)))^-1 oE _).
  snapply equiv_adjointify.
  - intros [[a b] p]. unfold comb_prod_size in p; simpl in p.
    exact ((sA a; leq_succ (transport (fun m => (sA a <= m)%nat) p (leq_add_r _ _)));
           ((a; idpath), (b; (nat_add_sub_cancel_l _ _)^ @ ap (fun m => (m - sA a)%nat) p))).
  - intros [[k hk] [[a pa] [b pb]]].
    exact ((a, b); ap011 nat_add pa pb @ nat_add_sub_r_cancel (leq_pred' hk)).
  - intros [[k hk] [[a pa] [b pb]]].
    simpl in pa, pb. revert hk pb. destruct pa. intros hk pb.
    exact (ap011 (fun (h : (sA a < S n)%nat) (q : sB b = (n - sA a)%nat) =>
             ((sA a; h); ((a; idpath), (b; q)))
             : {u : FinNat (S n) & comb_prod_split sA sB n u.1})
             (path_ishprop _ _) (path_ishprop _ _)).
  - intros [[a b] p]. simpl. apply (ap (exist _ (a, b))). apply path_ishprop.
Defined. (* computes: counts of products reduce through it, as the Examples show *)

Global Instance iscombclass_prod {A B : Type} (sA : A -> nat) (sB : B -> nat)
  `{IsCombClass A sA} `{IsCombClass B sB}
  : IsCombClass (comb_prod_size sA sB)
  := fun n => finite_equiv' _ (comb_fiber_prod sA sB n)^-1 _.

(** (13): [Aₙ = Σ_(k ≤ n) B_k C_(n-k)]. *)
Lemma comb_count_prod {A B : Type} (sA : A -> nat) (sB : B -> nat)
  `{IsCombClass A sA} `{IsCombClass B sB} (n : nat)
  : comb_count (comb_prod_size sA sB) n
    = sum_range (fun k => comb_count sA k * comb_count sB (n - k))%nat (S n).
Proof.
  refine (fcard_equiv' (comb_fiber_prod sA sB n) @ _).
  refine (fcard_sigma_fin (S n) _ @ _).
  refine (_ @ sum_fin_range (fun k => comb_count sA k * comb_count sB (n - k))%nat (S n)).
  apply sum_fin_ext. intro k.
  exact (fcard_prod _ _).
Qed.

(** * 5. Examples *)

(** The counts compute: one object of size [2] counts once at [2]. *)
Example comb_count_point_2 : comb_count (comb_point 2) 2 = 1%nat := idpath.

Example comb_count_point_2_3 : comb_count (comb_point 2) 3 = 0%nat := idpath.

(** Two atoms, [Z + Z], have two objects of size [1]. *)
Example comb_count_two_atoms
  : comb_count (comb_sum_size (comb_point 1) (comb_point 1)) 1 = 2%nat
  := idpath.

(** [(Z + Z) × (Z + Z)] has four objects of size [2] and none of size [3]. *)
Example comb_count_two_atoms_sq
  : comb_count (comb_prod_size (comb_sum_size (comb_point 1) (comb_point 1))
                  (comb_sum_size (comb_point 1) (comb_point 1))) 2 = 4%nat
  := idpath.

Example comb_count_two_atoms_sq_3
  : comb_count (comb_prod_size (comb_sum_size (comb_point 1) (comb_point 1))
                  (comb_sum_size (comb_point 1) (comb_point 1))) 3 = 0%nat
  := idpath.
