(** Bounded multilinear maps composed along a set partition. For a
    partition [p] of [Fin n] into [k] blocks, a [k]-linear [Q] and, for
    each block [b], an [|B_b|]-linear [P b], the map
    [vs ↦ Q (b ↦ P b (vs restricted to B_b))] ([ml_part_comp]) is
    [n]-linear ([ismultilinear_part_comp]), and bounded with
    [‖Q‖ Π_b ‖P b‖] as a bound ([part_comp_le]): the product of the
    norms of the arguments over the blocks is their product over
    [Fin n] ([prod_fin_part]). A block's arguments are listed in the
    order of [sp_blocks] ([list_fam]).

    Written here. It is the shape of the terms of Hardy's Proposition 1,
    in "Combinatorics of Partial Derivatives", Electron. J. Combin. 13
    (2006) #R1, arXiv math/0601149v1, section 2, with multilinear maps in
    place of Hardy's products of scalar partial derivatives; Hardy states
    the formula for scalar functions only.

    Contents:
    1. A list as a family
    2. Restricting a family to a list
    3. Products over the blocks
    4. The composite
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets List Update Operations Notations Ring CRingTactic
  OrderedSquares.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Combinatorics Require Import ListNoDup SetPartition FiniteSum.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Tensor Require Import Multilinear.
From Quince.Algebra Require Import Module.
From Quince.Functional Require Import Normed NormedInstances BoundedMultilinear
  BoundedMultilinearSpace.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. A list as a family *)

(** The entries of a list, the head last. *)
Fixpoint list_fam {A : Type} (l : list A) : Fin (length l) -> A
  := match l return Fin (length l) -> A with
     | nil => fun j => Empty_rec j
     | x :: l' => fun j => match j with
                          | inl j' => list_fam l' j'
                          | inr _ => x
                          end
     end.

Lemma list_fam_inlist {A : Type} (l : list A) (j : Fin (length l)) : InList (list_fam l j) l.
Proof.
  induction l as [|x l IH]; [destruct j|].
  destruct j as [j | []]; [exact (inr (IH j)) | exact (inl idpath)].
Qed.

Lemma list_fam_of_inlist {A : Type} (l : list A) (a : A) (h : InList a l)
  : {j : Fin (length l) & list_fam l j = a}.
Proof.
  induction l as [|x l IH]; [destruct h|].
  destruct h as [e | h]; [exact (inr tt; e)|].
  destruct (IH h) as [j e]. exact (inl j; e).
Qed.

Lemma list_fam_inj {A : Type} (l : list A) (hl : list_nodup l) (j j' : Fin (length l))
  (e : list_fam l j = list_fam l j')
  : j = j'.
Proof.
  induction l as [|x l IH]; cbn in *; [destruct j|].
  destruct hl as [hx hl].
  destruct j as [j | []], j' as [j' | []]; cbn in e.
  - exact (ap inl (IH hl j j' e)).
  - destruct (hx (transport (fun a => InList a l) e (list_fam_inlist l j))).
  - destruct (hx (transport (fun a => InList a l) e^ (list_fam_inlist l j'))).
  - reflexivity.
Qed.

(** * 2. Restricting a family to a list *)

Section Restrict.
  Context {I A : Type} `{DecidablePaths I}.

  (** Updating at an entry [i] of [l], listed at [j0], updates the
      restriction at [j0]. *)
  Lemma restrict_update_in (vs : I -> A) (l : list I) (hl : list_nodup l)
    (i : I) (j0 : Fin (length l)) (h : list_fam l j0 = i) (x : A)
    (j : Fin (length l))
    : update vs i x (list_fam l j) = update (fun j' => vs (list_fam l j')) j0 x j.
  Proof.
    rewrite !update_const.
    destruct (dec_paths i (list_fam l j)) as [e | ne], (dec_paths j0 j) as [e' | ne'].
    - reflexivity.
    - destruct (ne' (list_fam_inj l hl j0 j (h @ e))).
    - destruct (ne (h^ @ ap (list_fam l) e')).
    - reflexivity.
  Qed.

  (** Updating off [l] leaves the restriction as it was. *)
  Lemma restrict_update_out (vs : I -> A) (l : list I) (i : I) (h : ~ InList i l) (x : A)
    (j : Fin (length l))
    : update vs i x (list_fam l j) = vs (list_fam l j).
  Proof.
    rewrite update_const. destruct (dec_paths i (list_fam l j)) as [e | _]; [|reflexivity].
    destruct (h (transport (fun a => InList a l) e^ (list_fam_inlist l j))).
  Qed.
End Restrict.

(** * 3. Products over the blocks *)

Section Products.
  Context `{ua : Univalence}.

  (** A block mapped into a larger set has the same product. *)
  Lemma prod_fin_list_map {A B : Type} (h : A -> B) (g : B -> R) (l : list A)
    : prod_fin (length (list_map h l)) (fun j => g (list_fam (list_map h l) j))
      = prod_fin (length l) (fun j => g (h (list_fam l j))).
  Proof.
    induction l as [|x l IH]; [reflexivity|]. exact (ap (fun t => t * g (h x)) IH).
  Qed.

  (** A block after [sp_ins q c]: block [c] gains the new element. *)
  Lemma prod_fin_sp_ins_block {n k : nat} (q : SetPart n k) (c b : Fin k) (g : Fin (S n) -> R)
    : prod_fin (length (sp_blocks (sp_ins q c) b))
        (fun j => g (list_fam (sp_blocks (sp_ins q c) b) j))
      = prod_fin (length (sp_blocks q b)) (fun j => g (inl (list_fam (sp_blocks q b) j)))
        * match dec (b = c) with inl _ => g (inr tt) | inr _ => 1 end.
  Proof.
    cbn [sp_blocks]. destruct (dec (b = c)) as [e | ne].
    - change (prod_fin (length (list_map inl (sp_blocks q b)))
                (fun j => g (list_fam (list_map inl (sp_blocks q b)) j)) * g (inr tt)
              = prod_fin (length (sp_blocks q b)) (fun j => g (inl (list_fam (sp_blocks q b) j)))
                * g (inr tt)).
      rewrite prod_fin_list_map. reflexivity.
    - rewrite prod_fin_list_map. cring_paths.
  Qed.

  (** The product over the blocks of the products over their elements is
      the product over [Fin n]. *)
  Theorem prod_fin_part {n k : nat} (p : SetPart n k) (g : Fin n -> R)
    : prod_fin k (fun b => prod_fin (length (sp_blocks p b))
                             (fun j => g (list_fam (sp_blocks p b) j)))
      = prod_fin n g.
  Proof.
    induction p as [| n k q IH | n k q IH c]; [reflexivity | |].
    - change (prod_fin k (fun b => prod_fin (length (list_map inl (sp_blocks q b)))
                (fun j => g (list_fam (list_map inl (sp_blocks q b)) j))) * (1 * g (inr tt))
              = prod_fin n (fun i => g (inl i)) * g (inr tt)).
      rewrite (prod_fin_ext k _ _ (fun b => prod_fin_list_map inl g (sp_blocks q b))).
      rewrite (IH (fun i => g (inl i))). cring_paths.
    - set (G := fun b => prod_fin (length (sp_blocks q b))
                           (fun j => g (inl (list_fam (sp_blocks q b) j)))).
      set (F := fun b => prod_fin (length (sp_blocks (sp_ins q c) b))
                           (fun j => g (list_fam (sp_blocks (sp_ins q c) b) j))).
      change (prod_fin k F = prod_fin n (fun i => g (inl i)) * g (inr tt)).
      rewrite <- (IH (fun i => g (inl i))). change (prod_fin k F = prod_fin k G * g (inr tt)).
      rewrite (prod_fin_pick k F c), (prod_fin_pick k G c).
      assert (hr : prod_fin_rest k F c = prod_fin_rest k G c).
      { apply prod_fin_rest_ext; intros b nb. unfold F, G. rewrite prod_fin_sp_ins_block.
        destruct (dec (b = c)) as [e | _]; [destruct (nb e) | cring_paths]. }
      rewrite hr. unfold F at 1, G at 2. rewrite prod_fin_sp_ins_block.
      destruct (dec (c = c)) as [_ | ne]; [cring_paths | destruct (ne idpath)].
  Qed.
End Products.

(** A product of nonnegative factors grows with them. *)
Lemma prod_fin_le_of_le `{ua : Univalence} (k : nat) (a c : Fin k -> R)
  (ha : forall b, 0 ≤ a b) (hac : forall b, a b ≤ c b)
  : prod_fin k a ≤ prod_fin k c.
Proof.
  assert (nn : forall k (a : Fin k -> R), (forall b, 0 ≤ a b) -> 0 ≤ prod_fin k a).
  { intros k' a' ha'. induction k' as [|k' IH]; [exact (Rlt_le_incl _ _ Rlt_0_1)|].
    exact (Rmult_le_pos _ _ (IH _ (fun b => ha' (inl b))) (ha' (inr tt))). }
  induction k as [|k IH]; [apply Rle_refl|].
  apply mult_le_both; [exact (nn _ _ (fun b => ha (inl b))) | exact (ha (inr tt)) | |
                       exact (hac (inr tt))].
  exact (IH _ _ (fun b => ha (inl b)) (fun b => hac (inl b))).
Qed.

(** * 4. The composite *)

Section Composite.
  Context {E F G : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{Plus G, Zero G, Neg G, Scalar R G}
    (nE : E -> R) (nF : F -> R) (nG : G -> R).

  (** [vs ↦ Q (b ↦ P b (vs restricted to the block b))]. *)
  Definition ml_part_comp {n k : nat} (p : SetPart n k) (Q : (Fin k -> F) -> G)
    (P : forall b : Fin k, (Fin (length (sp_blocks p b)) -> E) -> F)
    : (Fin n -> E) -> G
    := fun vs => Q (fun b => P b (fun j => vs (list_fam (sp_blocks p b) j))).

  (** Updating the argument [i] updates the argument of [Q] at the block
      of [i], and there the argument of [P] at the place of [i]. *)
  Lemma part_comp_args_update `{Funext} {n k : nat} (p : SetPart n k)
    (P : forall b : Fin k, (Fin (length (sp_blocks p b)) -> E) -> F)
    (vs : Fin n -> E) (i : Fin n) (j0 : Fin (length (sp_blocks p (sp_block_of p i))))
    (h0 : list_fam (sp_blocks p (sp_block_of p i)) j0 = i) (z : E)
    : (fun b => P b (fun j => update vs i z (list_fam (sp_blocks p b) j)))
      = update (fun b => P b (fun j => vs (list_fam (sp_blocks p b) j))) (sp_block_of p i)
          (P (sp_block_of p i)
             (update (fun j => vs (list_fam (sp_blocks p (sp_block_of p i)) j)) j0 z)).
  Proof.
    apply path_forall; intro b. rewrite update_const.
    destruct (dec_paths (sp_block_of p i) b) as [e | ne].
    - destruct e. apply ap, path_forall; intro j.
      exact (restrict_update_in vs _ (sp_blocks_nodup p _) i j0 h0 z j).
    - apply ap, path_forall; intro j. apply restrict_update_out.
      intro hi. exact (ne (sp_block_of_inlist p b i hi)).
  Qed.

  Lemma ismultilinear_part_comp `{Funext} {n k : nat} (p : SetPart n k)
    (Q : (Fin k -> F) -> G) `{!IsMultilinear (R := R) (M := fun _ => F) Q}
    (P : forall b : Fin k, (Fin (length (sp_blocks p b)) -> E) -> F)
    (hP : forall b, IsMultilinear (R := R) (M := fun _ => E) (P b))
    : IsMultilinear (R := R) (M := fun _ => E) (ml_part_comp p Q P).
  Proof.
    constructor; [intros vs i x y | intros vs i c x]; unfold ml_part_comp;
      destruct (list_fam_of_inlist _ i (inlist_sp_blocks p i)) as [j0 h0];
      rewrite !(part_comp_args_update p P vs i j0 h0);
      set (b0 := sp_block_of p i) in *;
      set (W := fun b => P b (fun j => vs (list_fam (sp_blocks p b) j)));
      set (r := fun j => vs (list_fam (sp_blocks p b0) j)).
    - refine (ap (fun t => Q (update W b0 t)) (multilinear_plus r j0 x y) @ _).
      exact (multilinear_plus W b0 _ _).
    - refine (ap (fun t => Q (update W b0 t)) (multilinear_scalar r j0 c x) @ _).
      exact (multilinear_scalar W b0 _ _).
  Qed.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    `{!IsNormedModule E Rabs nE} `{!IsNormedModule F Rabs nF} `{!IsNormedModule G Rabs nG}.

  Theorem part_comp_le {n k : nat} (p : SetPart n k) (Q : BoundedMultilinear R nF nG k)
    (P : forall b : Fin k, BoundedMultilinear R nE nF (length (sp_blocks p b)))
    (vs : Fin n -> E)
    : nG (ml_part_comp p Q (fun b => P b) vs)
      ≤ bml_norm nF nG Q * prod_fin k (fun b => bml_norm nE nF (P b)) * ml_prod nE vs.
  Proof.
    unfold ml_part_comp.
    set (r := fun b j => vs (list_fam (sp_blocks p b) j)).
    refine (Rle_trans _ _ _ (bml_le Rabs nF nG k Q (fun b => P b (r b))) _).
    assert (hle : ml_prod nF (fun b => P b (r b))
                  ≤ prod_fin k (fun b => bml_norm nE nF (P b) * ml_prod nE (r b))).
    { apply prod_fin_le_of_le; intro b.
      - apply (normed_nonneg (abs := Rabs)).
      - exact (bml_le Rabs nE nF _ (P b) (r b)). }
    assert (hm : prod_fin k (fun b => bml_norm nE nF (P b) * ml_prod nE (r b))
                 = prod_fin k (fun b => bml_norm nE nF (P b)) * ml_prod nE vs).
    { refine (@sum_fin_plus R mult one iscommutativemonoid_mult_iscommutativering k _ _ @ _).
      exact (ap _ (prod_fin_part p (fun i => nE (vs i)))). }
    rewrite hm in hle.
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (bml_norm_nonneg _ _ _ Q) hle)).
    cring_paths.
  Qed.
End Composite.

(** * 5. Examples *)

(** The head of a list is its last entry. *)
Example list_fam_head {A : Type} (a b : A) : list_fam (a :: b :: nil) (inr tt) = a := idpath.

Example list_fam_tail {A : Type} (a b : A) : list_fam (a :: b :: nil) (inl (inr tt)) = b
  := idpath.

(** In {1, 3} {2}, the block {1, 3} gets the arguments [vs 3], then [vs 1]. *)
Example part_comp_block_args {A : Type} (vs : Fin 3 -> A)
  : let l := sp_blocks (sp_ins (sp_new (sp_new sp_nil)) (inl (inr tt))) (inl (inr tt)) in
    (vs (list_fam l (inr tt)) = vs (inr tt))
    * (vs (list_fam l (inl (inr tt))) = vs (inl (inl (inr tt))))
  := (idpath, idpath).

(** With [Q] reading block {1, 3}, the composite is [P] of that block at
    [(vs 3, vs 1)]. *)
Example ml_part_comp_example
    (P : forall b : Fin 2, (Fin (length (sp_blocks (sp_ins (sp_new (sp_new sp_nil))
                                                          (inl (inr tt))) b)) -> R) -> R)
    (vs : Fin 3 -> R)
  : ml_part_comp (E := R) (F := R) (G := R) (sp_ins (sp_new (sp_new sp_nil)) (inl (inr tt)))
      (fun W => W (inl (inr tt))) P vs
    = P (inl (inr tt)) (fun j => vs (list_fam (inr tt :: inl (inl (inr tt)) :: nil) j))
  := idpath.
