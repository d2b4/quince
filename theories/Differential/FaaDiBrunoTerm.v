(** The term of a set partition in Faà di Bruno's formula between normed
    spaces, and its derivative. For [f : E -> F] and families
    [Df k : E -> L^k(E, F)], [Dg k : F -> L^k(F, G)], the term of a
    partition [p] of [Fin n] into [j] blocks is
    [x ↦ Dg j (f x) ∘ (b ↦ Df |B_b| x)], the composite along [p]
    ([fdb_bml_term]). If [f] has the derivative [v ↦ Df 1 x (v)], [Dg j] the
    derivative [Dg (j + 1)] at [f x], and each [Df |B_b|] the derivative
    [Df (|B_b| + 1)] at [x], then the term of [p] has, at [x], the
    derivative [h ↦ (T_{sp_new p} x + Σ_b T_{sp_ins p b} x) (·, h)]: the
    term with the new element as a block of its own, and the terms with
    it added to each block ([fdb_bml_term_fderiv]). The new direction goes
    last, as in Differential/DerivTower. Towers of order [N + 1] of [f]
    and [g] give the hypotheses for a partition of at most [N] elements
    ([fdb_bml_term_fderiv_tower]).

    A block of [sp_new p] or [sp_ins p b] lists the old elements through
    [inl], so its arity is [length (list_map inl l)], not [length l];
    [list_fam_map_apply] moves a family of maps across that difference.

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Written here. It is the induction step of Hardy's proof of
    Proposition 1, in "Combinatorics of Partial Derivatives", Electron.
    J. Combin. 13 (2006) #R1, arXiv math/0601149v1, section 3, for one
    partition: the chain rule gives the new block and the product rule
    one term per block. Hardy's terms are products of scalar partial
    derivatives; here they are composites of bounded multilinear maps.

    Contents:
    1. Mapped lists as families
    2. The term of a partition
    3. Its derivative
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc List Update Operations Notations.
From Quince.Reals Require Import Axioms Abs.
From Quince.Combinatorics Require Import ListSum SetPartition.
From Quince.Algebra Require Import Module.
From Quince.Functional Require Import Normed NormedInstances BoundedMultilinearSpace
  BoundedMultilinearCurry BoundedMultilinearPartition.
From Quince.Differential Require Import FDeriv FDerivChain FDerivMultilinear FDerivPartition
  DerivTower.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Mapped lists as families *)

(** A family of maps, one per arity, gives the same value on a list
    mapped by [h] as on the list itself. *)
Lemma list_fam_map_apply `{Funext} {A B X Y : Type} (D : forall m : nat, (Fin m -> X) -> Y)
  (h : A -> B) (w : B -> X) (l : list A)
  : D (length (list_map h l)) (fun i => w (list_fam (list_map h l) i))
    = D (length l) (fun i => w (h (list_fam l i))).
Proof.
  revert D. induction l as [|a l IH]; intro D; [apply ap; apply path_forall; intros []|].
  refine (_ @ IH (fun m ws => D (S m) (fin_snoc ws (w (h a)))) @ _);
    apply ap; apply path_forall; intros [i | []]; reflexivity.
Qed.

Section Term.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {E F G : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{Plus G, Zero G, Neg G, Scalar R G} (nE : E -> R) (nF : F -> R) (nG : G -> R)
    {hE : IsNormedModule E Rabs nE} {hF : IsNormedModule F Rabs nF}
    {hG : IsNormedModule G Rabs nG}.
  Context (f : E -> F) (Df : forall k : nat, E -> BoundedMultilinear R nE nF k)
    (Dg : forall k : nat, F -> BoundedMultilinear R nF nG k).

  (** * 2. The term of a partition *)

  (** [Dg j (f x)] composed with [Df |B_b| x] on each block [b] of [p]. *)
  Definition fdb_bml_term {n j : nat} (p : SetPart n j) (x : E) : BoundedMultilinear R nE nG n
    := bml_part_comp nE nF nG p (Dg j (f x)) (fun b => Df (length (sp_blocks p b)) x).

  (** * 3. Its derivative *)

  Theorem fdb_bml_term_fderiv {n j : nat} (p : SetPart n j) (x : E)
    (hf0 : HasFDerivAt nE nF f x (fun v => Df 1%nat x (fun _ => v)))
    (hg : HasFDerivAt nF (bml_norm nF nG) (Dg j) (f x) (bml_curry Rabs nF nG (Dg (S j) (f x))))
    (hf : forall b, HasFDerivAt nE (bml_norm nE nF) (Df (length (sp_blocks p b))) x
                      (bml_curry Rabs nE nF (Df (S (length (sp_blocks p b))) x)))
    : HasFDerivAt nE (bml_norm nE nG) (fdb_bml_term p) x
        (fun h => bml_curry Rabs nE nG
                    (fdb_bml_term (sp_new p) x + sum_fin j (fun b => fdb_bml_term (sp_ins p b) x)) h).
  Proof.
    pose proof (fderiv_compose nE nF (bml_norm nF nG) f (Dg j) x _ _ hf0 hg) as hQ.
    pose proof (fderiv_part_comp nE nF nG p nE (fun y => Dg j (f y))
                  (fun b y => Df (length (sp_blocks p b)) y) x _ _ hQ hf) as d.
    refine (fderiv_ext _ _ _ _ _ _ _ (fun _ => idpath) (fun h => _) d).
    refine (path_bounded_multilinear Rabs _ _ _ _ _ (fun vs => _)).
    set (ev := fun Z : BoundedMultilinear R nE nG n => Z vs).
    set (ev' := fun Z : BoundedMultilinear R nE nG (S n) => Z (fin_snoc vs h)).
    refine (ap (plus _) (sum_fin_hom ev idpath (fun _ _ => idpath) j _) @ _).
    refine (_ @ ap (plus _) (sum_fin_hom ev' idpath (fun _ _ => idpath) j _)^).
    apply ap011.
    - refine (ap (Dg (S j) (f x)) (path_forall _ _ _)). intros [c | []].
      + exact (list_fam_map_apply (fun m ws => Df m x ws) inl (fin_snoc vs h) _)^.
      + refine (ap (Df 1%nat x) (path_forall _ _ _)). intros [[] | []]. reflexivity.
    - apply sum_fin_ext. intro b. unfold ev, ev'.
      refine (ap (Dg j (f x))
                (eval_update_dep (fun c (Z : BoundedMultilinear R nE nF
                                                   (length (sp_blocks p c)))
                                    => Z (fun i => vs (list_fam (sp_blocks p c) i)))
                   (fun c => Df (length (sp_blocks p c)) x) b _) @ _).
      refine (ap (Dg j (f x)) (path_forall _ _ _)). intro c. rewrite update_const.
      change (sp_blocks (sp_ins p b) c)
        with (let old := list_map inl (sp_blocks p c) in
              match dec (c = b) with inl _ => inr tt :: old | inr _ => old end).
      destruct (dec_paths b c) as [e | ne].
      + destruct e. cbv zeta. destruct (dec (b = b)) as [_ | nb]; [| destruct (nb idpath)].
        refine ((list_fam_map_apply (fun m ws => Df (S m) x (fin_snoc ws h)) inl
                   (fin_snoc vs h) _)^ @ _).
        refine (ap (Df _ x) (path_forall _ _ _)). intros [i | []]; reflexivity.
      + cbv zeta. destruct (dec (c = b)) as [e' | _]; [destruct (ne e'^)|].
        exact (list_fam_map_apply (fun m ws => Df m x ws) inl (fin_snoc vs h) _)^.
  Qed.

  (** The same from towers of order [N + 1] of [f] and of [g], for a
      partition of at most [N] elements. *)
  Corollary fdb_bml_term_fderiv_tower (N : nat) (g : F -> G)
    (hDf : IsDerivTower nE nF (S N) f Df) (hDg : IsDerivTower nF nG (S N) g Dg)
    {n j : nat} (p : SetPart n j) (hn : (n <= N)%nat) (x : E)
    : HasFDerivAt nE (bml_norm nE nG) (fdb_bml_term p) x
        (fun h => bml_curry Rabs nE nG
                    (fdb_bml_term (sp_new p) x + sum_fin j (fun b => fdb_bml_term (sp_ins p b) x)) h).
  Proof.
    apply fdb_bml_term_fderiv.
    - exact (derivtower_one nE nF N f Df hDf x).
    - exact (snd hDg j (f x) (leq_succ (leq_trans (setpart_le p) hn))).
    - intro b. exact (snd hDf _ x (leq_succ (leq_trans (length_sp_blocks_le p b) hn))).
  Qed.
End Term.

(** * 4. Examples *)

(** The term of the one partition of [Fin 1]: [Dg 1 (f x)] after
    [Df |B| x] on its one block [B]. *)
Example fdb_bml_term_one `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (Df : forall k : nat, R -> BoundedMultilinear R Rabs Rabs k)
  (Dg : forall k : nat, R -> BoundedMultilinear R Rabs Rabs k) (x : R) (vs : Fin 1 -> R)
  : fdb_bml_term Rabs Rabs Rabs f Df Dg (sp_new sp_nil) x vs
    = Dg 1%nat (f x) (fun b => Df (length (sp_blocks (sp_new sp_nil) b)) x
                                 (fun i => vs (list_fam (sp_blocks (sp_new sp_nil) b) i)))
  := idpath.
