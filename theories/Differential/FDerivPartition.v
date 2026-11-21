(** The derivative, in operator norm, of a composite of bounded
    multilinear maps along a set partition. For a partition [p] of
    [Fin n] into [k] blocks, Functional/BoundedMultilinearPartition
    composes a [k]-linear [Q] with one [|B_b|]-linear [P b] per block. The
    composite is bounded multilinear with norm at most [‖Q‖ Π_b ‖P b‖]
    ([bml_part_comp], [bml_part_comp_norm_le]). If [Q] and each [P b]
    depend differentiably on [y], then so does the composite, with the
    product rule's derivative
    [h ↦ (Q' h) ∘ P + Σ_b Q ∘ (P with P b replaced by P b' h)]
    ([fderiv_part_comp]).

    The proof fixes [P] and reads the composite as a bounded linear map
    of [Q] ([part_comp_op]); that map is multilinear and bounded in [P]
    ([ismultilinear_part_comp_op], [ml_bounded_part_comp_op]). The
    product rule of Differential/FDerivMultilinear differentiates it in
    [P], and the bilinear product rule adds [Q].

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Written here. It is the step of the induction in Hardy's proof of
    Proposition 1, in "Combinatorics of Partial Derivatives", Electron.
    J. Combin. 13 (2006) #R1, arXiv math/0601149v1, section 3, with
    multilinear maps in place of Hardy's products of scalar partial
    derivatives; Hardy states the formula for scalar functions only.

    Contents:
    1. The composite as a bounded multilinear map
    2. The composite as a function of its inner maps
    3. The derivative
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets List Update Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Combinatorics Require Import ListSum SetPartition.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Tensor Require Import Multilinear.
From Quince.Algebra Require Import Module.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear BoundedLinearSpace
  BoundedMultilinear BoundedMultilinearSpace BoundedMultilinearPartition.
From Quince.Differential Require Import FDeriv FDerivBilinear FDerivMultilinear.

Local Open Scope hierarchy_scope.

Section Partition.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {E F G : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{Plus G, Zero G, Neg G, Scalar R G} (nE : E -> R) (nF : F -> R) (nG : G -> R)
    {hE : IsNormedModule E Rabs nE} {hF : IsNormedModule F Rabs nF}
    {hG : IsNormedModule G Rabs nG}.
  Context {n k : nat} (p : SetPart n k).

  Local Notation Lk := (BoundedMultilinear R nF nG k).
  Local Notation Ln := (BoundedMultilinear R nE nG n).
  Local Notation LP b := (BoundedMultilinear R nE nF (length (sp_blocks p b))).

  (** * 1. The composite as a bounded multilinear map *)

  Global Instance isboundedmultilinear_part_comp (Q : Lk) (P : forall b, LP b)
    : IsBoundedMultilinear (K := R) nE nG (ml_part_comp p Q (fun b => P b)).
  Proof.
    constructor.
    - exact (ismultilinear_part_comp p Q (fun b => P b) (fun b => _)).
    - refine (tr (_; (_, part_comp_le nE nF nG p Q P))).
      exact (Rmult_le_pos _ _ (bml_norm_nonneg _ _ _ Q)
               (prod_fin_nonneg_of _ _ (fun b => bml_norm_nonneg _ _ _ (P b)))).
  Qed.

  Definition bml_part_comp (Q : Lk) (P : forall b, LP b) : Ln
    := Build_BoundedMultilinear nE nG n (ml_part_comp p Q (fun b => P b)) _.

  Lemma bml_part_comp_norm_le (Q : Lk) (P : forall b, LP b)
    : bml_norm nE nG (bml_part_comp Q P)
      ≤ bml_norm nF nG Q * prod_fin k (fun b => bml_norm nE nF (P b)).
  Proof.
    refine (bml_norm_least nE nG n (bml_part_comp Q P) _ _ (part_comp_le nE nF nG p Q P)).
    exact (Rmult_le_pos _ _ (bml_norm_nonneg _ _ _ Q)
             (prod_fin_nonneg_of _ _ (fun b => bml_norm_nonneg _ _ _ (P b)))).
  Qed.

  (** * 2. The composite as a function of its inner maps *)

  Global Instance isboundedlinear_part_comp_op (P : forall b, LP b)
    : IsBoundedLinear (K := R) (bml_norm nF nG) (bml_norm nE nG)
        (fun Q : Lk => bml_part_comp Q P).
  Proof.
    constructor.
    - constructor; intros; refine (path_bounded_multilinear Rabs _ _ _ _ _ (fun vs => _));
        reflexivity.
    - refine (tr (prod_fin k (fun b => bml_norm nE nF (P b)); (_, fun Q => _))).
      + exact (prod_fin_nonneg_of _ _ (fun b => bml_norm_nonneg _ _ _ (P b))).
      + refine (Rle_rewrite_r _ (bml_part_comp_norm_le Q P)). cring_paths.
  Qed.

  (** For fixed inner maps, the composite is bounded linear in [Q]. *)
  Definition part_comp_op (P : forall b, LP b)
    : BoundedLinear R (bml_norm nF nG (k := k)) (bml_norm nE nG (k := n))
    := Build_BoundedLinear _ _ (fun Q => bml_part_comp Q P) _.

  (** Evaluating an updated family of maps updates the family of values. *)
  Lemma eval_update_dep {I : Type} `{DecidablePaths I} {T : I -> Type} {A : Type}
    (g : forall c, T c -> A) (P : forall c, T c) (b : I) (X : T b)
    : (fun c => g c (update P b X c)) = update (fun c => g c (P c)) b (g b X).
  Proof.
    apply path_forall. intro c. unfold update.
    destruct (dec_paths b c) as [q | _]; [destruct q|]; reflexivity.
  Qed.

  Global Instance ismultilinear_part_comp_op
    : IsMultilinear (R := R) (M := fun b => LP b) part_comp_op.
  Proof.
    constructor.
    - intros P b X Y.
      refine (path_bounded_linear Rabs _ _ _ _ (fun Q => _)).
      refine (path_bounded_multilinear Rabs _ _ _ _ _ (fun vs => _)).
      set (g := fun c (S : LP c) => S (fun j => vs (list_fam (sp_blocks p c) j))).
      refine (ap Q (eval_update_dep g P b (X + Y)) @ _
              @ ap011 plus (ap Q (eval_update_dep g P b X))^ (ap Q (eval_update_dep g P b Y))^).
      exact (multilinear_plus (fun c => g c (P c)) b (g b X) (g b Y)).
    - intros P b c X.
      refine (path_bounded_linear Rabs _ _ _ _ (fun Q => _)).
      refine (path_bounded_multilinear Rabs _ _ _ _ _ (fun vs => _)).
      set (g := fun d (S : LP d) => S (fun j => vs (list_fam (sp_blocks p d) j))).
      refine (ap Q (eval_update_dep g P b (scalar c X)) @ _
              @ ap (scalar c) (ap Q (eval_update_dep g P b X))^).
      exact (multilinear_scalar (fun d => g d (P d)) b c (g b X)).
  Qed.

  Lemma ml_bounded_part_comp_op
    : ml_bounded (fun b => bml_norm nE nF (k := length (sp_blocks p b)))
        (bl_norm (bml_norm nF nG (k := k)) (bml_norm nE nG (k := n))) part_comp_op.
  Proof.
    refine (tr (1; (Rlt_le_incl _ _ Rlt_0_1, fun P => _))).
    refine (bl_norm_least _ _ _ _ _ (fun Q => _)).
    - exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_1)
               (prod_fin_nonneg_of _ _ (fun b => bml_norm_nonneg _ _ _ (P b)))).
    - refine (Rle_rewrite_r _ (bml_part_comp_norm_le Q P)). cring_paths.
  Qed.

  (** * 3. The derivative *)

  Context {D : Type} `{Plus D, Zero D, Neg D, Scalar R D} (nD : D -> R)
    {hD : IsNormedModule D Rabs nD}.

  Theorem fderiv_part_comp (Q : D -> Lk) (P : forall b, D -> LP b) (x : D)
    (A : D -> Lk) (B : forall b, D -> LP b)
    (hQ : HasFDerivAt nD (bml_norm nF nG) Q x A)
    (hP : forall b, HasFDerivAt nD (bml_norm nE nF) (P b) x (B b))
    : HasFDerivAt nD (bml_norm nE nG) (fun y => bml_part_comp (Q y) (fun b => P b y)) x
        (fun h => bml_part_comp (A h) (fun b => P b x)
                  + sum_fin k (fun b => bml_part_comp (Q x)
                                          (update (fun c => P c x) b (B b h)))).
  Proof.
    pose proof (fderiv_multilinear nD k (fun b => bml_norm nE nF) _ part_comp_op
                  ml_bounded_part_comp_op P B x hP) as h1.
    pose proof (fderiv_mult_bilinear
                  (bl_norm (bml_norm nF nG (k := k)) (bml_norm nE nG (k := n)))
                  (bml_norm nF nG) (bml_norm nE nG)
                  (fun (T : BoundedLinear R (bml_norm nF nG (k := k)) (bml_norm nE nG (k := n)))
                       (Q' : Lk) => T Q')
                  (IsBilinear0 := isbilinear_bl_eval _ _) (bl_eval_bounded _ _) nD
                  _ Q x _ A h1 hQ) as h2.
    refine (fderiv_ext _ _ _ _ _ _ _ (fun _ => idpath) (fun h => _) h2).
    apply ap.
    exact (sum_fin_hom (fun T : BoundedLinear R (bml_norm nF nG (k := k))
                                  (bml_norm nE nG (k := n)) => T (Q x))
             idpath (fun _ _ => idpath) k _).
  Qed.
End Partition.

(** * 4. Examples *)

Section Examples.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {E F G : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{Plus G, Zero G, Neg G, Scalar R G} (nE : E -> R) (nF : F -> R) (nG : G -> R)
    {hE : IsNormedModule E Rabs nE} {hF : IsNormedModule F Rabs nF}
    {hG : IsNormedModule G Rabs nG}.
  Context {n k : nat} (p : SetPart n k).

  (** The bundled composite computes as the composite. *)
  Example bml_part_comp_at (Q : BoundedMultilinear R nF nG k)
    (P : forall b, BoundedMultilinear R nE nF (length (sp_blocks p b))) (vs : Fin n -> E)
    : bml_part_comp nE nF nG p Q P vs
      = Q (fun b => P b (fun j => vs (list_fam (sp_blocks p b) j)))
    := idpath.

  (** [part_comp_op P] sends [Q] to the composite. *)
  Example part_comp_op_at (Q : BoundedMultilinear R nF nG k)
    (P : forall b, BoundedMultilinear R nE nF (length (sp_blocks p b)))
    : part_comp_op nE nF nG p P Q = bml_part_comp nE nF nG p Q P
    := idpath.
End Examples.
