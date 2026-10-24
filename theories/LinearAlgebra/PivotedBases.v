(** Bases of the kernel and the image of a pivoted matrix. Peel the
    last column, as LinearSystem's [pivoted_solvable] does. If row [r]
    leads there, the first columns have [r] pivots and their image
    vanishes from row [r] on, so the last unknown of a kernel vector is
    [0], and the last column, non-zero at row [r], is independent of
    their image: the kernel's basis is the first columns', extended by
    [0], and the image's gains the last column. If no row leads there,
    the column [c] is [U' w] for the first columns [U'], so the image
    is theirs, and the kernel gains [(w, −1)]. The two counts add to
    the number of columns at every step. Bases and counts are
    computed.
    Original over section 11's Echelon, LinearSystem and Dimension; the
    statements are those of Treil, Linear Algebra Done Wrong (version of
    2017-09-04), chapter 2, section 7 (pp. 59-64), bases of the column
    space and the null space from the echelon form, whose proofs (by
    pivot and free columns) are not followed.
    Contents:
    1. Families on [Fin (S k)]
    2. The last column
    3. A leading last column
    4. A free last column
    5. The bases
    Layer: LinearAlgebra.
    Dependencies: VectorSpace, Echelon, LinearSystem, Dimension;
    Combinatorics FinSearch; Algebra KernelImage, Module, ModuleHom,
    FreeModule, FreeModuleRec, Matrix, MatrixRing, CRingTactic;
    Hierarchy Operations, Notations, Monoid, Group, Ring, Field,
    DecField, FinNat, FinSets; HoTT Basics, Types, Truncations,
    Spaces.Nat.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat Operations Notations
  Monoid Group Ring Field DecField.
From Quince.Combinatorics Require Import FinSearch.
From Quince.Algebra Require Import KernelImage Module ModuleHom FreeModule FreeModuleRec Matrix
  MatrixRing CRingTactic.
From Quince.LinearAlgebra Require Import VectorSpace Echelon LinearSystem Dimension.

Local Open Scope hierarchy_scope.

(** * 1. Families on [Fin (S k)] *)

Definition fin_snoc {X : Type} {k : nat} (f : Fin k -> X) (x : X) : Fin (S k) -> X
  := fun j => match j with inl j => f j | inr _ => x end.

Example fin_snoc_last {X : Type} {k : nat} (f : Fin k -> X) (x : X)
  : fin_snoc f x (inr tt) = x := idpath.

Section PivotedBases.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  Lemma fin_snoc_eta {X : Type} {k : nat} (f : Fin (S k) -> X)
    : fin_snoc (fun j => f (inl j)) (f (inr tt)) = f.
  Proof. apply path_forall; intros [j | []]; reflexivity. Qed.

  Lemma fvec_rec_snoc {n k : nat} (f : Fin k -> fvec (R := F) n) (y : fvec n) (c : fvec (S k))
    : fvec_rec (S k) (fin_snoc f y) c = fvec_rec k f (fun j => c (inl j)) + scalar (c (inr tt)) y.
  Proof. reflexivity. Qed.

  (** Extending vectors by [0] commutes with combining them. *)
  Lemma fvec_rec_ext0 {n d : nat} (us : Fin d -> fvec (R := F) n) (c : fvec d)
    : fvec_rec d (fun a => fin_snoc (us a) 0) c = fin_snoc (fvec_rec d us c) 0.
  Proof.
    refine ((matrix_apply_columns (fun i a => fin_snoc (us a) 0 i) c)^ @ _
              @ ap (fun v => fin_snoc v 0) (matrix_apply_columns (fun i a => us a i) c)).
    apply path_forall; intros [j | []]; [reflexivity |].
    exact (sum_fin_vanish d _ (fun a => ring_mult_0_l _)).
  Qed.

  Lemma lin_indep_ext0 {n d : nat} (us : Fin d -> fvec (R := F) n) (b : lin_indep (R := F) us)
    : lin_indep (R := F) (fun a => fin_snoc (us a) 0).
  Proof.
    intros c z. apply b. apply path_forall; intro j.
    exact (ap10 ((fvec_rec_ext0 us c)^ @ z) (inl j)).
  Qed.

  Lemma mult_zero_nonzero (a b : F) (nb : b <> 0) (z : b * a = 0) : a = 0.
  Proof. exact (decfield_div_unique b 0 a nb z @ ring_mult_0_l _). Qed.

  (** A pivoted matrix sends every vector into the rows above [p]. *)
  Lemma pivoted_apply_zero {m n : nat} (A : matrix (R := F) m n) (p : nat) `{!IsPivoted A p}
    (x : fvec n) (i : Fin m) (q : (p <= fin_to_nat i)%nat) : matrix_apply A x i = 0.
  Proof.
    apply sum_fin_vanish; intro l.
    exact (ap (fun y => y * x l) (pivoted_zero i q l) @ ring_mult_0_l _).
  Qed.

  (** * 2. The last column *)

  Section LastColumn.

    Context {m n : nat} (U : matrix (R := F) m (S n)).

    Local Notation col := (matrix_col U (inr tt)).
    Local Notation U' := (matrix_init U).

    Lemma matrix_apply_last (v : fvec (S n))
      : matrix_apply U v = matrix_apply U' (fun j => v (inl j)) + scalar (v (inr tt)) col.
    Proof. apply path_forall; intro i. exact (ap (plus _) (cring_mult_comm _ _)). Qed.

    (** * 3. A leading last column *)

    Section Lead.

      Context (r : Fin m) (lr : is_leading (U r) (inr tt))
        (z : forall x i, (fin_to_nat r <= fin_to_nat i)%nat -> matrix_apply U' x i = 0)
        {d e : nat} (us : Fin d -> fvec n) (bu : is_basis (kernel (eB := 0) (matrix_apply U')) us)
        (xs : Fin e -> fvec m) (bx : is_basis (image (matrix_apply U')) xs).

      (** At row [r] only the last unknown counts. *)
      Lemma lead_last_zero (y : fvec m) (iy : image (matrix_apply U') y) (t : F)
        (h : (y + scalar t col) r = 0) : t = 0.
      Proof.
        strip_truncations. destruct iy as [x iy]. destruct iy.
        refine (mult_zero_nonzero t (U r (inr tt)) (fst lr) _).
        refine ((monoid_unit_l (op := plus) _)^ @ _ @ h).
        exact (ap (fun a => a + _) (z x r (leq_refl _))^ @ ap (plus _) (cring_mult_comm _ _)).
      Qed.

      Lemma lead_kernel_basis
        : is_basis (kernel (eB := 0) (matrix_apply U)) (fun a => fin_snoc (us a) 0).
      Proof.
        refine (lin_indep_ext0 us (fst bu), fun v => (_, _)).
        - intro k. unfold kernel in k. rewrite matrix_apply_last in k.
          pose proof (lead_last_zero _ (tr (_; idpath)) _ (ap10 k r)) as t0.
          rewrite t0, scalar_zero_l, (monoid_unit_r (op := plus)) in k.
          pose proof (fst (snd bu _) k) as s. strip_truncations. destruct s as [c s].
          refine (tr (c; fvec_rec_ext0 us c @ _)). refine (_ @ fin_snoc_eta v).
          exact (ap (fun y => fin_snoc y _) s @ ap (fin_snoc _) t0^).
        - intro s. strip_truncations. destruct s as [c s]. destruct s.
          unfold kernel. rewrite fvec_rec_ext0, matrix_apply_last. simpl.
          rewrite scalar_zero_l, (monoid_unit_r (op := plus)).
          exact (snd (snd bu _) (tr (c; idpath))).
      Qed.

      Lemma lead_image_basis : is_basis (image (matrix_apply U)) (fin_snoc xs col).
      Proof.
        split.
        - intros c k.
          pose proof (lead_last_zero _ (snd (snd bx _) (tr (_; idpath))) _ (ap10 k r)) as t0.
          rewrite fvec_rec_snoc in k.
          rewrite t0, scalar_zero_l, (monoid_unit_r (op := plus)) in k.
          pose proof (fst bx _ k) as c0. refine ((fin_snoc_eta c)^ @ _).
          apply path_forall; intros [j | []]; [exact (ap10 c0 j) | exact t0].
        - intro w. split; intro s; strip_truncations; destruct s as [v s].
          + pose proof (fst (snd bx (matrix_apply U' (fun j => v (inl j)))) (tr (_; idpath))) as s'.
            strip_truncations.
            destruct s' as [c s']. refine (tr (fin_snoc c (v (inr tt)); _)).
            exact (ap (fun y => y + _) s' @ (matrix_apply_last v)^ @ s).
          + pose proof (snd (snd bx (fvec_rec e xs (fun j => v (inl j)))) (tr (_; idpath))) as s'.
            strip_truncations.
            destruct s' as [x s']. refine (tr (fin_snoc x (v (inr tt)); _)).
            exact (matrix_apply_last _ @ ap (fun y => y + _) s' @ s).
      Qed.

    End Lead.

    (** * 4. A free last column *)

    Section Free.

      Context (w0 : fvec n) (hw : matrix_apply U' w0 = col)
        {d e : nat} (us : Fin d -> fvec n) (bu : is_basis (kernel (eB := 0) (matrix_apply U')) us)
        (xs : Fin e -> fvec m) (bx : is_basis (image (matrix_apply U')) xs).

      Local Notation kv := (fin_snoc w0 (- 1)).

      Lemma free_apply (v : fvec (S n))
        : matrix_apply U v
          = matrix_apply U' (((fun j => v (inl j)) : fvec n) + scalar (v (inr tt)) w0).
      Proof.
        refine (matrix_apply_last v @ _ @ (modulehom_plus (matrix_apply U') _ _)^).
        exact (ap (plus _) (ap (scalar _) hw^ @ (modulehom_scalar (matrix_apply U') _ _)^)).
      Qed.

      Lemma free_kernel_basis
        : is_basis (kernel (eB := 0) (matrix_apply U)) (fin_snoc (fun a => fin_snoc (us a) 0) kv).
      Proof.
        refine (_, fun v => (_, _)).
        - intros c k. rewrite fvec_rec_snoc, fvec_rec_ext0 in k.
          assert (t0 : c (inr tt) = 0).
          { pose proof (ap10 k (inr tt)) as k'. change (0 + c (inr tt) * (- 1) = 0) in k'.
            refine (_ @ ap neg k' @ group_inv_unit (op := plus)). cring_paths. }
          rewrite t0, scalar_zero_l, (monoid_unit_r (op := plus)) in k.
          pose proof (fst bu _ (path_forall _ _ (fun j => ap10 k (inl j)))) as c0.
          refine ((fin_snoc_eta c)^ @ _).
          apply path_forall; intros [j | []]; [exact (ap10 c0 j) | exact t0].
        - intro k. unfold kernel in k. rewrite free_apply in k.
          pose proof (fst (snd bu _) k) as s. strip_truncations. destruct s as [c s].
          refine (tr (fin_snoc c (- v (inr tt)); _)).
          rewrite fvec_rec_snoc, fvec_rec_ext0, s.
          apply path_forall; intros [j | []].
          + change ((v (inl j) + v (inr tt) * w0 j) + (- v (inr tt)) * w0 j = v (inl j)).
            cring_paths.
          + change (0 + (- v (inr tt)) * (- 1) = v (inr tt)). cring_paths.
        - intro s. strip_truncations. destruct s as [c s]. destruct s.
          unfold kernel. rewrite free_apply. refine (_ @ snd (snd bu _) (tr (fun j => c (inl j); idpath))).
          apply ap. rewrite fvec_rec_snoc, fvec_rec_ext0.
          apply path_forall; intro j.
          change ((fvec_rec d us (fun j1 => c (inl j1)) j + c (inr tt) * w0 j)
                  + (0 + c (inr tt) * (- 1)) * w0 j = fvec_rec d us (fun j1 => c (inl j1)) j).
          cring_paths.
      Qed.

      Lemma free_image_iff (y : fvec m)
        : image (matrix_apply U') y <-> image (matrix_apply U) y.
      Proof.
        split; intro s; strip_truncations; destruct s as [x s]; refine (tr (_; _)).
        - refine (_ @ s). exact (matrix_apply_last (fin_snoc x 0)
            @ ap (plus _) (scalar_zero_l _) @ monoid_unit_r (op := plus) _).
        - exact ((free_apply x)^ @ s).
      Qed.

    End Free.

  End LastColumn.

  (** * 5. The bases *)

  Record matrix_bases {m n : nat} (A : matrix (R := F) m n) := {
    mb_nullity : nat ;
    mb_rank : nat ;
    mb_sum : (mb_nullity + mb_rank = n)%nat ;
    mb_kernel : Fin mb_nullity -> fvec n ;
    mb_kernel_basis : is_basis (kernel (eB := 0) (matrix_apply A)) mb_kernel ;
    mb_image : Fin mb_rank -> fvec m ;
    mb_image_basis : is_basis (image (matrix_apply A)) mb_image }.

  Arguments mb_nullity {m n A}.
  Arguments mb_rank {m n A}.

  Definition pivoted_bases {m n : nat} (U : matrix (R := F) m n) (p : nat) `{!IsPivoted U p}
    : matrix_bases U.
  Proof.
    revert U p IsPivoted0. induction n as [| n IH]; intros U p hp.
    - refine (Build_matrix_bases _ _ U 0 0 idpath Empty_rec _ Empty_rec _);
        apply is_basis_zero; intro v; split; intro k.
      + exact (path_forall _ _ (fun j => Empty_rec j)).
      + exact (path_forall _ _ (fun i => idpath)).
      + strip_truncations. exact (k.2^ @ path_forall _ _ (fun i => idpath)).
      + exact (tr (0; k^ @ path_forall _ _ (fun i => idpath))).
    - destruct (search_fin _ (leading_last_dec U)) as [[r lr] | nl].
      + destruct (IH (matrix_init U) (fin_to_nat r) (pivoted_init_last U p r lr))
          as [d e s us bu xs bx].
        pose proof (pivoted_apply_zero _ _ (IsPivoted0 := pivoted_init_last U p r lr)) as z.
        exact (Build_matrix_bases _ _ U d (S e) (nat_add_succ_r _ _ @ ap S s) _
                 (lead_kernel_basis U r lr z us bu) _ (lead_image_basis U r lr z xs bx)).
      + pose proof (pivoted_init_nolast U p nl).
        destruct (IH (matrix_init U) p _) as [d e s us bu xs bx].
        destruct (pivoted_solvable (matrix_init U) p (matrix_col U (inr tt))
                    (fun i q => pivoted_zero (A := U) i q (inr tt))) as [w0 hw].
        refine (Build_matrix_bases _ _ U (S d) e (ap S s) _ (free_kernel_basis U w0 hw us bu) xs _).
        exact (is_basis_iff _ _ (free_image_iff U w0 hw) xs bx).
  Defined. (* data: the bases and their counts are computed *)

End PivotedBases.
