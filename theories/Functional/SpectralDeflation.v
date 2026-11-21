(** Deflating a self-adjoint map by one eigenpair. For a map [S], a
    vector [e] and a real [c], [deflate S e c] sends [f] to
    [S f − c ⟨f, e⟩ e]. When [(e, c)] is a top eigenpair of [S]
    ([IsTopEigen]: [S e = c e], [e] a unit vector unless [c = 0], in
    which case [e = 0], and [‖S f‖ ≤ |c| ‖f‖] for all [f]), the deflated
    map is again linear and self-adjoint, kills [e] ([deflate_kills]),
    keeps the vectors [S] kills and that are orthogonal to [e]
    ([deflate_kernel]), and is bounded by [|c|] ([deflate_bound]), so
    its own top eigenvalue is no larger ([top_eigen_decrease]).
    [IsSpectralStage] names the maps to which this applies: linear,
    compact and self-adjoint.

    Written here. It stands in for Axler, *Measure, Integration & Real
    Analysis* (2020), 10.102, p. 327: the orthogonal complement of an
    invariant subspace of a self-adjoint operator is invariant, and the
    restriction to it is self-adjoint. No subspace is formed here:
    [deflate S e c] agrees with [S] on [e^⊥] and is [0] on [e], and it is
    a map on the whole space. Excluded middle decides [c = 0].

    Contents:
    1. Deflation and top eigenpairs
    2. Linearity, self-adjointness and the bound
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Functional Require Import CompactOperator.
From Quince.Functional Require Import SelfAdjoint.

Local Open Scope hierarchy_scope.

Section Deflation.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Local Notation nrm := (inner_norm ip).

  (** * 1. Deflation and top eigenpairs *)

  (** [f ↦ S f − c ⟨f, e⟩ e]. *)
  Definition deflate (S : V -> V) (e : V) (c : R) : V -> V
    := fun f => S f - scalar (c * ip f e) e.

  (** [(e, c)] is an eigenpair of [S] with [|c|] a bound for [S]; [e] is
      a unit vector, or [0] when [c] is. *)
  Definition IsTopEigen (S : V -> V) (e : V) (c : R) : Type
    := (S e = scalar c e) * (c <> 0 -> nrm e = 1) * (c = 0 -> e = 0)
       * (forall f, nrm (S f) ≤ Rabs c * nrm f).

  (** The identity, with a unit vector and the eigenvalue [1]. *)
  Lemma istopeigen_idmap (e : V) (he : nrm e = 1) : IsTopEigen idmap e 1.
  Proof.
    pose proof (inner_module (ip := ip)).
    refine (((_, fun _ => he), fun z => _), fun f => _).
    - exact (scalar_one e)^.
    - elim (R1_neq_R0 z).
    - refine (Rle_rewrite_r _ (Rle_refl _)). rewrite (Rabs_right _ Rle_0_1). cring_paths.
  Qed.

  (** A linear compact self-adjoint map. *)
  Definition IsSpectralStage (S : V -> V) : Type
    := IsModuleHom (R := R) S * IsCompactOperator nrm nrm S * IsSelfAdjoint ip S.

  (** * 2. Linearity, self-adjointness and the bound *)

  Local Ltac inner_expand ip := rewrite ?(inner_plus_l ip), ?(inner_plus_r ip),
    ?(inner_neg_l ip), ?(inner_neg_r ip), ?(inner_scalar_l ip), ?(inner_scalar_r ip).

  Lemma ismodulehom_deflate (S : V -> V) `{!IsModuleHom (R := R) S} (e : V) (c : R)
    : IsModuleHom (R := R) (deflate S e c).
  Proof.
    pose proof (inner_module (ip := ip)). unfold deflate. srapply Build_IsModuleHom.
    - intros x y. cbn beta.
      rewrite (modulehom_plus (R := R) S), (inner_plus_l ip),
        <- (abgroup_minus_interchange (op := plus)).
      apply ap. apply ap. rewrite <- (scalar_plus_l (R := R)).
      apply (ap (fun r => scalar r e)). cring_paths.
    - intros r x. cbn beta.
      rewrite (modulehom_scalar (R := R) S), (inner_scalar_l ip), (scalar_plus_r (R := R)),
        (scalar_neg_r (R := R)), <- (scalar_mult (R := R)).
      apply ap. apply ap. apply (ap (fun s => scalar s e)). cring_paths.
  Qed.

  Lemma selfadjoint_deflate (S : V -> V) (sS : IsSelfAdjoint ip S) (e : V) (c : R)
    : IsSelfAdjoint ip (deflate S e c).
  Proof.
    intros u v. unfold deflate. inner_expand ip. rewrite (sS u v), (inner_sym ip e v).
    cring_paths.
  Qed.

  (** For an eigenpair, deflating is composing with [f ↦ f − ⟨f, e⟩ e]. *)
  Lemma deflate_compose (S : V -> V) `{!IsModuleHom (R := R) S} (e : V) (c : R)
      (hS : S e = scalar c e) (f : V)
    : deflate S e c f = S (f - scalar (ip f e) e).
  Proof.
    pose proof (inner_module (ip := ip)). unfold deflate.
    rewrite (modulehom_minus (R := R) S), (modulehom_scalar (R := R) S), hS,
      <- (scalar_mult (R := R)).
    apply ap. apply ap. apply (ap (fun s => scalar s e)). cring_paths.
  Qed.

  (** Removing the component along a unit vector does not raise the norm. *)
  Lemma norm_remove_component (e f : V) (he : nrm e = 1)
    : nrm (f - scalar (ip f e) e) ≤ nrm f.
  Proof.
    apply le_of_square_le; [exact (inner_norm_nonneg ip _) |].
    rewrite !(inner_norm_square ip). inner_expand ip.
    rewrite (inner_sym ip e f), <- (inner_norm_square ip e), he.
    pose proof (square_nonneg (ip f e)). linarith.
  Qed.

  (** With [c = 0] nothing is removed. *)
  Lemma deflate_zero_coeff (S : V -> V) (e f : V) : deflate S e 0 f = S f.
  Proof.
    pose proof (inner_module (ip := ip)). unfold deflate.
    refine (ap (fun x => S f - x) (ap (fun r => scalar r e) (_ : 0 * ip f e = 0)
                                    @ scalar_zero_l e) @ _).
    - cring_paths.
    - rewrite (group_inv_unit (op := plus) (unit := zero)). exact (monoid_unit_r _).
  Qed.

  (** The deflated map is bounded by [|c|]. *)
  Lemma deflate_bound (S : V -> V) `{!IsModuleHom (R := R) S} (e : V) (c : R)
      (t : IsTopEigen S e c) (f : V)
    : nrm (deflate S e c f) ≤ Rabs c * nrm f.
  Proof.
    destruct t as [[[hS hu] hz] hb].
    destruct (LEM (c = 0) _) as [z | nz].
    - rewrite z, deflate_zero_coeff, <- z. exact (hb f).
    - rewrite (deflate_compose S e c hS f).
      exact (Rle_trans _ _ _ (hb _)
               (Rmult_le_compat_l _ _ _ (Rabs_pos c) (norm_remove_component e f (hu nz)))).
  Qed.

  (** The deflated map kills [e]. *)
  Lemma deflate_kills (S : V -> V) `{!IsModuleHom (R := R) S} (e : V) (c : R)
      (t : IsTopEigen S e c)
    : deflate S e c e = 0.
  Proof.
    pose proof (inner_module (ip := ip)). destruct t as [[[hS hu] hz] hb].
    rewrite (deflate_compose S e c hS e).
    refine (ap S (_ : e - scalar (ip e e) e = 0) @ modulehom_zero (R := R) S).
    destruct (LEM (c = 0) _) as [z | nz].
    - rewrite (hz z), (scalar_zero_r (R := R)). exact (group_inv_r (op := plus) _).
    - rewrite <- (inner_norm_square ip e), (hu nz), (Rmult_1_l 1), (scalar_one e).
      exact (group_inv_r (op := plus) _).
  Qed.

  (** A top eigenvector of a self-adjoint [S] is orthogonal to what [S]
      kills. *)
  Lemma top_orthogonal (S : V -> V) (sS : IsSelfAdjoint ip S) (e : V) (c : R)
      (t : IsTopEigen S e c) (x : V) (hx : S x = 0)
    : ip e x = 0.
  Proof.
    destruct t as [[[hS hu] hz] hb].
    destruct (LEM (c = 0) _) as [z | nz].
    - rewrite (hz z). exact (inner_zero_l ip x).
    - assert (h : c * ip e x = 0).
      { rewrite <- (inner_scalar_l ip), <- hS, (sS e x), hx. exact (inner_zero_r ip e). }
      refine ((_ : ip e x = / c * (c * ip e x)) @ ap (fun r => / c * r) h @ _); cfield_paths.
      all: exact nz.
  Qed.

  (** The deflated map still kills what [S] kills orthogonally to [e]. *)
  Lemma deflate_kernel (S : V -> V) (e : V) (c : R) (x : V) (hx : S x = 0) (hxe : ip x e = 0)
    : deflate S e c x = 0.
  Proof.
    pose proof (inner_module (ip := ip)). unfold deflate.
    assert (z : c * ip x e = 0) by (rewrite hxe; cring_paths).
    rewrite hx, z, (scalar_zero_l e). exact (group_inv_r (op := plus) _).
  Qed.

  (** The next top eigenvalue is no larger. *)
  Lemma top_eigen_decrease (S : V -> V) `{!IsModuleHom (R := R) S} (e : V) (c : R)
      (t : IsTopEigen S e c) (e' : V) (c' : R) (t' : IsTopEigen (deflate S e c) e' c')
    : Rabs c' ≤ Rabs c.
  Proof.
    destruct t' as [[[hS' hu'] hz'] hb'].
    destruct (LEM (c' = 0) _) as [z | nz].
    - rewrite z, Rabs_R0. exact (Rabs_pos c).
    - pose proof (deflate_bound S e c t e') as d.
      rewrite hS', (inner_norm_scalar ip), (hu' nz) in d.
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ d)); cring_paths.
  Qed.

  (** * 3. Examples *)

  (** Deflating the identity along a unit vector kills it. *)
  Example deflate_idmap_kills (e : V) (he : nrm e = 1) : deflate idmap e 1 e = 0
    := deflate_kills idmap e 1 (istopeigen_idmap e he).

  (** The zero map is linear, compact and self-adjoint. *)
  Example isspectralstage_zero : IsSpectralStage (fun _ => 0).
  Proof.
    pose proof (inner_module (ip := ip)).
    assert (m : IsModuleHom (R := R) (fun _ : V => 0 : V)).
    { srapply Build_IsModuleHom.
      - intros x y. exact (monoid_unit_l 0)^.
      - intros r x. exact (scalar_zero_r r)^. }
    exact ((m, iscompact_zero_map nrm nrm), fun u v => inner_zero_l ip v @ (inner_zero_r ip u)^).
  Qed.

End Deflation.
