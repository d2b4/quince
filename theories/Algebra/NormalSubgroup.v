(** Normal subgroups and cosets. Equations between words in a group are
    decided here by a normalising tactic: inverses are pushed through
    products and cancelled, composites associated to the right, and
    adjacent [x⁻¹ · x] and [x · x⁻¹] removed. A subgroup is normal when
    it is closed under conjugation [g · n · g⁻¹]. Kernels of
    homomorphisms, the trivial and the whole subgroup are normal, and in
    an abelian group every subgroup is. The coset relation
    [x ~ y := N (x⁻¹ · y)] of a subgroup is an equivalence relation, and
    when [N] is normal it is compatible with the operation and the
    inverse.

    Re-proved from Coq-HoTT Algebra.Groups.Subgroup ([IsNormalSubgroup],
    [isnormal_conj], [in_cosetL], [equiv_in_cosetL_symm],
    [in_cosetL_cong], [isnormal_trivial_subgroup],
    [isnormal_maximal_subgroup], the normality proof in [grp_kernel])
    onto the Quince tower; the normalising
    tactic original. Normality is defined by closure under conjugation,
    the hypothesis of upstream's [Build_IsNormalSubgroup'], where
    upstream's [IsNormalSubgroup] is [N (x · y) -> N (y · x)]; their
    equivalence [equiv_isnormal_conjugate] is not stated. [isnormal_conj]
    is its one direction [N n -> N (g · n · g⁻¹)], [equiv_in_cosetL_symm]
    is symmetry ([coset_symm]), and [in_cosetL_cong] is split into the
    one-sided [coset_op_l] and [coset_op_r]. [in_cosetL_unit] is not
    stated here.

    Contents:
    1. Normalising group words
    2. Normal subgroups
    3. The coset relation

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.Subgroup; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1382 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage.

(** * 1. Normalising group words *)

Section Words.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Lemma group_assoc_r (x y z : A) : op (op x y) z = op x (op y z).
  Proof. exact (sg_assoc x y z)^. Qed.

  Lemma group_cancel_inv_l (x k : A) : op (inv x) (op x k) = k.
  Proof. exact (sg_assoc _ _ _ @ ap (fun w => op w k) (group_inv_l x) @ monoid_unit_l k). Qed.

  Lemma group_cancel_inv_r (x k : A) : op x (op (inv x) k) = k.
  Proof. exact (sg_assoc _ _ _ @ ap (fun w => op w k) (group_inv_r x) @ monoid_unit_l k). Qed.

End Words.

Ltac group_normalise op e inv :=
  repeat first
    [ rewrite (group_inv_op (op := op) (unit := e) (inv := inv))
    | rewrite (group_inv_inv (op := op) (unit := e) (inv := inv))
    | rewrite (group_inv_unit (op := op) (unit := e) (inv := inv))
    | rewrite (group_assoc_r (op := op) (e := e) (inv := inv))
    | rewrite (group_cancel_inv_l (op := op) (e := e) (inv := inv))
    | rewrite (group_cancel_inv_r (op := op) (e := e) (inv := inv))
    | rewrite (group_inv_l (op := op) (unit := e) (inv := inv))
    | rewrite (group_inv_r (op := op) (unit := e) (inv := inv))
    | rewrite (monoid_unit_l (op := op) (unit := e))
    | rewrite (monoid_unit_r (op := op) (unit := e)) ].

Ltac group_paths op e inv := group_normalise op e inv; reflexivity.

Section Normal.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Example group_paths_example (x y : A)
    : inv (op x y) = op (op (inv y) (op e (inv x))) e.
  Proof. group_paths op e inv. Qed.

  (** * 2. Normal subgroups *)

  Class IsNormalSubgroup (N : A -> Type) := {
    normal_subgroup :: IsSubgroup op e inv N ;
    normal_conj : forall g n : A, N n -> N (op g (op n (inv g))) }.

  Arguments normal_conj N {_} g n _.

  Global Instance isnormal_trivial : IsNormalSubgroup (fun x => x = e).
  Proof.
    srefine (Build_IsNormalSubgroup _ _ _).
    intros g n p. rewrite p. group_paths op e inv.
  Qed.

  Global Instance isnormal_whole : IsNormalSubgroup (fun _ => Unit)
    := Build_IsNormalSubgroup _ _ (fun _ _ _ => tt).

  Definition isnormal_abelian `{!IsAbGroup op e inv} (N : A -> Type) `{!IsSubgroup op e inv N}
    : IsNormalSubgroup N.
  Proof.
    srefine (Build_IsNormalSubgroup _ _ _).
    intros g n p. refine (transport N _ p).
    rewrite (abgroup_comm n (inv g)). group_paths op e inv.
  Qed.

End Normal.

Arguments IsNormalSubgroup {A} op e inv N.
Arguments normal_conj {A op e inv} N {_} g n _.

Global Instance isnormal_kernel_hom {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
  {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opA eA invA} `{!IsGroup opB eB invB}
  (f : A -> B) `{!IsGroupHom opA opB f}
  : IsNormalSubgroup opA eA invA (kernel (eB := eB) f).
Proof.
  constructor.
  - exact _.
  - intros g n p. unfold kernel in *.
    rewrite (grouphom_op f), (grouphom_op f), (grouphom_inv f), p. group_paths opB eB invB.
Qed.

(** * 3. The coset relation *)

Section Cosets.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (N : A -> Type) `{!IsSubgroup op e inv N}.

  Definition coset (x y : A) : Type := N (op (inv x) y).

  Lemma coset_refl (x : A) : coset x x.
  Proof. unfold coset. rewrite group_inv_l. exact (subgroup_unit N). Qed.

  Lemma coset_symm (x y : A) : coset x y -> coset y x.
  Proof.
    unfold coset. intro p. refine (transport N _ (subgroup_inv N _ p)). group_paths op e inv.
  Qed.

  Lemma coset_trans (x y z : A) : coset x y -> coset y z -> coset x z.
  Proof.
    unfold coset. intros p q. refine (transport N _ (subgroup_op N _ _ p q)). group_paths op e inv.
  Qed.

  Context `{!IsNormalSubgroup op e inv N}.

  Lemma coset_op_l (x x' y : A) : coset x x' -> coset (op x y) (op x' y).
  Proof.
    unfold coset. intro p. refine (transport N _ (normal_conj N (inv y) _ p)). group_paths op e inv.
  Qed.

  Lemma coset_op_r (x y y' : A) : coset y y' -> coset (op x y) (op x y').
  Proof. unfold coset. intro p. refine (transport N _ p). group_paths op e inv. Qed.

  Lemma coset_inv (x x' : A) : coset x x' -> coset (inv x) (inv x').
  Proof.
    unfold coset. intro p.
    refine (transport N _ (normal_conj N x _ (subgroup_inv N _ p))). group_paths op e inv.
  Qed.

End Cosets.

Global Instance reflexive_coset {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (N : A -> Type) `{!IsSubgroup op e inv N}
  : Reflexive (coset (op := op) (inv := inv) N)
  := coset_refl N.

Global Instance symmetric_coset {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (N : A -> Type) `{!IsSubgroup op e inv N}
  : Symmetric (coset (op := op) (inv := inv) N)
  := coset_symm N.

Global Instance transitive_coset {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (N : A -> Type) `{!IsSubgroup op e inv N}
  : Transitive (coset (op := op) (inv := inv) N)
  := coset_trans N.

Global Instance ishprop_coset {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  (N : A -> Type) `{!IsSubgroup op e inv N} (x y : A)
  : IsHProp (coset (op := op) (inv := inv) N x y)
  := @subgroup_hprop A op e inv N _ (op (inv x) y).
