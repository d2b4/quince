(** The free algebra on a type. Over a commutative ring [R], the free
    module on the words [list S] carries the multiplication that
    concatenates words, [w · w' = w ++ w'], extended bilinearly: for a
    word [w], left multiplication by [w] is the homomorphism sending
    [w'] to [w ++ w'], and [x · y] applies to [y] the homomorphism
    induced from [x] by [w ↦ (w · -)]. It is linear in [x] by
    construction and in [y] on each formal sum; associativity and the
    unit laws reduce to words, where they are those of concatenation.
    So [R⟨S⟩] is an [R]-algebra, the monoid algebra of the free monoid.
    Its universal property: a map [f : S -> A] into an [R]-algebra
    extends uniquely to an algebra homomorphism [R⟨S⟩ -> A], sending a
    word to the product of the images of its letters.

    Original, over [Tensor/FreeModuleOn]; Mathlib [FreeAlgebra] and
    [FreeAlgebra.lift] read for the statement shapes (there a quotient of
    a free magma algebra, here the free module on words).

    Contents:
    1. The multiplication
    2. The algebra laws
    3. The universal property
    4. Examples

    Layer: Tensor.
    Dependencies: FreeModuleOnRec, FreeModuleOn, FormalSum; Algebra
    AlgebraOver, AbHom, RingHom, ModuleHom, Module; Hierarchy Operations,
    Notations, Monoid, Group, Ring; HoTT Basics, Types, Colimits.Quotient,
    Spaces.List.Core, Spaces.List.Theory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring.
From Quince.Algebra Require Import Module ModuleHom RingHom AbHom AlgebraOver.
From Quince.Tensor Require Import FormalSum FreeModuleOn FreeModuleOnRec.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The multiplication *)

Section FreeAlgebra.

  Context {R : Type} `{IsCommutativeRing R} (S : Type).

  Local Notation F := (fm_carrier (R := R) (list S)).

  Definition fa_word (w : list S) : F := fm_gen (list S) w.

  Definition fa_lmul_word (w : list S) : F -> F := fm_rec (list S) (fun w' => fa_word (w ++ w')).

  Global Instance ismodulehom_fa_lmul_word (w : list S) : IsModuleHom (R := R) (fa_lmul_word w)
    := ismodulehom_fm_rec _ _.

  Global Instance mult_fa : Mult F := fun x y => fm_rec (list S) (fun w => fa_lmul_word w y) x.

  Global Instance one_fa : One F := fa_word nil.

  Global Instance ismodulehom_fa_mult_r (y : F) : IsModuleHom (R := R) (fun x : F => x * y)
    := ismodulehom_fm_rec _ _.

  Lemma fa_word_mult (w : list S) (y : F) : fa_word w * y = fa_lmul_word w y.
  Proof. exact (fm_rec_gen (list S) _ w). Qed.

  Lemma fa_word_mult_word (w w' : list S) : fa_word w * fa_word w' = fa_word (w ++ w').
  Proof. rewrite fa_word_mult. exact (fm_rec_gen (list S) _ w'). Qed.

  Global Instance ismodulehom_fa_mult_l (x : F) : IsModuleHom (R := R) (fun y : F => x * y).
  Proof.
    constructor.
    - intros y y'. revert x; srapply Quotient_ind_hprop; intro l.
      change (fs_eval (list S) (fun w => fa_lmul_word w (y + y')) l
              = fs_eval (list S) (fun w => fa_lmul_word w y) l
                + fs_eval (list S) (fun w => fa_lmul_word w y') l).
      induction l as [| [a w] l IH]; cbn.
      + exact (monoid_unit_l 0)^.
      + rewrite IH, (modulehom_plus (fa_lmul_word w)), scalar_plus_r. exact (abgroup_interchange _ _ _ _).
    - intros r y. revert x; srapply Quotient_ind_hprop; intro l.
      change (fs_eval (list S) (fun w => fa_lmul_word w (scalar r y)) l
              = scalar r (fs_eval (list S) (fun w => fa_lmul_word w y) l)).
      induction l as [| [a w] l IH]; cbn.
      + exact (scalar_zero_r r)^.
      + rewrite IH, (modulehom_scalar (fa_lmul_word w)), scalar_plus_r, <- !scalar_mult,
          (cring_mult_comm a r).
        reflexivity.
  Qed.

  (** * 2. The algebra laws *)

  Theorem fa_mult_assoc (x y z : F) : x * (y * z) = (x * y) * z.
  Proof.
    revert x; refine (fm_hom_ext (list S) (fun x => x * (y * z)) (fun x => (x * y) * z) (fun w => _)).
    revert y; refine (fm_hom_ext (list S) (fun y => fa_word w * (y * z)) (fun y => (fa_word w * y) * z)
                        (fun w' => _)).
    rewrite fa_word_mult_word.
    revert z; refine (fm_hom_ext (list S) (fun z => fa_word w * (fa_word w' * z))
                        (fun z => fa_word (w ++ w') * z) (fun w'' => _)).
    rewrite !fa_word_mult_word. exact (ap fa_word (app_assoc w w' w'')).
  Qed.

  Theorem fa_mult_one_l (y : F) : 1 * y = y.
  Proof.
    revert y; refine (fm_hom_ext (list S) (fun y => 1 * y) idmap (fun w => _)).
    exact (fa_word_mult_word nil w).
  Qed.

  Theorem fa_mult_one_r (x : F) : x * 1 = x.
  Proof.
    revert x; refine (fm_hom_ext (list S) (fun x => x * 1) idmap (fun w => _)).
    exact (fa_word_mult_word w nil @ ap fa_word (app_nil w)).
  Qed.

  (** [Defined]: [TensorAlgebra]'s quotient ring and quotient module of
      [F] by one ideal are one type only when the ring's abelian group
      reduces to the module's. *)
  Global Instance isring_fa : IsRing F.
  Proof.
    constructor.
    - exact _.
    - exact (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ fa_mult_assoc) fa_mult_one_l fa_mult_one_r).
    - intros x y z. exact (modulehom_plus (fun y => x * y) y z).
    - intros x y z. exact (modulehom_plus (fun x => x * z) x y).
  Qed.

  (** [Defined], for the same reason: its ring is [isring_fa] only if
      it reduces. *)
  Global Instance isalgebra_fa : IsAlgebra R F.
  Proof.
    constructor; [exact _ | exact _ | |]; intros r x y.
    - exact (modulehom_scalar (fun x => x * y) r x)^.
    - exact (modulehom_scalar (fun y => x * y) r y)^.
  Defined. (* data: an instance whose fields are computed with *)

End FreeAlgebra.

(** * 3. The universal property *)

Section Rec.

  Context {R : Type} `{IsCommutativeRing R} (S : Type)
    {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A} (f : S -> A).

  Local Notation F := (fm_carrier (R := R) (list S)).

  Fixpoint word_prod (w : list S) : A
    := match w with
       | nil => 1
       | s :: w => f s * word_prod w
       end.

  Lemma word_prod_app (w w' : list S) : word_prod (w ++ w') = word_prod w * word_prod w'.
  Proof.
    induction w as [| s w IH]; cbn.
    - exact (monoid_unit_l _)^.
    - rewrite IH. exact (sg_assoc _ _ _).
  Qed.

  Definition fa_rec : F -> A := fm_rec (list S) word_prod.

  Global Instance ismodulehom_fa_rec : IsModuleHom (R := R) fa_rec := ismodulehom_fm_rec _ _.

  Theorem fa_rec_word (w : list S) : fa_rec (fa_word S w) = word_prod w.
  Proof. exact (fm_rec_gen (list S) _ w). Qed.

  Global Instance isringhom_fa_rec : IsRingHom fa_rec.
  Proof.
    constructor.
    - exact (modulehom_plus fa_rec).
    - intros x y.
      pose proof (ismodulehom_compose (R := R) fa_rec (fun a : A => a * fa_rec y)) as hc; cbn beta in hc.
      revert x; refine (fm_hom_ext (list S) (fun x => fa_rec (x * y)) (fun x => fa_rec x * fa_rec y)
                          (fun w => _)).
      rewrite fa_rec_word. clear hc.
      pose proof (ismodulehom_compose (R := R) fa_rec (fun a : A => word_prod w * a)) as hc; cbn beta in hc.
      revert y; refine (fm_hom_ext (list S) (fun y => fa_rec (fa_word S w * y))
                          (fun y => word_prod w * fa_rec y) (fun w' => _)).
      rewrite fa_word_mult_word, !fa_rec_word. exact (word_prod_app w w').
    - exact (fa_rec_word nil).
  Qed.

  Theorem fa_rec_letter (s : S) : fa_rec (fa_word S (s :: nil)) = f s.
  Proof. rewrite fa_rec_word. exact (monoid_unit_r (f s)). Qed.

  Theorem fa_rec_unique (g : F -> A) `{!IsRingHom g} `{!IsModuleHom (R := R) g}
    (h : forall s, g (fa_word S (s :: nil)) = f s) (x : F) : g x = fa_rec x.
  Proof.
    revert x; refine (fm_hom_ext (list S) g fa_rec (fun w => _)). rewrite fa_rec_word.
    induction w as [| s w IH].
    - exact (ringhom_one g).
    - change (g (fa_word S ((s :: nil) ++ w)) = f s * word_prod w).
      rewrite <- (fa_word_mult_word S (s :: nil) w), (ringhom_mult g), h, IH. reflexivity.
  Qed.

End Rec.

(** * 4. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R} {S : Type}.

  Example fa_one_word : (1 : fm_carrier (R := R) (list S)) = fa_word S nil := idpath.

  Example fa_lmul_word_at (w : list S) (y : fm_carrier (R := R) (list S))
    : fa_lmul_word S w y = fm_rec (list S) (fun w' => fa_word S (w ++ w')) y := idpath.

  (** Two letters multiply to the word of length two. *)
  Example fa_letters_mult (s t : S)
    : fa_word (R := R) S (s :: nil) * fa_word S (t :: nil) = fa_word S (s :: t :: nil)
    := fa_word_mult_word S (s :: nil) (t :: nil).

End Examples.
