(** The sum of two presentations of commutative rings over [k]. The
    presentation [rpres_sum ξ η] has the generators of both, [ξ]'s first,
    and the relations of both, each renamed into the joint generators.
    Its ring receives ring homomorphisms [rpres_inl] and [rpres_inr]
    over the constants, and it is their coproduct among rings under [k]:
    a pair of solutions of [ξ] and [η] in [B] is a solution of the sum
    ([rpres_sum_sol]), whose homomorphism [rpres_copair] restricts to the
    two given ones ([rpres_copair_inl], [rpres_copair_inr]); two
    homomorphisms out of the sum that agree after [rpres_inl] and
    [rpres_inr] agree ([rpres_sum_hom_ext]). Under [Funext] the
    homomorphisms out of the sum over [f] are the pairs of homomorphisms
    over [f] ([rpres_sum_hom_equiv]), and the solutions of the sum are
    the pairs of solutions ([rpres_sum_sol_equiv]): the spectrum of the
    sum is the product of the spectra.

    No tensor product of algebras is built: the sum is the coproduct of
    two presented rings only.

    Original. Kock, Synthetic Differential Geometry, 2nd ed. (2006),
    III.1, p. 131: [⊗_k] is the coproduct of [k]-algebras,
    [hom(B′ ⊗_k B, B″) ≅ hom(B′, B″) × hom(B, B″)] in the proof of
    Lemma 1.1. Cherubini, Coquand and Hutzler, A Foundation for
    Synthetic Algebraic Geometry, arXiv 2307.00073v2, Lemma 3.2.1, p. 10:
    [Spec A × Spec B = Spec(A ⊗_R B)]. The route follows
    docs/hints/09-algebra.md, "Finitely presented algebras".

    Contents:
    1. The sum and its two inclusions
    2. The copairing
    3. Homomorphisms and solutions of the sum

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures Fin
  FinBlocks.
From Quince.Algebra Require Import RingHom MPoly MPolyMap RingPresentation.

Local Open Scope hierarchy_scope.

(** * 1. The sum and its two inclusions *)

Definition rpres_sum {k : CommutativeRing} (xi eta : RingPresentation k) : RingPresentation k
  := {| rpres_gens := rpres_gens xi + rpres_gens eta ;
        rpres_rels := rpres_rels xi + rpres_rels eta ;
        rpres_rel := fin_app (rpres_rels xi) (rpres_rels eta)
          (fun j => mpoly_rename k (fin_l (rpres_gens xi) (rpres_gens eta)) (rpres_rel xi j))
          (fun j => mpoly_rename k (fin_r (rpres_gens xi) (rpres_gens eta)) (rpres_rel eta j)) |}.

Example rpres_sum_gens {k : CommutativeRing} (xi eta : RingPresentation k)
  : rpres_gens (rpres_sum xi eta) = (rpres_gens xi + rpres_gens eta)%nat := idpath.

Section Sum.
  Context {k : CommutativeRing} (xi eta : RingPresentation k).

  Local Notation nx := (rpres_gens xi).
  Local Notation ny := (rpres_gens eta).
  Local Notation S := (rpres_sum xi eta).

  (** The relations of [ξ] and [η] in the sum. *)
  Lemma rpres_sum_rel_l (j : Fin (rpres_rels xi))
    : rpres_rel S (fin_l _ _ j) = mpoly_rename k (fin_l nx ny) (rpres_rel xi j).
  Proof. exact (fin_app_l _ _ _ _ j). Qed.

  Lemma rpres_sum_rel_r (j : Fin (rpres_rels eta))
    : rpres_rel S (fin_r _ _ j) = mpoly_rename k (fin_r nx ny) (rpres_rel eta j).
  Proof. exact (fin_app_r _ _ _ _ j). Qed.

  (** A generator of the sum, renamed by [s], solves a relation renamed
      by [s] into the sum's. *)
  Local Lemma rpres_sum_gen_sol {m : nat} (s : Fin m -> Fin (nx + ny)) (P : mpoly k m)
    (hP : rpres_class S (mpoly_rename k s P) = 0)
    : mpoly_eval k (rpres_const S) (fun i => rpres_gen S (s i)) P = 0.
  Proof.
    refine (_ @ hP).
    exact (mpoly_eval_natural k (mpoly_const k _) (rpres_class S) _ P)^.
  Qed.

  Definition rpres_inl_sol : rpres_sol xi (B := rpres_cring S) (rpres_const S)
    := (fun i => rpres_gen S (fin_l nx ny i);
        fun j => rpres_sum_gen_sol _ _
                   (ap (rpres_class S) (rpres_sum_rel_l j)^ @ rpres_rel_zero S _)).

  Definition rpres_inr_sol : rpres_sol eta (B := rpres_cring S) (rpres_const S)
    := (fun i => rpres_gen S (fin_r nx ny i);
        fun j => rpres_sum_gen_sol _ _
                   (ap (rpres_class S) (rpres_sum_rel_r j)^ @ rpres_rel_zero S _)).

  Definition rpres_inl : rpres_cring xi -> rpres_cring S := rpres_rec xi _ rpres_inl_sol.

  Definition rpres_inr : rpres_cring eta -> rpres_cring S := rpres_rec eta _ rpres_inr_sol.

  Global Instance isringhom_rpres_inl : IsRingHom rpres_inl := _.

  Global Instance isringhom_rpres_inr : IsRingHom rpres_inr := _.

  Example rpres_inl_class (p : mpoly k nx)
    : rpres_inl (rpres_class xi p)
      = mpoly_eval k (rpres_const S) (fun i => rpres_gen S (fin_l nx ny i)) p := idpath.

  Lemma rpres_inl_const (a : k) : rpres_inl (rpres_const xi a) = rpres_const S a.
  Proof. exact (rpres_rec_const xi _ _ a). Qed.

  Lemma rpres_inr_const (a : k) : rpres_inr (rpres_const eta a) = rpres_const S a.
  Proof. exact (rpres_rec_const eta _ _ a). Qed.

  Lemma rpres_inl_gen (i : Fin nx) : rpres_inl (rpres_gen xi i) = rpres_gen S (fin_l nx ny i).
  Proof. exact (rpres_rec_gen xi _ _ i). Qed.

  Lemma rpres_inr_gen (i : Fin ny) : rpres_inr (rpres_gen eta i) = rpres_gen S (fin_r nx ny i).
  Proof. exact (rpres_rec_gen eta _ _ i). Qed.

  (** * 2. The copairing *)

  Context {B : Type} `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f}.

  (** A solution of the sum, restricted to the relations of [ξ]. *)
  Local Lemma rpres_sum_sol_l (c : Fin (nx + ny) -> B)
    (hc : forall J, mpoly_eval k f c (rpres_rel S J) = 0) (j : Fin (rpres_rels xi))
    : mpoly_eval k f (fun i => c (fin_l nx ny i)) (rpres_rel xi j) = 0.
  Proof.
    refine ((mpoly_eval_rename k f _ c _)^ @ _).
    exact (ap (mpoly_eval k f c) (rpres_sum_rel_l j)^ @ hc _).
  Qed.

  Local Lemma rpres_sum_sol_r (c : Fin (nx + ny) -> B)
    (hc : forall J, mpoly_eval k f c (rpres_rel S J) = 0) (j : Fin (rpres_rels eta))
    : mpoly_eval k f (fun i => c (fin_r nx ny i)) (rpres_rel eta j) = 0.
  Proof.
    refine ((mpoly_eval_rename k f _ c _)^ @ _).
    exact (ap (mpoly_eval k f c) (rpres_sum_rel_r j)^ @ hc _).
  Qed.

  (** A pair of solutions is a solution of the sum. *)
  Definition rpres_sum_sol (b : rpres_sol xi f) (c : rpres_sol eta f) : rpres_sol S f.
  Proof.
    refine (fin_app nx ny b.1 c.1; _).
    srapply fin_split_ind; intros j; cbn beta.
    - refine (ap (mpoly_eval k f _) (rpres_sum_rel_l j) @ mpoly_eval_rename k f _ _ _ @ _).
      refine (mpoly_eval_ext k f f _ _ (fun _ => idpath) (fin_app_l _ _ _ _) _ @ b.2 j).
    - refine (ap (mpoly_eval k f _) (rpres_sum_rel_r j) @ mpoly_eval_rename k f _ _ _ @ _).
      refine (mpoly_eval_ext k f f _ _ (fun _ => idpath) (fin_app_r _ _ _ _) _ @ c.2 j).
  Defined. (* data: the point, read by rpres_copair and rpres_sum_sol_equiv *)

  Definition rpres_copair (b : rpres_sol xi f) (c : rpres_sol eta f)
    : rpres_cring S -> B
    := rpres_rec S f (rpres_sum_sol b c).

  Global Instance isringhom_rpres_copair (b : rpres_sol xi f) (c : rpres_sol eta f)
    : IsRingHom (rpres_copair b c) := _.

  Example rpres_copair_class (b : rpres_sol xi f) (c : rpres_sol eta f) (p : mpoly k (nx + ny))
    : rpres_copair b c (rpres_class S p) = mpoly_eval k f (fin_app nx ny b.1 c.1) p := idpath.

  Theorem rpres_copair_inl (b : rpres_sol xi f) (c : rpres_sol eta f) (x : rpres_cring xi)
    : rpres_copair b c (rpres_inl x) = rpres_rec xi f b x.
  Proof.
    refine (rpres_hom_ext xi (rpres_copair b c o rpres_inl) (rpres_rec xi f b) _ _ x).
    - intros a. refine (ap (rpres_copair b c) (rpres_inl_const a) @ _).
      exact (rpres_rec_const S f _ a @ (rpres_rec_const xi f b a)^).
    - intros i. refine (ap (rpres_copair b c) (rpres_inl_gen i) @ _).
      refine (rpres_rec_gen S f _ _ @ _ @ (rpres_rec_gen xi f b i)^).
      exact (fin_app_l _ _ _ _ i).
  Qed.

  Theorem rpres_copair_inr (b : rpres_sol xi f) (c : rpres_sol eta f) (y : rpres_cring eta)
    : rpres_copair b c (rpres_inr y) = rpres_rec eta f c y.
  Proof.
    refine (rpres_hom_ext eta (rpres_copair b c o rpres_inr) (rpres_rec eta f c) _ _ y).
    - intros a. refine (ap (rpres_copair b c) (rpres_inr_const a) @ _).
      exact (rpres_rec_const S f _ a @ (rpres_rec_const eta f c a)^).
    - intros i. refine (ap (rpres_copair b c) (rpres_inr_gen i) @ _).
      refine (rpres_rec_gen S f _ _ @ _ @ (rpres_rec_gen eta f c i)^).
      exact (fin_app_r _ _ _ _ i).
  Qed.

End Sum.

(** Two homomorphisms out of the sum that agree after both inclusions
    agree. *)
Theorem rpres_sum_hom_ext {k : CommutativeRing} (xi eta : RingPresentation k) {B : Type}
  `{IsCommutativeRing B} (g g' : rpres_cring (rpres_sum xi eta) -> B)
  `{!IsRingHom g} `{!IsRingHom g'}
  (hl : forall x, g (rpres_inl xi eta x) = g' (rpres_inl xi eta x))
  (hr : forall y, g (rpres_inr xi eta y) = g' (rpres_inr xi eta y))
  (z : rpres_cring (rpres_sum xi eta)) : g z = g' z.
Proof.
  refine (rpres_hom_ext (rpres_sum xi eta) g g' _ _ z).
  - intros a. refine (ap g (rpres_inl_const xi eta a)^ @ hl _ @ _).
    exact (ap g' (rpres_inl_const xi eta a)).
  - srapply fin_split_ind; intros i; cbn beta.
    + refine (ap g (rpres_inl_gen xi eta i)^ @ hl _ @ _).
      exact (ap g' (rpres_inl_gen xi eta i)).
    + refine (ap g (rpres_inr_gen xi eta i)^ @ hr _ @ _).
      exact (ap g' (rpres_inr_gen xi eta i)).
Qed.

(** * 3. Homomorphisms and solutions of the sum *)

(** The homomorphisms out of the sum over [f] are the pairs of
    homomorphisms over [f]: the sum is the coproduct under [k]. *)
Theorem rpres_sum_hom_equiv `{Funext} {k : CommutativeRing} (xi eta : RingPresentation k)
  {B : Type} `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f}
  : {g : rpres_cring (rpres_sum xi eta) -> B
     & (IsRingHom g * (forall a, g (rpres_const (rpres_sum xi eta) a) = f a))%type}
    <~> {g : rpres_cring xi -> B & (IsRingHom g * (forall a, g (rpres_const xi a) = f a))%type}
        * {g : rpres_cring eta -> B & (IsRingHom g * (forall a, g (rpres_const eta a) = f a))%type}.
Proof.
  srapply equiv_adjointify.
  - intros [g [hg hc]]. split.
    + exact (g o rpres_inl xi eta; (_, fun a => ap g (rpres_inl_const xi eta a) @ hc a)).
    + exact (g o rpres_inr xi eta; (_, fun a => ap g (rpres_inr_const xi eta a) @ hc a)).
  - intros [[g1 [h1 c1]] [g2 [h2 c2]]].
    exact (rpres_copair xi eta f (rpres_sol_of_hom xi f g1 c1) (rpres_sol_of_hom eta f g2 c2);
           (_, rpres_rec_const _ f _)).
  - intros [[g1 [h1 c1]] [g2 [h2 c2]]]. apply path_prod; apply path_sigma_hprop; funext x.
    + exact (rpres_copair_inl xi eta f _ _ x @ rpres_rec_sol_of_hom xi f g1 c1 x).
    + exact (rpres_copair_inr xi eta f _ _ x @ rpres_rec_sol_of_hom eta f g2 c2 x).
  - intros [g [hg hc]]. apply path_sigma_hprop. funext z.
    refine (rpres_sum_hom_ext xi eta _ g _ _ z).
    + intros x. exact (rpres_copair_inl xi eta f _ _ x @ rpres_rec_sol_of_hom xi f _ _ x).
    + intros y. exact (rpres_copair_inr xi eta f _ _ y @ rpres_rec_sol_of_hom eta f _ _ y).
Defined. (* computes: the maps are restriction along the inclusions and rpres_copair *)

(** The solutions of the sum are the pairs of solutions. *)
Definition rpres_sum_sol_equiv `{Funext} {k : CommutativeRing} (xi eta : RingPresentation k)
  {B : Type} `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f}
  : rpres_sol (rpres_sum xi eta) f <~> rpres_sol xi f * rpres_sol eta f.
Proof.
  srapply equiv_adjointify.
  - intros [c hc]. split.
    + exact (fun i => c (fin_l _ _ i); rpres_sum_sol_l xi eta f c hc).
    + exact (fun i => c (fin_r _ _ i); rpres_sum_sol_r xi eta f c hc).
  - intros [b c]. exact (rpres_sum_sol xi eta f b c).
  - intros [b c]. apply path_prod; apply path_sigma_hprop; funext i.
    + exact (fin_app_l _ _ _ _ i).
    + exact (fin_app_r _ _ _ _ i).
  - intros [c hc]. apply path_sigma_hprop. funext K. exact (fin_app_eta _ _ c K).
Defined. (* computes: the maps are restriction along fin_l, fin_r and fin_app *)
