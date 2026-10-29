(** The cube category with connections. The monotone Boolean
    functions in [n] variables are a relative monad on [Fin] in sets,
    the unit the projections and the Kleisli extension substitution;
    the opposite of its Kleisli category is the cube category of the
    theory of bounded distributive lattices on the interval, whose
    morphisms from [m] to [n] are the [n]-tuples of monotone functions
    in [m] variables. The connections are the meet and the join of two
    names. Setting one of their names to an endpoint gives the identity
    or a constant, as the lattice laws [x ∧ 1 = x], [x ∧ 0 = 0],
    [x ∨ 0 = x] and [x ∨ 1 = 1] say, and the diagonal then a connection
    is the identity. Sending a name to its projection and an endpoint
    to its constant is a morphism of relative monads, so a functor from
    the Cartesian cubes, injective on morphisms, which carries faces to
    faces.

    Original, following Buchholtz and Morehouse, "Varieties of cubical
    sets", RAMiCS 2017, arXiv 1701.08189v2, Definition 2 and
    Proposition 2 (page 6): the cube category of a language is the
    syntactic category of the theory of the interval, and without
    reversal that theory is the theory of [2], so terms are represented
    by their functions on [2].

    Contents:
    1. The relative monad of monotone functions
    2. The cube category with connections
    3. The inclusion of the Cartesian cubes
    4. Connections and their face laws

    Layer: TypeTheory.
    Dependencies: SyntaxMonad, CartesianCube, CubicalSet, MonotoneBool;
    Categories Category, Functor, RelativeMonad, RelativeMonadMor,
    RelativeKleisli, RelativeKleisliMor; Hierarchy FinSets; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor RelativeMonad RelativeMonadMor
  RelativeKleisli RelativeKleisliMor.
From Quince.TypeTheory Require Import SyntaxMonad CartesianCube CubicalSet MonotoneBool.

Section Dedekind.

  Context `{Funext}.

  (** * 1. The relative monad of monotone functions *)

  Definition dlat_term (n : nat) : HSet := Build_HSet (mono_bool n).

  Definition dlat_relmonad : RelMonad fin_functor.
  Proof.
    snapply (Build_RelMonad scope_precategory hset_precategory fin_functor dlat_term
               (fun n => mbf_var) (fun m n σ => mbf_bind σ)).
    - intros m n σ. apply path_forall. exact (mbf_bind_var σ).
    - intro m. apply path_forall. exact mbf_var_bind.
    - intros l m n σ τ. apply path_forall. exact (mbf_bind_bind σ τ).
  Defined. (* data: the cube category below composes with it *)

  (** * 2. The cube category with connections *)

  Definition dedekind_cube : PreCategory := cube_cat_of dlat_relmonad.

  Definition dcube (n : nat) : dedekind_cube := rkl (C := scope_precategory) n.

  Example dedekind_cube_hom (m n : nat) : hom (dcube m) (dcube n) = (Fin n -> mono_bool m)
    := idpath.

  Global Instance decidablepaths_dcube_hom (m n : nat)
    : DecidablePaths (hom (dcube m) (dcube n))
    := decidablepaths_fin_fun n (mono_bool m).

  (** * 3. The inclusion of the Cartesian cubes *)

  (** A name is its projection and an endpoint its constant. *)
  Definition dim_to_mbf {n : nat} (r : Fin n + Bool) : mono_bool n
    := match r with inl i => mbf_var i | inr b => mbf_const b end.

  Definition cube_to_dlat : RelMonadMor cube_relmonad dlat_relmonad.
  Proof.
    exists (fun n => dim_to_mbf). split.
    - intro n. reflexivity.
    - intros m n k. apply path_forall. intros [i|b]; reflexivity.
  Defined. (* data: the functor below computes with it *)

  Definition cart_to_dedekind : Functor cart_cube dedekind_cube
    := functor_opp (rel_kleisli_mor cube_to_dlat).

  Example cart_to_dedekind_fmor (m n : nat) (f : hom (cube m) (cube n)) (j : Fin n)
    : @fmor _ _ cart_to_dedekind (cube m) (cube n) f j = dim_to_mbf (f j)
    := idpath.

  Lemma isinj_dim_to_mbf {n : nat} (r s : Fin n + Bool) (p : dim_to_mbf r = dim_to_mbf s)
    : r = s.
  Proof.
    pose (ev := fun v (t : mono_bool n) => t.1 v).
    destruct r as [i|b], s as [j|b'].
    - destruct (dec_paths i j) as [q|nq].
      + exact (ap inl q).
      + pose (v := fun k : Fin n => match dec_paths i k with inl _ => true | inr _ => false end).
        pose proof (ap (ev v) p) as e. cbn in e. unfold v in e.
        destruct (dec_paths i i) as [_|n']; [|destruct (n' idpath)].
        destruct (dec_paths i j) as [q|_]; [destruct (nq q)|].
        destruct (false_ne_true e^).
    - pose proof (ap (ev (fun _ => negb b')) p) as e. cbn in e.
      destruct b'; [exact (Empty_rec (false_ne_true e))|exact (Empty_rec (false_ne_true e^))].
    - pose proof (ap (ev (fun _ => negb b)) p) as e. cbn in e.
      destruct b; [exact (Empty_rec (false_ne_true e^))|exact (Empty_rec (false_ne_true e))].
    - exact (ap inr (ap (ev (fun _ => false)) p)).
  Qed.

  (** The inclusion is faithful. *)
  Lemma isinj_cart_to_dedekind {m n : nat} (f g : hom (cube m) (cube n))
    (p : fmor cart_to_dedekind f = fmor cart_to_dedekind g)
    : f = g.
  Proof.
    apply path_forall. intro j. exact (isinj_dim_to_mbf _ _ (ap10 p j)).
  Qed.

  (** * 4. Connections and their face laws *)

  Definition dcube_face (n : nat) (k : Fin (S n)) (e : Bool) : hom (dcube n) (dcube (S n))
    := fmor cart_to_dedekind (cube_face n k e).

  Definition dcube_meet : hom (dcube 2) (dcube 1)
    := fun _ => mbf_meet (mbf_var (inl (inr tt) : Fin 2)) (mbf_var (inr tt : Fin 2)).

  Definition dcube_join : hom (dcube 2) (dcube 1)
    := fun _ => mbf_join (mbf_var (inl (inr tt) : Fin 2)) (mbf_var (inr tt : Fin 2)).

  (** The constant map at the endpoint [e]. *)
  Definition dcube_const (e : Bool) : hom (dcube 1) (dcube 1) := fun _ => mbf_const e.

  Lemma dcube_meet_top : cat_comp (dcube_face 1 (inr tt) true) dcube_meet = cat_id (dcube 1).
  Proof.
    apply path_forall. intros [[]|[]]. apply path_mono_bool. intro v.
    cbn. destruct (v (inr tt)); reflexivity.
  Qed.

  Lemma dcube_meet_bot
    : cat_comp (dcube_face 1 (inr tt) false) dcube_meet = dcube_const false.
  Proof.
    apply path_forall. intros [[]|[]]. apply path_mono_bool. intro v.
    cbn. destruct (v (inr tt)); reflexivity.
  Qed.

  Lemma dcube_join_bot : cat_comp (dcube_face 1 (inr tt) false) dcube_join = cat_id (dcube 1).
  Proof.
    apply path_forall. intros [[]|[]]. apply path_mono_bool. intro v.
    cbn. destruct (v (inr tt)); reflexivity.
  Qed.

  Lemma dcube_join_top
    : cat_comp (dcube_face 1 (inr tt) true) dcube_join = dcube_const true.
  Proof.
    apply path_forall. intros [[]|[]]. apply path_mono_bool. intro v.
    cbn. destruct (v (inr tt)); reflexivity.
  Qed.

  Lemma dcube_diag_meet
    : cat_comp (fmor cart_to_dedekind (cube_diag 0)) dcube_meet = cat_id (dcube 1).
  Proof.
    apply path_forall. intros [[]|[]]. apply path_mono_bool. intro v.
    cbn. destruct (v (inr tt)); reflexivity.
  Qed.

  Lemma dcube_diag_join
    : cat_comp (fmor cart_to_dedekind (cube_diag 0)) dcube_join = cat_id (dcube 1).
  Proof.
    apply path_forall. intros [[]|[]]. apply path_mono_bool. intro v.
    cbn. destruct (v (inr tt)); reflexivity.
  Qed.

  (** The two connections differ. *)
  Example dcube_meet_ne_join
    : match dec_paths dcube_meet dcube_join with inl _ => false | inr _ => true end = true
    := idpath.

End Dedekind.
