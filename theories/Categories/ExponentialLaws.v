(** The exponential laws of functor precategories, writing [C^A] for
    the functor precategory [[A, C]]: [C⁰ ≅ 1], [0^C ≅ 0] for [C] with
    an object, [C¹ ≅ C], [1^C ≅ 1], [C^(A+B) ≅ C^A × C^B] and
    [(A × B)^C ≅ A^C × B^C]. Each is a pair of functors inverse to each
    other up to paths of functors, an isomorphism in the precategory of
    precategories.

    Re-proved from Coq-HoTT Categories.ExponentialLaws.Law0 ([law],
    [law']), .Law1.Functors and .Law1.Law ([functor], [inverse], [law],
    [law']), .Law2.Functors and .Law2.Law ([functor], [inverse],
    [law]) and .Law3.Functors and .Law3.Law ([functor], [inverse],
    [Law]); Jason Gross. The initial and terminal precategories are
    [CatPrecategory.empty_precategory] and [Category.unit_precategory];
    the paths are built by [FunctorPath.path_functor], with the object
    paths between functors built by it too, so that their [idtomor]
    components are known, where Coq-HoTT simplifies transports with
    the tactic [exp_laws_t]. [Law0.law00] is [law0] at the empty
    precategory.

    Contents:
    1. [C⁰ ≅ 1] and [0^C ≅ 0]
    2. [C¹ ≅ C] and [1^C ≅ 1]
    3. [C^(A+B) ≅ C^A × C^B]
    4. [(A × B)^C ≅ A^C × B^C]

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.ExponentialLaws.Law0, Law1.*,
    Law2.*, Law3.*; commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 399
    upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  FunctorPath ProdCategory SumCategory CatPrecategory FunctorPointwise.

(** * 1. [C⁰ ≅ 1] and [0^C ≅ 0] *)

Section Law0.

  Context `{Funext} (C : PreCategory).

  Definition exp_empty_inv : Functor unit_precategory (functor_precategory empty_precategory C)
    := functor_from_unit (C := functor_precategory empty_precategory C) (functor_from_empty C).

  Example exp_empty_inv_fobj : exp_empty_inv tt = functor_from_empty C := idpath.

  Lemma exp_empty_law
    : functor_compose (functor_to_unit _) exp_empty_inv = functor_identity _
      /\ functor_compose exp_empty_inv (functor_to_unit _) = functor_identity _.
  Proof.
    split; [| exact (path_contr _ _)].
    path_functor_by (fun F => path_contr (functor_from_empty C) F).
    intros a b f. apply path_contr.
  Qed.

  (** With an object [c], the functors [C → 0] are none: evaluation at
      [c] is a functor [0^C → 0]. *)
  Definition exp_into_empty (c : C)
    : Functor (functor_precategory C empty_precategory) empty_precategory.
  Proof.
    snapply (Build_Functor (functor_precategory C empty_precategory) empty_precategory
               (fun F => F c) (fun F _ _ => match F c with end));
      intros F; intros; exact (match fobj F c with end).
  Defined. (* data: its value is computed with *)

  Lemma exp_into_empty_law (c : C)
    : functor_compose (exp_into_empty c) (functor_from_empty _) = functor_identity _
      /\ functor_compose (functor_from_empty _) (exp_into_empty c) = functor_identity _.
  Proof.
    split; [| exact (path_contr _ _)].
    path_functor_by (fun F => match fobj F c with end). intros F; intros; exact (match fobj F c with end).
  Qed.

End Law0.

(** * 2. [C¹ ≅ C] and [1^C ≅ 1] *)

Section Law1.

  Context `{Funext} (C : PreCategory).

  (** Evaluation at the object of [1]. *)
  Definition exp_unit_eval : Functor (functor_precategory unit_precategory C) C.
  Proof.
    snapply (Build_Functor (functor_precategory unit_precategory C) C
               (fun F => F tt) (fun F G T => T tt)).
    - intro F. reflexivity.
    - intros F G K T U. reflexivity.
  Defined. (* data: its value is computed with *)

  (** The constant functor [1 → C] at an object, and at a morphism the
      natural transformation it gives. *)
  Definition exp_unit_const : Functor C (functor_precategory unit_precategory C).
  Proof.
    srefine (Build_Functor C (functor_precategory unit_precategory C)
               functor_from_unit _ _ _).
    - intros a b f. snapply Build_NatTrans.
      + intro u. exact f.
      + intros u v w. exact (id_left _ @ (id_right _)^).
    - intro a. apply path_nattrans. intro u. reflexivity.
    - intros a b c f g. apply path_nattrans. intro u. reflexivity.
  Defined. (* data: its value is computed with *)

  Example exp_unit_const_component {a b : C} (f : hom a b)
    : nt_component (fmor exp_unit_const f) tt = f := idpath.

  (** A functor out of [1] is constant at its value. *)
  Local Definition exp_unit_path (F : Functor unit_precategory C)
    : functor_from_unit (F tt) = F.
  Proof.
    refine (path_functor (functor_from_unit (F tt)) F
              (fun u => match u as u' return F tt = F u' with tt => idpath end) _).
    intros [] [] []. exact (ap (cat_comp _) (fmor_id F tt)^).
  Defined. (* data: [exp_unit_law] computes its idtomor components *)

  Lemma exp_unit_law
    : functor_compose exp_unit_eval exp_unit_const = functor_identity _
      /\ functor_compose exp_unit_const exp_unit_eval = functor_identity _.
  Proof.
    split; [| path_functor_refl; reflexivity].
    path_functor_by exp_unit_path.
    intros F G T. apply path_nattrans. intros []. cbn.
    unfold exp_unit_path. rewrite !idtomor_path_functor. cbn.
    exact (id_right _ @ (id_left _)^).
  Qed.

  Definition exp_to_unit_inv : Functor unit_precategory (functor_precategory C unit_precategory)
    := functor_from_unit (C := functor_precategory C unit_precategory) (functor_to_unit C).

  Lemma exp_to_unit_law
    : functor_compose (functor_to_unit _) exp_to_unit_inv = functor_identity _
      /\ functor_compose exp_to_unit_inv (functor_to_unit _) = functor_identity _.
  Proof.
    split; [| exact (path_contr _ _)].
    path_functor_by (fun F => path_contr (functor_to_unit C) F).
    intros a b f. apply path_contr.
  Qed.

End Law1.

(** * 3. [C^(A+B) ≅ C^A × C^B] *)

Section Law2.

  Context `{Funext} (A B C : PreCategory).

  (** Restriction to the two summands. *)
  Definition exp_sum_functor
    : Functor (functor_precategory (sum_precategory A B) C)
        (prod_precategory (functor_precategory A C) (functor_precategory B C))
    := prod_pair (functor_precompose C (sum_inl A B)) (functor_precompose C (sum_inr A B)).

  (** Copairing. *)
  Definition exp_sum_inv
    : Functor (prod_precategory (functor_precategory A C) (functor_precategory B C))
        (functor_precategory (sum_precategory A B) C).
  Proof.
    snapply (Build_Functor (prod_precategory (functor_precategory A C) (functor_precategory B C))
               (functor_precategory (sum_precategory A B) C)
               (fun x => sum_functor (fst x) (snd x))
               (fun x y T => sum_nattrans (fst T) (snd T))).
    - intro x. apply path_nattrans. intros [a | b]; reflexivity.
    - intros x y z T U. apply path_nattrans. intros [a | b]; reflexivity.
  Defined. (* data: its value is computed with *)

  Example exp_sum_inv_fobj (G : Functor A C) (K : Functor B C) (a : A)
    : exp_sum_inv (G, K) (inl a) = G a := idpath.

  (** A functor out of a sum is the copairing of its restrictions. *)
  Local Definition exp_sum_path (F : Functor (sum_precategory A B) C)
    : sum_functor (functor_compose (sum_inl A B) F) (functor_compose (sum_inr A B) F) = F.
  Proof.
    refine (path_functor _ F (fun s => match s as s' return
                                         sum_functor (functor_compose (sum_inl A B) F)
                                           (functor_compose (sum_inr A B) F) s' = F s'
                                       with inl a => idpath | inr b => idpath end) _).
    intros [a | a] [b | b] f; cbn in *;
      [exact (id_right _ @ (id_left _)^) | destruct f | destruct f
      | exact (id_right _ @ (id_left _)^)].
  Defined. (* data: [exp_sum_law] computes its idtomor components *)

  Lemma exp_sum_law
    : functor_compose exp_sum_functor exp_sum_inv = functor_identity _
      /\ functor_compose exp_sum_inv exp_sum_functor = functor_identity _.
  Proof.
    split.
    - path_functor_by exp_sum_path.
      intros F G T. apply path_nattrans. intro s.
      unfold exp_sum_path. cbn. rewrite !idtomor_path_functor.
      destruct s; exact (id_right _ @ (id_left _)^).
    - path_functor_by (fun x : prod_precategory (functor_precategory A C)
                                   (functor_precategory B C) => path_prod'
        (path_functor (functor_compose (sum_inl A B) (sum_functor (fst x) (snd x))) (fst x)
           (fun _ => idpath) (fun _ _ _ => id_right _ @ (id_left _)^))
        (path_functor (functor_compose (sum_inr A B) (sum_functor (fst x) (snd x))) (snd x)
           (fun _ => idpath) (fun _ _ _ => id_right _ @ (id_left _)^))).
      intros x y T. cbn. rewrite !idtomor_path_prod.
      apply path_prod'; apply path_nattrans; intro a; cbn;
        rewrite !idtomor_path_functor; exact (id_right _ @ (id_left _)^).
  Qed.

End Law2.

(** * 4. [(A × B)^C ≅ A^C × B^C] *)

Section Law3.

  Context `{Funext} (A B C : PreCategory).

  (** The two components of a functor into a product. *)
  Definition exp_prod_functor
    : Functor (functor_precategory C (prod_precategory A B))
        (prod_precategory (functor_precategory C A) (functor_precategory C B))
    := prod_pair (functor_postcompose C (prod_fst A B)) (functor_postcompose C (prod_snd A B)).

  (** Pairing. *)
  Definition exp_prod_inv
    : Functor (prod_precategory (functor_precategory C A) (functor_precategory C B))
        (functor_precategory C (prod_precategory A B)).
  Proof.
    snapply (Build_Functor (prod_precategory (functor_precategory C A) (functor_precategory C B))
               (functor_precategory C (prod_precategory A B))
               (fun x => prod_pair (fst x) (snd x))
               (fun x y T => nattrans_pair (fst T) (snd T))).
    - intro x. apply path_nattrans. intro c. reflexivity.
    - intros x y z T U. apply path_nattrans. intro c. reflexivity.
  Defined. (* data: its value is computed with *)

  Example exp_prod_inv_fobj (G : Functor C A) (K : Functor C B) (c : C)
    : exp_prod_inv (G, K) c = (G c, K c) := idpath.

  Lemma exp_prod_law
    : functor_compose exp_prod_functor exp_prod_inv = functor_identity _
      /\ functor_compose exp_prod_inv exp_prod_functor = functor_identity _.
  Proof.
    split.
    - path_functor_by (fun K => path_functor
        (prod_pair (functor_compose K (prod_fst A B)) (functor_compose K (prod_snd A B))) K
        (fun _ => idpath) (fun _ _ _ => id_right _ @ (id_left _)^)).
      intros F G T. apply path_nattrans. intro c. cbn.
      rewrite !idtomor_path_functor.
      exact (id_right (A := prod_precategory A B) _ @ (id_left (A := prod_precategory A B) _)^).
    - path_functor_by (fun x : prod_precategory (functor_precategory C A)
                                   (functor_precategory C B) => path_prod'
        (path_functor (functor_compose (prod_pair (fst x) (snd x)) (prod_fst A B)) (fst x)
           (fun _ => idpath) (fun _ _ _ => id_right _ @ (id_left _)^))
        (path_functor (functor_compose (prod_pair (fst x) (snd x)) (prod_snd A B)) (snd x)
           (fun _ => idpath) (fun _ _ _ => id_right _ @ (id_left _)^))).
      intros x y T. cbn. rewrite !idtomor_path_prod.
      apply path_prod'; apply path_nattrans; intro c; cbn;
        rewrite !idtomor_path_functor; exact (id_right _ @ (id_left _)^).
  Qed.

End Law3.
