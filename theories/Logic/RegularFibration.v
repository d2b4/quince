(** Theorem 4.4.4 (iv) and (v) of Jacobs as fibrations. Over a category
    with a terminal object and pullbacks, with the binary products they
    give, the subobject fibration [sub_proj] with its cleaving
    [sub_cleaving] has simple coproducts satisfying Frobenius
    ([SubSimpleCoproducts]: [∃ ⊣ π^*] on the fibres, Beck-Chevalley
    along [s × 1] and Frobenius) iff it is a regular fibration
    ([sub_regular_fibration_iff]), its meets and equality being those
    of [Logic/SubobjectFibres]. Simple coproducts on the fibration give
    simple coproducts of subobjects, so the category is regular
    ([regular_of_sub_simple], by [Logic/RegularSimple]'s
    [regular_of_simple]); and in a regular category images along
    projections are simple coproducts with Frobenius
    ([sub_simple_of_regular]). So the category is regular iff its
    subobject fibration is ([regular_of_sub_regular_fibration],
    [sub_regular_fibration_of_regular]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Theorem 4.4.4 (i), (iv), (v) and its proof,
    pp. 258-260: "(iv) ⇔ (v) is obvious, because the fibration already
    has fibred finite products and equality satisfying Frobenius", and
    (i) ⇔ (iv) through (iii). Differences: the base has a terminal
    object and pullbacks, Jacobs's finite limits, with the binary
    products [pbprod_binproduct] they give; subobjects are not
    quotiented; (v) is stated for the subobject fibration's own meets
    and equality, which a regular fibration's agree with up to the
    order. (i) ⇒ (iv) goes by stable images directly, not through
    (iii); (iv) ⇒ (i) by [regular_of_simple], which uses
    Beck-Chevalley and not Frobenius. Theorem 4.4.4's (ii) and (iii)
    are [Logic/SubobjectReflection] and [Logic/RegularCoproducts].

    Contents:
    1. Simple coproducts on the subobject fibration
    2. (iv) ⇔ (v)
    3. (iv) ⇒ (i)
    4. (i) ⇒ (iv), so (i) ⇔ (v)
    5. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Functor Terminal BinProduct Fibration.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists
  SubobjectFibration RegularCategory RegularCoproducts RegularSimple ExtensionSquare
  Hyperdoctrine FibredPreorder FirstOrderFibration SubobjectFibres.

Local Open Scope hierarchy_scope.

Section Simple.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C).

  Local Notation BP := (pbprod_binproduct tz PB).
  Local Notation F := (FibreOver (sub_proj C)).
  Local Notation rx := (fpo_rx (sub_cleaving PB)).
  Local Notation prod := (hd_prod BP).
  Local Notation pr1 := (hd_pr1 BP).
  Local Notation val := sub_fib_val.
  Local Notation mk := sub_fib_mk.

  (** * 1. Simple coproducts on the subobject fibration *)

  (** Jacobs's (iv): [∃ ⊣ π^*] with Beck-Chevalley along [s × 1]
      (Definition 1.9.1, pp. 94-95) and Frobenius. *)
  Record SubSimpleCoproducts (ex0 : forall a b : C, F (prod a b) -> F a) := {
    ssc_adj : forall {a b : C} (x : F (prod a b)) (y : F a),
      ex0 a b x ≤ y <-> x ≤ rx pr1 y ;
    ssc_bc : forall {c a b : C} (s : hom c a) (x : F (prod a b)),
      rx s (ex0 a b x) ≤ ex0 c b (rx (hd_times BP b s) x) ;
    ssc_frob : forall {a b : C} (x : F (prod a b)) (y : F a),
      sub_fib_meet PB y (ex0 a b x) ≤ ex0 a b (sub_fib_meet PB (rx pr1 y) x) }.

  Context (ex0 : forall a b : C, F (prod a b) -> F a).

  Local Notation ex := (ex0 _ _).

  (** * 2. (iv) ⇔ (v) *)

  Theorem sub_regular_fibration_of_simple (S : SubSimpleCoproducts ex0)
    : IsRegularFibration (sub_cleaving PB) BP z sub_fib_top (@sub_fib_meet _ PB)
        (@sub_fib_eq _ BP) ex0.
  Proof.
    exact {| regf_preorder := sub_fibred_preorder ; regf_terminal := tz ;
             regf_top := @sub_fib_top_le _ ; regf_rx_top := @sub_fib_rx_top _ PB ;
             regf_meet_l := @sub_fib_meet_l _ PB ; regf_meet_r := @sub_fib_meet_r _ PB ;
             regf_meet_intro := @sub_fib_meet_intro _ PB ;
             regf_rx_meet := @sub_fib_rx_meet _ PB ;
             regf_eq_adj := @sub_fib_eq_adj _ PB BP ; regf_eq_bc := @sub_fib_eq_bc _ PB BP ;
             regf_eq_frob := @sub_fib_eq_frob _ PB BP ;
             regf_ex_adj := @ssc_adj _ S ; regf_ex_bc := @ssc_bc _ S ;
             regf_ex_frob := @ssc_frob _ S |}.
  Qed.

  Theorem sub_simple_of_regular_fibration
    (R : IsRegularFibration (sub_cleaving PB) BP z sub_fib_top (@sub_fib_meet _ PB)
           (@sub_fib_eq _ BP) ex0)
    : SubSimpleCoproducts ex0.
  Proof.
    destruct R. split; assumption.
  Qed.

  Theorem sub_regular_fibration_iff
    : IsRegularFibration (sub_cleaving PB) BP z sub_fib_top (@sub_fib_meet _ PB)
        (@sub_fib_eq _ BP) ex0
      <-> SubSimpleCoproducts ex0.
  Proof. exact (sub_simple_of_regular_fibration, sub_regular_fibration_of_simple). Qed.

  (** * 3. (iv) ⇒ (i) *)

  Section ToRegular.

    Context (S : SubSimpleCoproducts ex0).

    Lemma ssc_mono {a b : C} {x x' : F (prod a b)} : x ≤ x' -> ex x ≤ ex x'.
    Proof.
      intros K. apply (snd (ssc_adj _ S _ _)).
      exact (transitivity K (fst (ssc_adj _ S _ _) (reflexivity _))).
    Qed.

    (** The fibration's [∃] read on subobjects. *)
    Definition sub_simple_coproducts : SimpleCoproducts PB BP.
    Proof.
      intros c a. exists (fun X => val (ex (mk X))). intros X T.
      refine (iff_compose (iff_inverse (sub_fib_le_iff (ex (mk X)) (mk T))) _).
      refine (iff_compose (ssc_adj _ S _ _) _).
      exact (sub_fib_le_rx_iff PB _ (mk X) (mk T)).
    Defined. (* data: the coproducts are the fibration's *)

    Lemma sub_simple_coproducts_bc : SimpleCoproductsBC PB BP sub_simple_coproducts.
    Proof.
      intros l c a w X. cbn.
      refine (sub_le_trans (sub_fib_rx_val PB w _) _).
      refine (fst (sub_fib_le_iff _ _) (transitivity (ssc_bc _ S w (mk X)) (ssc_mono _))).
      apply (snd (sub_fib_rx_le_iff PB _ _ _)). exact (sub_le_refl _).
    Qed.

    Theorem regular_of_sub_simple : IsRegular C.
    Proof. exact (regular_of_simple PB BP _ tz sub_simple_coproducts_bc). Defined. (* data: the regular structure is the images of the fibration's coproducts *)

  End ToRegular.

End Simple.

(** * 4. (i) ⇒ (iv), so (i) ⇔ (v) *)

Section FromRegular.

  Context {C : PreCategory} (R : IsRegular C).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation BP := (pbprod_binproduct tz PB).
  Local Notation F := (FibreOver (sub_proj C)).
  Local Notation rx := (fpo_rx (sub_cleaving PB)).
  Local Notation val := sub_fib_val.
  Local Notation mk := sub_fib_mk.

  (** [∃] along the first projection is the image. *)
  Definition sub_fib_exists (a b : C) (x : F (hd_prod BP a b)) : F a
    := mk (sub_exists IM (hd_pr1 BP) (val x)).

  Lemma sub_meet_swap {c : C} (S T : Subobject c) : sub_meet PB S T ≤ sub_meet PB T S.
  Proof. exact (sub_meet_glb PB (sub_meet_r PB S T) (sub_meet_l PB S T)). Qed.

  Theorem sub_simple_of_regular : SubSimpleCoproducts tz PB sub_fib_exists.
  Proof.
    split.
    - intros a b x y.
      refine (iff_compose (sub_fib_le_iff _ _) _).
      refine (iff_compose (sub_exists_adj PB IM (hd_pr1 BP) _ _) _).
      exact (iff_inverse (sub_fib_le_rx_iff PB _ _ _)).
    - intros c a b s x. apply (snd (sub_fib_rx_le_iff PB _ _ _)). cbn.
      refine (sub_le_trans (fst (fext_beck_chevalley tz PB IM b (reg_stable R) s _)) _).
      exact (sub_exists_mono IM _ (sub_fib_rx_val PB _ x)).
    - intros a b x y. apply (snd (sub_fib_le_iff _ _)). cbn.
      refine (sub_le_trans (sub_meet_swap _ _) _).
      refine (sub_le_trans (fst (regular_frobenius R _ _ _)) _).
      apply (sub_exists_mono IM).
      refine (sub_le_trans (sub_meet_swap _ _) _).
      exact (sub_meet_mono PB (sub_fib_rx_val PB _ y) (sub_le_refl _)).
  Qed.

  Theorem sub_regular_fibration_of_regular
    : IsRegularFibration (sub_cleaving PB) BP (reg_terminal R) sub_fib_top
        (@sub_fib_meet _ PB) (@sub_fib_eq _ BP) sub_fib_exists.
  Proof. exact (sub_regular_fibration_of_simple tz PB _ sub_simple_of_regular). Qed.

End FromRegular.

Definition regular_of_sub_regular_fibration {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (ex0 : forall a b : C,
    FibreOver (sub_proj C) (hd_prod (pbprod_binproduct tz PB) a b) -> FibreOver (sub_proj C) a)
  (R : IsRegularFibration (sub_cleaving PB) (pbprod_binproduct tz PB) z sub_fib_top
         (@sub_fib_meet _ PB) (@sub_fib_eq _ _) ex0)
  : IsRegular C
  := regular_of_sub_simple tz PB ex0 (sub_simple_of_regular_fibration tz PB ex0 R).

(** * 5. Examples *)

(** Sets: the subobject fibration is regular, [∃] the image of the
    first projection. *)
Example hset_sub_regular_fibration `{Funext}
  := sub_regular_fibration_of_regular hset_regular.

Example sub_fib_exists_unfold {C : PreCategory} (R : IsRegular C) {a b : C}
  (S : Subobject (hd_prod (pbprod_binproduct (reg_isterminal R) (reg_pullbacks R)) a b))
  : sub_fib_val (sub_fib_exists R a b (sub_fib_mk S))
    = sub_exists (reg_images R) (hd_pr1 _) S := idpath.
