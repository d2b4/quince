(** Monics of R(T). An arrow [{φ} : {x̄ | p} → {ȳ | q}] is monic iff
    [∃ȳ (φ(x̄¹, ȳ) ∧ φ(x̄², ȳ)) ⊢ x̄¹ = x̄²]; the formula on the left is
    the kernel pair of [{φ}] (Logic/RegularPullback.v), and an arrow
    of any precategory is monic iff the two projections of its kernel
    pair agree. Those projections are the graphs of [x̄¹] and [x̄²],
    and one graph derives the other iff the kernel pair derives
    [x̄¹ = x̄²]. The inclusion [{p(x̄) ∧ x̄ = x̄'} : {x̄ | p} → {x̄ | q}]
    is an arrow iff [p ⊢ q], and is then monic: composing with it is
    the right unit law.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 6.2 (i) and
    (iii) (p. 28), whose proof he leaves as an exercise. Under
    Univalence, as in Logic/RegularPullback.v, an equation of classes
    gives its derivation only merely, so (i) reads: monic iff, merely,
    the derivation exists.

    Contents:
    1. Monics through kernel pairs
    2. Equations of tuples, transitively
    3. The graphs of a kernel pair
    4. Monics of R(T)
    5. Inclusions
    6. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose,
    RegularLaws, RegularSynCat, RegularTerminal, RegularProduct,
    RegularPullback; Categories Category, Equalizer, MonicEpi;
    TypeTheory Binding, Substitution; Hierarchy FinSets, FinBlocks;
    HoTT Basics, Types, Truncations.Core, Colimits.Quotient,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Equalizer MonicEpi.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose RegularLaws RegularSynCat RegularTerminal RegularProduct
  RegularPullback.

(** * 1. Monics through kernel pairs *)

(** An arrow is monic iff the projections of its kernel pair agree. *)
Lemma ismonic_kernel_pair {C : PreCategory} {a c P : C} {f : hom a c} {p1 p2 : hom P a}
  (pb : IsPullback f f p1 p2) : IsMonic f <-> p1 = p2.
Proof.
  split.
  - intro mf. exact (mf P p1 p2 (fst pb)).
  - intros e z g h E.
    destruct (@center _ (snd pb z g h E)) as [u [u1 u2]].
    exact (u1^ @ ap (cat_comp u) e @ u2).
Qed.

(** * 2. Equations of tuples, transitively *)

Definition rd_reqs_trans {Sg : FolSig} (T : RegTheory Sg) {n a : nat} {χ : rform Sg n}
  {s t u : Fin a -> term Sg n} (d : rderiv T χ (reqs s t)) (e : rderiv T χ (reqs t u))
  : rderiv T χ (reqs s u)
  := rd_rconj_intro T _ (fun i => rd_trans T (rd_cut _ _ _ d (rd_rconj_proj T _ i))
                                     (rd_cut _ _ _ e (rd_rconj_proj T _ i))).

(** * 3. The graphs of a kernel pair *)

Section Graphs.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {m : nat} (P : rform Sg (m + m)%nat).

  (** [P ⊢ x̄¹ = x̄²] makes the graph of [x̄¹] derive that of [x̄²]. *)
  Definition rd_graph_eq (d : rderiv T P (reqs (ovar m m) (bvar m m)))
    : rderiv T (rgraph P (ovar m m)) (rgraph P (bvar m m)).
  Proof.
    refine (rd_and_intro T _ _ _ (rd_and_fst T _ _) _).
    refine (rd_reqs_trans T _ (rd_and_snd T _ _)).
    refine (rd_reqs_sym T (rd_cut _ _ _ (rd_and_fst T _ _) _)).
    exact (transport (rderiv T _) (rsubst_reqs _ _ _) (rd_subst _ _ (ovar m (m + m)) d)).
  Defined. (* data: a derivation, which the monic criterion uses *)

  (** Conversely: read both graphs at [x̄' := x̄¹]. *)
  Definition rd_graph_eq_inv (d : rderiv T (rgraph P (ovar m m)) (rgraph P (bvar m m)))
    : rderiv T P (reqs (ovar m m) (bvar m m)).
  Proof.
    pose proof (rd_subst _ _ (fin_app m (m + m) (ovar m m) tvar) d) as d'.
    rewrite !rgraph_at, rsubst_var in d'.
    rewrite (path_forall _ _ (fun i => subst_var (ovar m m i))),
      (path_forall _ _ (fun i => subst_var (bvar m m i))) in d'.
    refine (rd_reqs_sym T (rd_cut _ _ _ _ (rd_cut _ _ _ d' (rd_and_snd T _ _)))).
    exact (rd_and_intro T _ _ _ (rd_refl _) (rd_reqs_refl T _)).
  Defined. (* data: a derivation, which the monic criterion uses *)

End Graphs.

(** * 4. Monics of R(T) *)

Section Monic.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {a c : rt_ob (Sg := Sg)}
    (f : rfun T a c).

  (** Butz's Lemma 6.2 (i). *)
  Theorem rt_monic_iff
    : @IsMonic (rt_cat T) a c (class_of _ f)
      <-> merely (rderiv T (rpb_form f.1 f.1) (reqs (ovar a.1 a.1) (bvar a.1 a.1))).
  Proof.
    refine (iff_compose (ismonic_kernel_pair (ispullback_rt_pb T f f)) _).
    split.
    - intro e. exact (Trunc_functor _ (rd_graph_eq_inv T _) (rt_class_path_deriv T (rfun_pb1 T f f) (rfun_pb2 T f f) e)).
    - intro d. strip_truncations. exact (rt_eq_of_deriv T (rfun_pb1 T f f) (rfun_pb2 T f f) (rd_graph_eq T _ d)).
  Qed.

  Corollary rt_monic_of_deriv
    (d : rderiv T (rpb_form f.1 f.1) (reqs (ovar a.1 a.1) (bvar a.1 a.1)))
    : @IsMonic (rt_cat T) a c (class_of _ f).
  Proof. exact (snd rt_monic_iff (tr d)). Qed.

End Monic.

(** * 5. Inclusions *)

Section Inclusion.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {n : nat} {p q : rform Sg n}.

  (** [p(x̄) ∧ x̄ = x̄'] is an arrow [{x̄ | p} → {x̄ | q}] when [p ⊢ q]. *)
  Definition rincl_functional (d : rderiv T p q) : RFunctional T p q (rid_form p)
    := rf_cod_change T (rid_functional T p)
         (rd_cut _ _ _ (rf_dom T _ _ _ (rid_functional T p))
            (rd_cut _ _ _ (rd_and_snd T _ _) (rd_subst _ _ _ d))).

  (** And only then: [p ⊢ ∃x̄' (p(x̄) ∧ x̄ = x̄') ⊢ q(x̄)], replacing
      [x̄'] by [x̄] in [q(x̄')]. *)
  Definition rd_incl_of_functional (fi : RFunctional T p q (rid_form p)) : rderiv T p q.
  Proof.
    refine (rd_cut _ _ _ (rf_total T _ _ _ fi) (rd_exs_elim T n _ _ _)).
    exact (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_reqs_sym T (rd_and_snd T _ _))
                           (rd_cut _ _ _ (rf_dom T _ _ _ fi) (rd_and_snd T _ _)))
             (rd_replace T q (bvar n n) (ovar n n))).
  Defined. (* data: a derivation *)

  Definition rfun_incl (d : rderiv T p q) : rfun T (n; p) (n; q) := (rid_form p; rincl_functional d).

  (** Butz's Lemma 6.2 (iii): the inclusion is monic. Composing with
      it is composing with the identity of [{x̄ | p}]. *)
  Theorem ismonic_rt_incl `{Univalence} (d : rderiv T p q)
    : @IsMonic (rt_cat T) (n; p) (n; q) (class_of _ (rfun_incl d)).
  Proof.
    intros z U V. revert U. srapply Quotient_ind_hprop. intro u.
    revert V. srapply Quotient_ind_hprop. intros v E.
    pose proof (rt_class_path_deriv T (rfun_comp T u (rfun_incl d)) (rfun_comp T v (rfun_incl d)) E) as e.
    strip_truncations.
    exact (rt_eq_of_deriv T u v (rd_cut _ _ _ (rd_rcomp_id_r_inv T u.2)
                                   (rd_cut _ _ _ e (rd_rcomp_id_r T)))).
  Qed.

End Inclusion.

(** * 6. Examples *)

(** The kernel-pair criterion in one variable: [∃y (φ(x¹, y) ∧ φ(x², y))]
    against the single equation [x¹ = x²], with [x²] the bound block. *)
Example rt_monic_one_var {Sg : FolSig}
  : reqs (Sg := Sg) (ovar 1 1) (bvar 1 1)
    = rand rtop (req (tvar (fin_r 1 1 (inr tt))) (tvar (fin_l 1 1 (inr tt))))
  := idpath.

Example rfun_incl_form `{Funext} {Sg : FolSig} (T : RegTheory Sg) {n : nat} {p q : rform Sg n}
  (d : rderiv T p q) : (rfun_incl T d).1 = rid_form p := idpath.
