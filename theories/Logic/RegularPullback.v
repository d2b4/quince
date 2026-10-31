(** Pullbacks in R(T). For [{φ} : {x̄ | p} → {z̄ | r}] and
    [{γ} : {ȳ | q} → {z̄ | r}] the pullback is
    [{(x̄, ȳ) | ∃z̄ (φ(x̄, z̄) ∧ γ(ȳ, z̄))}], the composite of [φ] with
    the converse of [γ], and its projections are the graphs of [x̄]
    and [ȳ], as for products. The square commutes by one derivation,
    cancelling the single-valued [φ]. The mediating map of [u] and [v]
    is their pairing, with its codomain changed to the pullback; that
    needs a derivation [u ; φ ⊢ v ; γ], and under Univalence the
    equation of classes [u ; f = v ; g] gives one merely, which is
    enough, since the universal property is a proposition. Uniqueness
    is η, as for products.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 6.1 (iv)
    (p. 27): the object and its canonical projections are his; he
    leaves the proof to the reader. The use of Univalence, to get a
    derivation back from an equation of classes, is this port's: the
    morphisms of R(T) are a quotient by a [Type]-valued relation.

    Contents:
    1. Derivations back from equations of classes
    2. Cancelling a single-valued formula
    3. Composites with a graph
    4. The pullback object and its projections
    5. The mediating map
    6. The universal property
    7. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose,
    RegularLaws, RegularSynCat, RegularTerminal, RegularProduct;
    Categories Category, Equalizer; TypeTheory Binding, Substitution;
    Hierarchy FinSets, FinBlocks; HoTT Basics, Types, Truncations.Core,
    Universes.TruncType, Colimits.Quotient, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Equalizer.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose RegularLaws RegularSynCat RegularTerminal RegularProduct.

(** * 1. Derivations back from equations of classes *)

(** Under Univalence an equation of classes in R(T) gives a derivation,
    merely: the classes related to [f] by a mere derivation form a
    family of propositions on the quotient. *)
Lemma rt_class_path_deriv {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {a b : rt_ob (Sg := Sg)}
  (f g : rfun T a b) (e : class_of (rfun_equiv T) f = class_of (rfun_equiv T) g)
  : merely (rderiv T f.1 g.1).
Proof.
  srefine (transport (fun x => trunctype_type (Quotient_rec (rfun_equiv T) HProp
             (fun h => Build_HProp (merely (rderiv T f.1 h.1))) _ x)) e (tr (rd_refl _))).
  intros h h' d. apply path_iff_hprop; apply Trunc_functor; intro d'.
  - exact (rd_cut _ _ _ d' (fst d)).
  - exact (rd_cut _ _ _ d' (snd d)).
Qed.

(** * 2. Cancelling a single-valued formula *)

Section Cancel.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {a b c : nat} {ψ : rform Sg (b + a)%nat}
    (sv : rderiv T (rand (rsubst ψ (fin_app b a (blk2 b b a) (blk3 b b a)))
                     (rsubst ψ (fin_app b a (blk1 b b a) (blk3 b b a))))
            (reqs (blk2 b b a) (blk1 b b a)))
    (θ : rform Sg (c + b)%nat).

  (** [∃ȳ' (ψ(x̄, ȳ') ∧ θ(ȳ', z̄)) ∧ ψ(x̄, ȳ) ⊢ θ(ȳ, z̄)], at any
      [X̄], [Ȳ], [Z̄]: the witness [ȳ'] is [ȳ] by single-valuedness. *)
  Definition rd_rcomp_cancel {N : nat} (X : Fin a -> term Sg N) (Y : Fin b -> term Sg N)
    (Z : Fin c -> term Sg N)
    : rderiv T (rand (rsubst (rcomp ψ θ) (fin_app c a Z X)) (rsubst ψ (fin_app b a Y X)))
        (rsubst θ (fin_app c b Z Y)).
  Proof.
    refine (transport (fun φ => rderiv T (rand φ _) _) (rsubst_rexs b _ _)^ _).
    refine (rd_cut _ _ _ (rd_exs_frob T b _ _) (rd_exs_elim T b _ _ _)).
    pose (W := bvar (Sg := Sg) b N).
    pose (wk := fun {j} (S : Fin j -> term Sg N) i => subst (S i) (ovar (Sg := Sg) b N)).
    refine (transport (fun φ => rderiv T φ _)
              (ap011 rand (ap011 rand (rsubst_rsubst_pw ψ _ _ (fin_app b a W (wk _ X)) _)
                             (rsubst_rsubst_pw θ _ _ (fin_app c b (wk _ Z) W) _))
                 (rsubst_rsubst_pw ψ _ _ (fin_app b a (wk _ Y) (wk _ X)) _))^
              (transport (rderiv T _) (rsubst_rsubst_pw θ _ _ (fin_app c b (wk _ Z) (wk _ Y)) _)^ _)).
    5: { refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_reqs_app T (rd_reqs_refl T _) _)
                                 (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_snd T _ _)))
                   (rd_replace T θ _ _)).
         exact (rd_cut _ _ _ (rd_and_mono T (rd_and_fst T _ _) (rd_refl _)) (rd_single_at T sv _ _ _)). }
    all: subst W wk; blk_pw.
  Defined. (* data: a derivation, which the square and the mediating map use *)

End Cancel.

(** * 3. Composites with a graph *)

Section Graph.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {j c n : nat} (P : rform Sg j)
    (t : Fin c -> term Sg j) (ψ : rform Sg (n + c)%nat).

  (** [P(w̄) ∧ ψ(t̄(w̄), z̄)] and the composite of the graph of [t̄] with
      [ψ] are provably equivalent: introduce [x̄' := t̄(w̄)] one way,
      replace it the other. *)
  Definition rd_graph_comp_intro
    : rderiv T (rand (rwk n P) (rsubst ψ (fin_app n c (bvar n j) (fun i => subst (t i) (ovar n j)))))
        (rcomp (rgraph P t) ψ).
  Proof.
    refine (rd_cut _ _ _ _ (rd_exs_intro T c _ (fun i => subst (t i) (ovar n j)))).
    refine (transport (fun φ => rderiv T _ φ)
              (ap011 rand (rsubst_rsubst_pw _ _ _ (fin_app c j (fun i => subst (t i) (ovar n j)) (ovar n j)) _
                           @ rgraph_at P t _ _)
                 (rsubst_rsubst_pw ψ _ _ (fin_app n c (bvar n j) (fun i => subst (t i) (ovar n j))) _))^ _).
    3: exact (rd_and_intro T _ _ _ (rd_and_intro T _ _ _ (rd_and_fst T _ _) (rd_reqs_refl T _))
                (rd_and_snd T _ _)).
    all: blk_pw.
  Defined. (* data: a derivation, which the square uses *)

  Definition rd_graph_comp_elim
    : rderiv T (rcomp (rgraph P t) ψ)
        (rand (rwk n P) (rsubst ψ (fin_app n c (bvar n j) (fun i => subst (t i) (ovar n j))))).
  Proof.
    refine (rd_exs_elim T c _ _ _).
    pose (t3 := fun i => subst (t i) (blk3 (Sg := Sg) c n j)).
    refine (transport (fun φ => rderiv T (rand φ _) _) (rgraph_at P t _ _)^ _).
    refine (transport (rderiv T _) (ap011 rand (rsubst_rsubst_pw P _ _ (blk3 c n j) _)
                                       (rsubst_rsubst_pw ψ _ _ (fin_app n c (blk2 c n j) t3) _))^ _).
    3: refine (rd_and_intro T _ _ _ (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_fst T _ _))
                 (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_reqs_app T (rd_reqs_refl T _)
                    (rd_reqs_sym T (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_snd T _ _)))) (rd_and_snd T _ _))
                    (rd_replace T ψ _ _))).
    - intro; reflexivity.
    - subst t3; refine (fin_split_ind _ _ _ _ _); intro; rewrite ?fin_app_l, ?fin_app_r.
      + reflexivity.
      + refine (subst_subst _ _ _ @ subst_ext _ _ _ _); intro; reflexivity.
  Defined. (* data: a derivation, which the square uses *)

End Graph.

(** * 4. The pullback object and its projections *)

Section Object.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** [γ(ȳ, z̄)] read as [γ°(z̄, ȳ)]. *)
  Definition rconv {n k : nat} (γ : rform Sg (n + k)%nat) : rform Sg (k + n)%nat
    := rsubst γ (fin_app n k (ovar k n) (bvar k n)).

  (** [∃z̄ (φ(x̄, z̄) ∧ γ(ȳ, z̄))], in scope [k + m]: [φ ; γ°]. *)
  Definition rpb_form {m k n : nat} (φ : rform Sg (n + m)%nat) (γ : rform Sg (n + k)%nat)
    : rform Sg (k + m)%nat
    := rcomp φ (rconv γ).

  Context {m k n : nat} {p : rform Sg m} {q : rform Sg k} {r : rform Sg n}
    {φ : rform Sg (n + m)%nat} {γ : rform Sg (n + k)%nat}.

  Definition rd_pb_dom1 (fφ : RFunctional T p r φ) : rderiv T (rpb_form φ γ) (rwk k p)
    := rd_exs_elim T n _ (rwk k p) (transport (rderiv T _) (rcomp_wk_dom p)
         (rd_cut _ _ _ (rd_and_fst T _ _)
            (rd_cut _ _ _ (rd_subst _ _ _ (rf_dom T _ _ _ fφ)) (rd_and_fst T _ _)))).

  Definition rd_pb_dom2 (fγ : RFunctional T q r γ) : rderiv T (rpb_form φ γ) (rsubst q (bvar k m)).
  Proof.
    refine (rd_exs_elim T n _ _ (rd_cut _ _ _ (rd_and_snd T _ _) _)).
    refine (transport (fun ψ => rderiv T ψ _)
              (rsubst_rsubst_pw γ _ _ (fin_app n k (blk1 n k m) (blk2 n k m)) _)^
              (transport (rderiv T _) (rsubst_rsubst_pw q _ _ (blk2 n k m) _
                                       @ (rsubst_rsubst_pw q _ _ (blk2 n k m) _)^)
                 (rd_cut _ _ _ (rd_subst _ _ _ (rf_dom T _ _ _ fγ)) (rd_and_fst T _ _)))).
    all: unfold rconv; try blk_pw; intro; blk_simp.
  Defined. (* data: a derivation, which the second projection uses *)

  (** The square, [π₁ ; φ ⊢ π₂ ; γ]: open both graphs, and cancel
      [φ(x̄, z̄')] against [∃z̄ (φ(x̄, z̄) ∧ γ(ȳ, z̄))]. *)
  Definition rd_pb_square (fφ : RFunctional T p r φ)
    : rderiv T (rcomp (rgraph (rpb_form φ γ) (ovar k m)) φ) (rcomp (rgraph (rpb_form φ γ) (bvar k m)) γ).
  Proof.
    refine (rd_cut _ _ _ (rd_graph_comp_elim T _ _ _) (rd_cut _ _ _ _ (rd_graph_comp_intro T _ _ _))).
    refine (rd_and_intro T _ _ _ (rd_and_fst T _ _) _).
    refine (transport (fun ψ => rderiv T (rand ψ _) _) (rsubst_ext _ _ _ _)
              (transport (rderiv T _) _ (rd_rcomp_cancel T (rf_single T _ _ _ fφ) (rconv γ)
                 (fun i => subst (ovar k m i) (ovar n (k + m))) (bvar n (k + m))
                 (fun i => subst (bvar k m i) (ovar n (k + m)))))).
    - blk_pw.
    - unfold rconv; apply rsubst_rsubst_pw; blk_pw.
  Defined. (* data: a derivation, which the square in R(T) uses *)

End Object.

(** * 5. The mediating map *)

Section Mediate.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {l m k n : nat} {s : rform Sg l}
    {p : rform Sg m} {q : rform Sg k} {r : rform Sg n} {φ : rform Sg (n + m)%nat}
    {γ : rform Sg (n + k)%nat} {u : rform Sg (m + l)%nat} {v : rform Sg (k + l)%nat}
    (fφ : RFunctional T p r φ) (fu : RFunctional T s p u) (fv : RFunctional T s q v)
    (e : rderiv T (rcomp u φ) (rcomp v γ)).

  (** [φ(x̄, z̄) ∧ u(w̄, x̄) ∧ v(w̄, ȳ) ⊢ γ(ȳ, z̄)], at any [X̄], [Ȳ],
      [W̄], [Z̄]: [u ; φ] holds at [(w̄, z̄)], so [v ; γ] does by [e],
      and [v(w̄, ȳ)] cancels against it. *)
  Definition rd_pb_core {N : nat} (X : Fin m -> term Sg N) (Y : Fin k -> term Sg N)
    (W : Fin l -> term Sg N) (Z : Fin n -> term Sg N)
    : rderiv T (rand (rsubst φ (fin_app n m Z X))
                  (rand (rsubst u (fin_app m l X W)) (rsubst v (fin_app k l Y W))))
        (rsubst γ (fin_app n k Z Y)).
  Proof.
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ _ (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_snd T _ _)))
              (rd_rcomp_cancel T (rf_single T _ _ _ fv) γ W Y Z)).
    refine (rd_cut _ _ _ _ (rd_subst _ _ (fin_app n l Z W) e)).
    refine (rd_cut _ _ _ _ (rd_exs_intro_at T m _ X (fin_app n l Z W))).
    refine (transport (rderiv T _) (ap011 rand (rsubst_rsubst_pw u _ _ (fin_app m l X W) _)
                                       (rsubst_rsubst_pw φ _ _ (fin_app n m Z X) _))^ _).
    3: exact (rd_and_intro T _ _ _ (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_fst T _ _)) (rd_and_fst T _ _)).
    all: blk_pw.
  Defined. (* data: a derivation, which the mediating map uses *)

  (** [u(w̄, x̄) ∧ v(w̄, ȳ) ⊢ ∃z̄ (φ(x̄, z̄) ∧ γ(ȳ, z̄))]: [φ] is total
      on [p(x̄)], which [u] gives. *)
  Definition rd_pb_mediate : rderiv T (rpair u v) (rsubst (rpb_form φ γ) (bvar (k + m) l)).
  Proof.
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_cut _ _ _ (rd_and_fst T _ _)
              (transport (rderiv T _) (rsubst_rexs n φ (pw_x k m l))
                 (rd_cut _ _ _ (transport (rderiv T _) (rpair_dom_at p _ _)
                                  (rd_cut _ _ _ (rd_subst _ _ _ (rf_dom T _ _ _ fu)) (rd_and_snd T _ _)))
                    (rd_subst _ _ _ (rf_total T _ _ _ fφ))))) (rd_refl _)) _).
    refine (rd_cut _ _ _ (rd_exs_frob T n _ _) _).
    refine (transport (rderiv T _) (rsubst_rexs n _ _)^ (rd_exs_mono T n _)).
    pose (wk := fun {j} (S : Fin j -> term Sg ((k + m) + l)%nat) i
                  => subst (S i) (ovar (Sg := Sg) n ((k + m) + l))).
    refine (transport (fun ψ => rderiv T ψ _)
              (ap011 rand (rsubst_ext φ _ (fin_app n m (bvar n _) (wk _ (pw_x k m l))) _)
                 (ap011 rand
                    (rsubst_rsubst_pw u _ _ (fin_app m l (wk _ (pw_x k m l)) (wk _ (ovar (k + m) l))) _)
                    (rsubst_rsubst_pw v _ _ (fin_app k l (wk _ (pw_y k m l)) (wk _ (ovar (k + m) l))) _)))^ _).
    4: refine (transport (rderiv T _)
                 (ap011 rand (rsubst_rsubst_pw φ _ _ (fin_app n m (bvar n _) (wk _ (pw_x k m l))) _)
                    (rsubst_rsubst_pw (rconv γ) _ _ (fin_app k n (wk _ (pw_y k m l)) (bvar n _)) _
                     @ rsubst_rsubst_pw γ _ _ (fin_app n k (bvar n _) (wk _ (pw_y k m l))) _))^
                 (rd_and_intro T _ _ _ (rd_and_fst T _ _) (rd_pb_core _ _ _ _))).
    all: subst wk; unfold pw_x, pw_y, rconv; blk_pw.
  Defined. (* data: a derivation, which the mediating map uses *)

End Mediate.

(** A functional formula is functional into any codomain it implies. *)
Definition rf_cod_change {Sg : FolSig} (T : RegTheory Sg) `{Funext} {m k : nat} {p : rform Sg m}
  {Q Q' : rform Sg k} {h : rform Sg (k + m)%nat} (fh : RFunctional T p Q h)
  (d : rderiv T h (rsubst Q' (bvar k m)))
  : RFunctional T p Q' h
  := Build_RFunctional T _ _ p Q' h (rd_and_intro T _ _ _ (rd_cut _ _ _ (rf_dom T _ _ _ fh) (rd_and_fst T _ _)) d)
       (rf_total T _ _ _ fh) (rf_single T _ _ _ fh).

(** * 6. The universal property *)

Section Pullback.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {a b c : rt_ob (Sg := Sg)}
    (f : rfun T a c) (g : rfun T b c).

  (** [{(x̄, ȳ) | ∃z̄ (φ(x̄, z̄) ∧ γ(ȳ, z̄))}], over representatives. *)
  Definition rt_pb : rt_ob := ((b.1 + a.1)%nat; rpb_form f.1 g.1).

  Definition rfun_pb1 : rfun T rt_pb a
    := (rgraph (rpb_form f.1 g.1) (ovar b.1 a.1); rgraph_functional T (rd_pb_dom1 T f.2)).

  Definition rfun_pb2 : rfun T rt_pb b
    := (rgraph (rpb_form f.1 g.1) (bvar b.1 a.1); rgraph_functional T (rd_pb_dom2 T g.2)).

  Definition rt_pb1 : rt_hom T rt_pb a := class_of _ rfun_pb1.

  Definition rt_pb2 : rt_hom T rt_pb b := class_of _ rfun_pb2.

  Lemma rt_pb_square
    : rt_comp T rt_pb1 (class_of _ f) = rt_comp T rt_pb2 (class_of _ g).
  Proof.
    exact (rt_eq_of_deriv T (rfun_comp T rfun_pb1 f) (rfun_comp T rfun_pb2 g) (rd_pb_square T f.2)).
  Qed.

  (** The pairing of [u] and [v], given [u ; φ ⊢ v ; γ]. *)
  Definition rfun_pb_med {d : rt_ob} (u : rfun T d a) (v : rfun T d b)
    (e : rderiv T (rcomp u.1 f.1) (rcomp v.1 g.1)) : rfun T d rt_pb
    := (rpair u.1 v.1; rf_cod_change T (rpair_functional T u.2 v.2) (rd_pb_mediate T f.2 u.2 v.2 e)).

  (** Uniqueness by η: [h ⊢ ⟨h ; π₁, h ; π₂⟩ ⊢ ⟨u, v⟩], the second
      step from derivations that the equations give merely. *)
  Lemma rt_pb_med_unique `{Univalence} {d : rt_ob} (u : rfun T d a) (v : rfun T d b)
    (e : rderiv T (rcomp u.1 f.1) (rcomp v.1 g.1)) (h : rt_hom T d rt_pb)
    (e1 : rt_comp T h rt_pb1 = class_of _ u) (e2 : rt_comp T h rt_pb2 = class_of _ v)
    : class_of _ (rfun_pb_med u v e) = h.
  Proof.
    revert h e1 e2. srapply Quotient_ind_hprop. intros h e1 e2.
    pose proof (rt_class_path_deriv T (rfun_comp T h rfun_pb1) u e1) as d1.
    pose proof (rt_class_path_deriv T (rfun_comp T h rfun_pb2) v e2) as d2.
    strip_truncations.
    exact (rt_eq_of_deriv T h (rfun_pb_med u v e) (rd_cut _ _ _ (rd_pair_eta T h.2) (rd_rpair_mono T d1 d2)))^.
  Qed.

  (** Butz's Lemma 6.1 (iv). *)
  Theorem ispullback_rt_pb `{Univalence}
    : @IsPullback (rt_cat T) a b c rt_pb (class_of _ f) (class_of _ g) rt_pb1 rt_pb2.
  Proof.
    refine (rt_pb_square, _).
    intros d U V. revert U. srapply Quotient_ind_hprop. intro u.
    revert V. srapply Quotient_ind_hprop. intros v E.
    pose proof (rt_class_path_deriv T (rfun_comp T u f) (rfun_comp T v g) E) as e.
    strip_truncations.
    refine (Build_Contr _ (class_of _ (rfun_pb_med u v e);
                           (rt_eq_of_deriv T (rfun_comp T (rfun_pb_med u v e) rfun_pb1) u
                              (rd_pair_pr1 T u.1 v.1),
                            rt_eq_of_deriv T (rfun_comp T (rfun_pb_med u v e) rfun_pb2) v
                              (rd_pair_pr2 T u.1 v.1))) _).
    intros [h [e1 e2]]. apply path_sigma_hprop. exact (rt_pb_med_unique u v e h e1 e2).
  Qed.

End Pullback.

(** Every cospan of R(T) has a pullback, merely: the object is built
    from representatives, which the classes give only merely. *)
Theorem rt_has_pullbacks {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {a b c : rt_ob (Sg := Sg)}
  (F : rt_hom T a c) (G : rt_hom T b c)
  : merely {P : rt_ob & {p1 : rt_hom T P a & {p2 : rt_hom T P b
      & @IsPullback (rt_cat T) a b c P F G p1 p2}}}.
Proof.
  revert F. srapply Quotient_ind_hprop. intro f.
  revert G. srapply Quotient_ind_hprop. intro g.
  exact (tr (rt_pb T f g; rt_pb1 T f g; rt_pb2 T f g; ispullback_rt_pb T f g)).
Qed.

(** * 7. Examples *)

(** The converse of a formula in one variable on each side swaps them. *)
Example rconv_unfold {Sg : FolSig} (γ : rform Sg (1 + 1)%nat)
  : rconv γ = rsubst γ (fin_app 1 1 (ovar 1 1) (bvar 1 1)) := idpath.

(** The pullback object is a composite. *)
Example rpb_form_unfold {Sg : FolSig} {m k n : nat} (φ : rform Sg (n + m)%nat) (γ : rform Sg (n + k)%nat)
  : rpb_form φ γ = rcomp φ (rconv γ) := idpath.

(** Over the terminal object, the pullback is the product's formula
    with an existential over no variables. *)
Example rpb_form_zero {Sg : FolSig} {m k : nat} (φ : rform Sg (0 + m)%nat) (γ : rform Sg (0 + k)%nat)
  : rpb_form φ γ
    = rexs 0 (rand (rsubst φ (fin_app 0 m (blk1 0 k m) (blk3 0 k m)))
                (rsubst (rconv γ) (fin_app k 0 (blk2 0 k m) (blk1 0 k m))))
  := idpath.

Example rd_rcomp_cancel_type `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : nat}
  {ψ : rform Sg (b + a)%nat} (fψ : RFunctional T (rtop (n := a)) (rtop (n := b)) ψ)
  (θ : rform Sg (c + b)%nat)
  : rderiv T (rand (rsubst (rcomp ψ θ) (fin_app c a (blk1 c b a) (blk3 c b a)))
                (rsubst ψ (fin_app b a (blk2 c b a) (blk3 c b a))))
      (rsubst θ (fin_app c b (blk1 c b a) (blk2 c b a)))
  := rd_rcomp_cancel T (rf_single T _ _ _ fψ) θ _ _ _.

(** The graph of the variables composed with [ψ], both ways. *)
Example rd_graph_comp_tvar `{Funext} {Sg : FolSig} (T : RegTheory Sg) {j n : nat} (P : rform Sg j)
  (ψ : rform Sg (n + j)%nat)
  : rderiv T (rcomp (rgraph P tvar) ψ) (rand (rwk n P) (rsubst ψ (fin_app n j (bvar n j) (ovar n j))))
    * rderiv T (rand (rwk n P) (rsubst ψ (fin_app n j (bvar n j) (ovar n j)))) (rcomp (rgraph P tvar) ψ)
  := (rd_graph_comp_elim T P tvar ψ, rd_graph_comp_intro T P tvar ψ).

Example rf_cod_change_total `{Funext} {Sg : FolSig} (T : RegTheory Sg) {m k : nat} {p : rform Sg m}
  {Q Q' : rform Sg k} {h : rform Sg (k + m)%nat} (fh : RFunctional T p Q h)
  (d : rderiv T h (rsubst Q' (bvar k m)))
  : rf_total T _ _ _ (rf_cod_change T fh d) = rf_total T _ _ _ fh := idpath.

(** The pullback implies both of its factors' domains. *)
Example rd_pb_dom_type `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob (Sg := Sg)}
  (f : rfun T a c) (g : rfun T b c)
  : rderiv T (rpb_form f.1 g.1) (rwk b.1 a.2) * rderiv T (rpb_form f.1 g.1) (rsubst b.2 (bvar b.1 a.1))
  := (rd_pb_dom1 T f.2, rd_pb_dom2 T g.2).

(** The pullback and its projections on representatives. *)
Example rt_pb_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob (Sg := Sg)}
  (f : rfun T a c) (g : rfun T b c)
  : rt_pb T f g = ((b.1 + a.1)%nat; rcomp f.1 (rconv g.1)) := idpath.

Example rfun_pb_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob (Sg := Sg)}
  (f : rfun T a c) (g : rfun T b c)
  : ((rfun_pb1 T f g).1, (rfun_pb2 T f g).1)
    = (rgraph (rpb_form f.1 g.1) (ovar b.1 a.1), rgraph (rpb_form f.1 g.1) (bvar b.1 a.1))
  := idpath.

Example rt_pb_class `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob (Sg := Sg)}
  (f : rfun T a c) (g : rfun T b c)
  : (rt_pb1 T f g, rt_pb2 T f g) = (class_of _ (rfun_pb1 T f g), class_of _ (rfun_pb2 T f g))
  := idpath.

(** The mediating map is the pairing, and its domain derivation ends
    in [rd_pb_mediate]. *)
Example rfun_pb_med_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c d : rt_ob (Sg := Sg)}
  (f : rfun T a c) (g : rfun T b c) (u : rfun T d a) (v : rfun T d b)
  (e : rderiv T (rcomp u.1 f.1) (rcomp v.1 g.1))
  : (rfun_pb_med T f g u v e).1 = rpair u.1 v.1 := idpath.

Example rd_pb_mediate_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c d : rt_ob (Sg := Sg)}
  (f : rfun T a c) (g : rfun T b c) (u : rfun T d a) (v : rfun T d b)
  (e : rderiv T (rcomp u.1 f.1) (rcomp v.1 g.1))
  : rf_dom T _ _ _ (rfun_pb_med T f g u v e).2
    = rd_and_intro T _ _ _ (rd_cut _ _ _ (rf_dom T _ _ _ (rpair_functional T u.2 v.2)) (rd_and_fst T _ _))
        (rd_pb_mediate T f.2 u.2 v.2 e)
  := idpath.

(** The square in R(T) is the class of one derivation. *)
Example rd_pb_square_type `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob (Sg := Sg)}
  (f : rfun T a c) (g : rfun T b c)
  : rderiv T (rfun_comp T (rfun_pb1 T f g) f).1 (rfun_comp T (rfun_pb2 T f g) g).1
  := rd_pb_square T f.2.

(** The core with the variables themselves. *)
Example rd_pb_core_type `{Funext} {Sg : FolSig} (T : RegTheory Sg) {l m k n : nat} {s : rform Sg l}
  {q : rform Sg k} {φ : rform Sg (n + m)%nat} {γ : rform Sg (n + k)%nat} {u : rform Sg (m + l)%nat}
  {v : rform Sg (k + l)%nat} (fv : RFunctional T s q v) (e : rderiv T (rcomp u φ) (rcomp v γ))
  : rderiv T (rand (rsubst φ (fin_app n m (blk1 n m (k + l)) (blk2 n m (k + l))))
                (rand (rsubst u (fin_app m l (blk2 n m (k + l)) (fun i => blk3 n m (k + l) (fin_r k l i))))
                   (rsubst v (fin_app k l (fun j => blk3 n m (k + l) (fin_l k l j))
                                (fun i => blk3 n m (k + l) (fin_r k l i))))))
      (rsubst γ (fin_app n k (blk1 n m (k + l)) (fun j => blk3 n m (k + l) (fin_l k l j))))
  := rd_pb_core T fv e _ _ _ _.
