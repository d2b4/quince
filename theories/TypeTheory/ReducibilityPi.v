(** The Π type of the reducibility model and its substitution law. Over
    a Π-structure on the cwf [M] and a universe [(U, El)] with codes
    [π(u, b)] for Π over a code and codes [⌜X⌝] for the closed terms of
    a closed type [X], the predicate of [Π (A, P) (B, Q)] at a point [x]
    and a closed term [w] of [(Π A B)[ξ x]] is the code of the functions
    taking each closed term [u] of [A[ξ x]] and each witness [u'] of
    [P x u] to a witness of [Q] at [(x, u, u')] and [app(w, u)]. The
    predicate is stated once over the closed data [(X, Y)] with
    [X : Ty 1] and [Y : Ty (1.X)], and is invariant along paths of such
    data; substitution moves the data along such a path, which gives the
    substitution law [(Π T B)[m] = Π (T[m]) (B[m⁺])].

    Original, following Coquand, "Canonicity and normalization for
    dependent type theory", arXiv 1810.09367v1, section 3.1, p. 4: the
    operation [Π* (A, A') (B, B') = Π A B, (Π A B)'], where
    [(Π A B)'ρρ'(w)] is the set
    [Π(u ∈ |Aρ|) Π(u' ∈ A'ρρ'(u)) B'(ρ, u)(ρ', u')(app(w, u))]; here
    that set is a code, so the universe has codes for Π over codes and
    for closed terms, and the substitution law, which the source leaves
    to checking (Theorem 3.1, p. 5), is proved.

    Contents:
    1. Closed data and paths of it
    2. The Π predicate
    3. The Π type and its substitution law

    Layer: TypeTheory.
    Dependencies: ReducibilityCwF, Reducibility, CwFPi, CwF,
    NaturalModelCwF, CwFWeaken, CwFTransport; Categories Category,
    Functor, Elements, Comma, Glue; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements Comma Glue.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTransport CwFPi
  Reducibility ReducibilityCwF.

Section ReducibilityPi.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : PiStr M) (U : HSet) (El : U -> HSet)
    (pic : forall u : U, (El u -> U) -> U)
    (tmc : cwf_ty M (cwf_empty M) -> U)
    (El_tmc : forall X, El (tmc X) <~> cwf_tm M (cwf_empty M; X)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation one := (cwf_empty M).
  Local Notation RTy := (RedTy M U).

  (** * 1. Closed data and paths of it *)

  (** A closed type with a type over its comprehension. *)
  Definition ClSig : Type := {X : Ty one & Ty (cwf_ext M one X)}.

  (** [g⁺ ∘ ⟨id, u⟩ = ⟨g, u⟩]. *)
  Lemma cwf_inst_weaken {Γ Δ : C} (g : hom Δ Γ) {A : Ty Γ} (u : Tm (Δ; ty_subst Ty g A))
    : cat_comp (cwf_inst M u) (cwf_weaken M g A) = cwf_pair M g u.
  Proof.
    apply path_cwf_ext.
    - refine (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken M g A) @ assoc _ _ _ @ _).
      exact (ap (fun k => cat_comp k g) (cwf_p_inst M u) @ id_left g @ (cwf_p_pair M g u)^).
    - refine (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M _) (cwf_ext_tm_weaken M g A) @ _).
      exact ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_inst M u @ (cwf_ext_tm_pair M g u)^).
  Qed.

  (** Substitutions out of [Θ.X], carried along a path of [X]. *)
  Lemma transport_ext_ty_subst {Θ Ξ : C} {X X' : Ty Θ} (e : X = X') (k : hom (cwf_ext M Θ X) Ξ)
    (B : Ty Ξ)
    : transport (fun Z => Ty (cwf_ext M Θ Z)) e (ty_subst Ty k B)
      = ty_subst Ty (transport (fun Z => hom (cwf_ext M Θ Z) Ξ) e k) B.
  Proof. destruct e. reflexivity. Qed.

  Lemma transport_ext_comp {Θ Ξ Ξ' : C} {X X' : Ty Θ} (e : X = X') (k : hom (cwf_ext M Θ X) Ξ)
    (r : hom Ξ Ξ')
    : cat_comp (transport (fun Z => hom (cwf_ext M Θ Z) Ξ) e k) r
      = transport (fun Z => hom (cwf_ext M Θ Z) Ξ') e (cat_comp k r).
  Proof. destruct e. reflexivity. Qed.

  Lemma transport_ext_p {Θ Ξ : C} {X X' : Ty Θ} (e : X = X') (r : hom Θ Ξ)
    : transport (fun Z => hom (cwf_ext M Θ Z) Ξ) e (cat_comp (cwf_p M Θ X) r)
      = cat_comp (cwf_p M Θ X') r.
  Proof. destruct e. reflexivity. Qed.

  Lemma transport_ext_tm {Θ Γ : C} {A : Ty Γ} {X X' : Ty Θ} (e : X = X')
    (k : hom (cwf_ext M Θ X) (cwf_ext M Γ A))
    : cwf_ext_tm M (transport (fun Z => hom (cwf_ext M Θ Z) (cwf_ext M Γ A)) e k)
      = transport (fun Z => TT (cwf_ext M Θ Z)) e (cwf_ext_tm M k).
  Proof. destruct e. reflexivity. Qed.

  Lemma transport_ext_el {Θ : C} {X X' : Ty Θ} (e : X = X')
    : transport (fun Z => TT (cwf_ext M Θ Z)) e (cwf_total_el M Θ X) = cwf_total_el M Θ X'.
  Proof. destruct e. reflexivity. Qed.

  (** [(h · s)⁺ = h⁺ · s⁺], along [A[h · s] = A[s][h]]. *)
  Lemma cwf_weaken_comp {Γ Δ Θ : C} (h : hom Θ Δ) (s : hom Δ Γ) (A : Ty Γ)
    : transport (fun Z => hom (cwf_ext M Θ Z) (cwf_ext M Γ A)) (ty_subst_comp Ty h s A)
        (cwf_weaken M (cat_comp h s) A)
      = cat_comp (cwf_weaken M h (ty_subst Ty s A)) (cwf_weaken M s A).
  Proof.
    apply path_cwf_ext.
    - refine (transport_ext_comp _ _ _
                @ ap (transport (fun Z => hom (cwf_ext M Θ Z) Γ) (ty_subst_comp Ty h s A))
                     (cwf_p_weaken M _ A)
                @ transport_ext_p _ _ @ _).
      refine (_ @ (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken M s A) @ assoc _ _ _
                   @ ap (fun k => cat_comp k s) (cwf_p_weaken M h _) @ assoc' _ _ _)^).
      reflexivity.
    - refine (transport_ext_tm _ _
                @ ap (transport (fun Z => TT (cwf_ext M Θ Z)) (ty_subst_comp Ty h s A))
                     (cwf_ext_tm_weaken M _ A)
                @ transport_ext_el _ @ _).
      refine (_ @ (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M _) (cwf_ext_tm_weaken M s A))^).
      exact ((cwf_ext_tm_weaken M h _)^ @ cwf_ext_tm_subst M _).
  Qed.

  (** The closed data of [A] and [B] at a closed substitution [g]. *)
  Definition clsig_at {Γ : C} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (g : hom one Γ) : ClSig
    := (ty_subst Ty g A; ty_subst Ty (cwf_weaken M g A) B).

  Example clsig_at_fst {Γ : C} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (g : hom one Γ)
    : (clsig_at A B g).1 = ty_subst Ty g A
    := idpath.

  (** The data of [A] and [B] at [h · s] is that of [A[s]] and [B[s⁺]]
      at [h]. *)
  Lemma path_clsig {Γ Δ : C} (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
    (k : hom (cwf_ext M Δ (ty_subst Ty s A)) (cwf_ext M Γ A)) (hk : cwf_weaken M s A = k)
    (h : hom one Δ) (g : hom one Γ) (eg : cat_comp h s = g)
    : clsig_at A B g = clsig_at (ty_subst Ty s A) (ty_subst Ty k B) h.
  Proof.
    destruct hk, eg. srapply path_sigma'.
    - exact (ty_subst_comp Ty h s A).
    - cbn. refine (transport_ext_ty_subst _ _ _ @ _).
      exact (ap (fun k => ty_subst Ty k B) (cwf_weaken_comp h s A) @ ty_subst_comp Ty _ _ B).
  Qed.

  (** * 2. The Π predicate *)

  (** [Π(u ∈ |X|) Π(u' ∈ Pp u) Qp u u' (app(w, u))], as a code. *)
  Definition red_pi_pred (S : ClSig) (Pp : Tm (one; S.1) -> U)
    (Qp : forall u : Tm (one; S.1), El (Pp u) -> Tm (one; ty_subst Ty (cwf_inst M u) S.2) -> U)
    (w : Tm (one; pi_ty P S.1 S.2)) : U
    := pic (tmc S.1) (fun c => pic (Pp (El_tmc S.1 c))
                                 (fun v => Qp (El_tmc S.1 c) v (pi_app P w (El_tmc S.1 c)))).

  Example red_pi_pred_code (S : ClSig) (Pp : Tm (one; S.1) -> U)
    (Qp : forall u : Tm (one; S.1), El (Pp u) -> Tm (one; ty_subst Ty (cwf_inst M u) S.2) -> U)
    (w : Tm (one; pi_ty P S.1 S.2))
    : red_pi_pred S Pp Qp w
      = pic (tmc S.1) (fun c => pic (Pp (El_tmc S.1 c)) (fun v => Qp _ v (pi_app P w _)))
    := idpath.

  Lemma path_pic {a a' : U} (l : a = a') (F : El a -> U) (F' : El a' -> U)
    (h : forall v, F v = F' (transport El l v))
    : pic a F = pic a' F'.
  Proof. destruct l. apply ap. funext v. exact (h v). Qed.

  (** The predicate is invariant along a path of the closed data, for
      predicates that agree at terms equal with their types. *)
  Lemma path_red_pi_pred {S S' : ClSig} (E : S = S')
    (Pp : Tm (one; S.1) -> U) (Pp' : Tm (one; S'.1) -> U)
    (Qp : forall u : Tm (one; S.1), El (Pp u) -> Tm (one; ty_subst Ty (cwf_inst M u) S.2) -> U)
    (Qp' : forall u : Tm (one; S'.1), El (Pp' u) -> Tm (one; ty_subst Ty (cwf_inst M u) S'.2) -> U)
    (w : Tm (one; pi_ty P S.1 S.2)) (w' : Tm (one; pi_ty P S'.1 S'.2))
    (hP : forall u u', ((S.1; u) : TT one) = (S'.1; u') -> Pp u = Pp' u')
    (hQ : forall u u' (e : ((S.1; u) : TT one) = (S'.1; u')) (v : El (Pp u)) (v' : El (Pp' u')),
            transport El (hP u u' e) v = v' ->
            forall t t', ((ty_subst Ty (cwf_inst M u) S.2; t) : TT one)
                         = (ty_subst Ty (cwf_inst M u') S'.2; t') ->
            Qp u v t = Qp' u' v' t')
    (hw : ((pi_ty P S.1 S.2; w) : TT one) = (pi_ty P S'.1 S'.2; w'))
    : red_pi_pred S Pp Qp w = red_pi_pred S' Pp' Qp' w'.
  Proof.
    destruct E. destruct (path_tm_total M w w' hw).
    unfold red_pi_pred. apply ap. funext c.
    srefine (path_pic (hP _ _ idpath) _ _ _).
    intro v. exact (hQ _ _ idpath v _ idpath _ _ idpath).
  Qed.

  (** * 3. The Π type and its substitution law *)

  (** [B[g⁺][⟨id, u⟩] = B[⟨g, u⟩]]. *)
  Definition red_inst_ty {Γ : C} {A : Ty Γ} (B : Ty (cwf_ext M Γ A)) (g : hom one Γ)
    (u : Tm (one; ty_subst Ty g A))
    : ty_subst Ty (cwf_inst M u) (ty_subst Ty (cwf_weaken M g A) B) = ty_subst Ty (cwf_pair M g u) B
    := (ty_subst_comp Ty _ _ B)^ @ ap (fun k => ty_subst Ty k B) (cwf_inst_weaken g u).

  (** [Π (A, P) (B, Q)]: at [x], the predicate of [app(w, u)] at
      [(x, u, u')], for every [u] and [u']. *)
  Definition red_pi_ty {G : red_ctx M} (T : RTy G) (B : RTy (red_ext M U El G T)) : RTy G
    := (pi_ty P T.1 B.1;
        fun x w => red_pi_pred (clsig_at T.1 B.1 (G.2.2 x)) (T.2 x)
                     (fun u v t => B.2 (x; (u; v))
                                     (transport (fun B' => Tm (one; B')) (red_inst_ty B.1 (G.2.2 x) u) t))
                     (transport (fun B' => Tm (one; B')) (pi_ty_subst M P G.2.1 one (G.2.2 x) T.1 B.1) w)).

  Example red_pi_ty_fst {G : red_ctx M} (T : RTy G) (B : RTy (red_ext M U El G T))
    : (red_pi_ty T B).1 = pi_ty P T.1 B.1
    := idpath.

  (** A predicate agrees along a path of points, at terms equal with
      their types. *)
  Lemma red_ty_ap {G : red_ctx M} (T : RTy G) {x x' : G.1} (p : x = x')
    (t : Tm (one; ty_subst Ty (G.2.2 x) T.1)) (t' : Tm (one; ty_subst Ty (G.2.2 x') T.1))
    (h : ((ty_subst Ty (G.2.2 x) T.1; t) : TT one) = (ty_subst Ty (G.2.2 x') T.1; t'))
    : T.2 x t = T.2 x' t'.
  Proof. destruct p. apply ap. exact (path_tm_total M t t' h). Qed.

  (** The second part of [m⁺] is [s⁺]. *)
  Lemma red_weaken_snd {G G' : red_ctx M} (m : hom G' G) (T : RTy G)
    : cwf_weaken M (snd m.1) T.1 = snd (cwf_weaken (red_cwf M U El) m T).1.
  Proof.
    unfold cwf_weaken at 2. cbn. srefine (path_cwf_pair M _ _ idpath _).
    refine (total_transport_fwd M _ _ @ _). symmetry.
    exact (red_tm_transport_fam_fst M U El
             (fun B : RTy (red_ext M U El G' (red_ty_fmor M U m T)) => B)
             (ty_subst_comp (red_ty M U) (red_p M U El G' (red_ty_fmor M U m T)) m T)^
             (red_q M U El G' (red_ty_fmor M U m T))).
  Qed.

  (** A point of [G.T] over [f y] is the image under [m⁺] of a point
      over [y] whose term and witness agree with it. *)
  Lemma red_weaken_pt {G G' : red_ctx M} (m : hom G' G) (T : RTy G) (y : G'.1)
    (u : Tm (one; ty_subst Ty (G.2.2 (fst m.1 y)) T.1))
    (u' : Tm (one; ty_subst Ty (G'.2.2 y) (ty_subst Ty (snd m.1) T.1)))
    (eu : ((ty_subst Ty (G.2.2 (fst m.1 y)) T.1; u) : TT one)
          = (ty_subst Ty (G'.2.2 y) (ty_subst Ty (snd m.1) T.1); u'))
    (v : El (T.2 (fst m.1 y) u)) (v' : El ((ty_subst (red_ty M U) m T).2 y u'))
    (l : T.2 (fst m.1 y) u = (ty_subst (red_ty M U) m T).2 y u') (hv : transport El l v = v')
    : ((fst m.1 y; (u; v)) : red_ext_set M U El G T)
      = fst (cwf_weaken (red_cwf M U El) m T).1 (y; (u'; v')).
  Proof.
    pose (E := red_ext M U El G' (red_ty_fmor M U m T)).
    pose (eq := (ty_subst_comp (red_ty M U) (red_p M U El G' (red_ty_fmor M U m T)) m T)^).
    pose (q := red_q M U El G' (red_ty_fmor M U m T)).
    srefine (path_sigma' _ idpath (path_sigma' _ _ _)).
    - apply path_tm_total. refine (eu @ _). symmetry.
      refine (total_transport_fwd M _ _ @ _).
      refine (ap (total_tm_fmor M (cwf_pair M ((G'.2).2 y) u'))
                (red_tm_transport_fam_fst M U El (fun B0 : RTy E => B0) eq q) @ _).
      exact ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_pair M _ _).
    - refine (transport_compose El (T.2 (fst m.1 y)) _ _ @ _).
      refine (_ @ ((red_tm_transport_fam M U El (fun B0 : RTy E => B0) eq q (y; u'; v')).2)^).
      cbn. rewrite <- hv. rewrite <- !transport_pp. apply transport_el_path.
  Qed.

  Theorem red_pi_ty_subst {G G' : red_ctx M} (m : hom G' G) (T : RTy G)
    (B : RTy (red_ext M U El G T))
    : ty_subst (red_ty M U) m (red_pi_ty T B)
      = red_pi_ty (ty_subst (red_ty M U) m T)
          (ty_subst (red_ty M U) (cwf_weaken (red_cwf M U El) m T) B).
  Proof.
    srefine (path_redty M U _ _ _ _).
    - exact (pi_ty_subst M P _ _ (snd m.1) T.1 B.1
             @ ap (fun k => pi_ty P (ty_subst Ty (snd m.1) T.1) (ty_subst Ty k B.1))
                  (red_weaken_snd m T)).
    - intros y t t' e. cbn.
      srefine (path_red_pi_pred
                 (path_clsig (snd m.1) T.1 B.1 _ (red_weaken_snd m T) (G'.2.2 y) _ (red_sq M m y)^)
                 _ _ _ _ _ _ _ _ _).
      + intros u u' eu. cbn beta. apply (ap (T.2 (fst m.1 y))). apply path_tm_total.
        exact (eu @ (total_transport_fwd M _ _)^).
      + intros u u' eu v v' hv t0 t0' ht. cbn beta.
        srefine (red_ty_ap B (red_weaken_pt m T y u u' eu v v' _ hv) _ _ _).
        refine (total_transport_fwd M _ _ @ ht @ _). symmetry.
        exact (total_transport_fwd M _ _ @ total_transport_fwd M _ _).
      + exact (total_transport_fwd M _ _ @ total_transport_fwd M _ _ @ e
               @ (total_transport_fwd M _ _)^).
  Qed.

End ReducibilityPi.
