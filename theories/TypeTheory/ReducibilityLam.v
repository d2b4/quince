(** Abstraction in the reducibility model. With a decoding
    [El (π(u, b)) ≃ Π(x ∈ El u) El (b x)] of the universe's Π codes,
    the abstraction of [(b, b')] is [(λb, (λb)')], where [(λb)'] at a
    point [x], a closed term [u] and a witness [u'] is [b'] at
    [(x, u, u')], read along [app((λb)[ξ x], u) = b[⟨ξ x, u⟩]]. It is a
    composite of equivalences, so an equivalence; it is stable under
    substitution, so the reducibility cwf has a Π-structure, and the
    projection to [M] preserves it.

    Original, following Coquand, "Canonicity and normalization for
    dependent type theory", arXiv 1810.09367v1, section 3.1, pp. 4–5:
    [λ* (b, b') = λb, (λb)'] with [(λb)' ρ ρ' u u' = b' (ρ, u) (ρ', u')],
    which is in [B'(ρ, u)(ρ', u')(app((λb)ρ, u)) = B'(ρ, u)(ρ', u')(b(ρ, u))];
    the source's application is the inverse here, and the stability of
    abstraction, which Theorem 3.1 (p. 5) leaves to checking, is proved.

    Contents:
    1. Witnesses of the Π predicate and their transport
    2. Abstraction and its equivalence
    3. Stability under substitution, so a Π-structure
    4. The projection preserves it

    Layer: TypeTheory.
    Dependencies: ReducibilityPi, ReducibilityCwF, Reducibility, CwFPi,
    CwFMorPi, CwF, NaturalModelCwF, CwFWeaken, CwFTransport; Categories
    Category, Functor, Elements, Comma, Glue; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements Comma Glue.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTransport CwFPi CwFMorPi
  Reducibility ReducibilityCwF ReducibilityPi.

Section ReducibilityLam.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : PiStr M) (U : HSet) (El : U -> HSet)
    (pic : forall u : U, (El u -> U) -> U)
    (El_pic : forall (u : U) (b : El u -> U), El (pic u b) <~> forall x : El u, El (b x))
    (tmc : cwf_ty M (cwf_empty M) -> U)
    (El_tmc : forall X, El (tmc X) <~> cwf_tm M (cwf_empty M; X)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation one := (cwf_empty M).
  Local Notation RTy := (RedTy M U).
  Local Notation RTm := (RedTm M U El).
  Local Notation pred := (red_pi_pred M P U El pic tmc El_tmc).
  Local Notation rpi := (red_pi_ty M P U El pic tmc El_tmc).

  (** * 1. Witnesses of the Π predicate and their transport *)

  (** A witness of a Π code, carried along a path of its domain and of
      its family. *)
  Lemma transport_el_pic {a a' : U} (l : a = a') (F : El a -> U) (F' : El a' -> U)
    (f : forall v, El (F v)) (f' : forall v', El (F' v'))
    (h : forall v, F v = F' (transport El l v))
    (hf : forall v, transport El (h v) (f v) = f' (transport El l v))
    (L : pic a F = pic a' F')
    : transport El L ((El_pic a F)^-1 f) = (El_pic a' F')^-1 f'.
  Proof.
    destruct l. cbn in h, hf.
    assert (ef : (fun v => transport El (h v) (f v)) = f') by (funext v; exact (hf v)).
    destruct ef. clear hf.
    rewrite (path_ishprop L (ap (pic a) (path_forall F F' h))).
    assert (hq : apD10 (path_forall F F' h) = h) by apply eisretr.
    generalize dependent (path_forall F F' h). intros q hq. destruct hq, q. reflexivity.
  Qed.

  (** A witness of the Π predicate from a witness at each closed term
      and each of its witnesses. *)
  Definition red_pi_wit (S : ClSig M) (Pp : Tm (one; S.1) -> U)
    (Qp : forall u : Tm (one; S.1), El (Pp u) -> Tm (one; ty_subst Ty (cwf_inst M u) S.2) -> U)
    (w : Tm (one; pi_ty P S.1 S.2)) (f : forall u (v : El (Pp u)), El (Qp u v (pi_app P w u)))
    : El (pred S Pp Qp w)
    := (El_pic _ _)^-1 (fun c => (El_pic _ _)^-1 (fun v => f (El_tmc S.1 c) v)).

  Example red_pi_wit_code (S : ClSig M) (Pp : Tm (one; S.1) -> U)
    (Qp : forall u : Tm (one; S.1), El (Pp u) -> Tm (one; ty_subst Ty (cwf_inst M u) S.2) -> U)
    (w : Tm (one; pi_ty P S.1 S.2)) (f : forall u (v : El (Pp u)), El (Qp u v (pi_app P w u)))
    (c : El (tmc S.1)) (v : El (Pp (El_tmc S.1 c)))
    : El_pic _ _ (El_pic _ _ (red_pi_wit S Pp Qp w f) c) v = f (El_tmc S.1 c) v.
  Proof. cbn. rewrite !eisretr. reflexivity. Qed.

  (** Witnesses built from witnesses that agree along a path of the
      closed data agree along any path of the codes. *)
  Lemma transport_red_pi_wit {S S' : ClSig M} (E : S = S')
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
    (f : forall u (v : El (Pp u)), El (Qp u v (pi_app P w u)))
    (f' : forall u (v : El (Pp' u)), El (Qp' u v (pi_app P w' u)))
    (hf : forall u u' (e : ((S.1; u) : TT one) = (S'.1; u')) (v : El (Pp u)) (v' : El (Pp' u')),
            transport El (hP u u' e) v = v' ->
            forall L : Qp u v (pi_app P w u) = Qp' u' v' (pi_app P w' u'),
            transport El L (f u v) = f' u' v')
    (L : pred S Pp Qp w = pred S' Pp' Qp' w')
    : transport El L (red_pi_wit S Pp Qp w f) = red_pi_wit S' Pp' Qp' w' f'.
  Proof.
    destruct E. destruct (path_tm_total M w w' hw). unfold red_pi_wit.
    srefine (transport_el_pic idpath _ _ _ _
               (fun c => path_pic U El pic (hP _ _ idpath) _ _
                           (fun v => hQ _ _ idpath v _ idpath _ _ idpath)) _ L).
    intro c. cbn beta.
    srefine (transport_el_pic (hP _ _ idpath) _ _ _ _
               (fun v => hQ _ _ idpath v _ idpath _ _ idpath) _ _).
    intro v. exact (hf _ _ idpath v _ idpath _).
  Qed.

  (** * 2. Abstraction and its equivalence *)

  (** [app(c[g], u) = λ⁻¹(c)[⟨g, u⟩]], along [B[g⁺][⟨id, u⟩] = B[⟨g, u⟩]]. *)
  Lemma red_app_tm {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (g : hom one Γ)
    (c : Tm (Γ; pi_ty P A B)) (u : Tm (one; ty_subst Ty g A))
    : transport (fun B' => Tm (one; B')) (red_inst_ty M B g u) (pi_app P (pi_tm_subst M P g c) u)
      = tm_subst Ty Tm (cwf_pair M g u) (pi_unlam M P c).
  Proof.
    apply total_path_transport.
    refine (ap (fun x => total_tm_fmor M (cwf_inst M u) (ty_subst Ty (cwf_weaken M g A) B; x))
              (pi_unlam_subst M P g c) @ _).
    refine ((total_tm_fmor_comp M (cwf_weaken M g A) (cwf_inst M u) (B; pi_unlam M P c))^ @ _).
    exact (ap (fun k => total_tm_fmor M k (B; pi_unlam M P c)) (cwf_inst_weaken M g u)).
  Qed.

  (** [b[⟨g, u⟩] = app((λb)[g], u)], the path the source reads [b'] along. *)
  Definition red_lam_pt {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (g : hom one Γ)
    (b : Tm (cwf_ext M Γ A; B)) (u : Tm (one; ty_subst Ty g A))
    : tm_subst Ty Tm (cwf_pair M g u) b
      = transport (fun B' => Tm (one; B')) (red_inst_ty M B g u)
          (pi_app P (pi_tm_subst M P g (pi_lam P b)) u)
    := (red_app_tm g (pi_lam P b) u
        @ ap (tm_subst Ty Tm (cwf_pair M g u)) (@eissect _ _ _ (pi_lam_equiv M P Γ A B) b))^.

  (** [(λb)' x u u' = b' (x, u, u')]. *)
  Definition red_lam_wit {G : red_ctx M} (T : RTy G) (B : RTy (red_ext M U El G T))
    (b : Tm (cwf_ext M G.2.1 T.1; B.1))
    (b' : forall z : red_ext_set M U El G T,
            El (B.2 z (tm_subst Ty Tm (cwf_pair M (G.2.2 z.1) z.2.1) b)))
    (x : G.1) : El ((rpi T B).2 x (tm_subst Ty Tm (G.2.2 x) (pi_lam P b)))
    := red_pi_wit (clsig_at M T.1 B.1 (G.2.2 x)) (T.2 x) _ _
         (fun u v => transport El (ap (B.2 (x; (u; v))) (red_lam_pt (G.2.2 x) b u)) (b' (x; (u; v)))).

  (** The same map, as a composite of equivalences: currying, the
      codes of closed terms, the decoding twice, and transport. *)
  Definition red_lam_wit_equiv {G : red_ctx M} (T : RTy G) (B : RTy (red_ext M U El G T))
    (b : Tm (cwf_ext M G.2.1 T.1; B.1))
    : (forall z : red_ext_set M U El G T,
         El (B.2 z (tm_subst Ty Tm (cwf_pair M (G.2.2 z.1) z.2.1) b)))
      <~> (forall x : G.1, El ((rpi T B).2 x (tm_subst Ty Tm (G.2.2 x) (pi_lam P b))))
    := equiv_functor_forall_id
         (fun x => (El_pic _ _)^-1
                   oE equiv_functor_forall_id
                        (fun c => (El_pic _ _)^-1
                                  oE equiv_functor_forall_id
                                       (fun v => equiv_transport El
                                                   (ap (B.2 (x; (El_tmc _ c; v)))
                                                      (red_lam_pt (G.2.2 x) b (El_tmc _ c)))))
                   oE equiv_functor_forall_pb (El_tmc _))
       oE equiv_functor_forall_id (fun x => (equiv_sig_ind _)^-1)
       oE (equiv_sig_ind _)^-1.

  Example red_lam_wit_equiv_fun {G : red_ctx M} (T : RTy G) (B : RTy (red_ext M U El G T))
    (b : Tm (cwf_ext M G.2.1 T.1; B.1))
    : equiv_fun (red_lam_wit_equiv T B b) = red_lam_wit T B b
    := idpath.

  (** [λ* (b, b') = (λb, (λb)')]. *)
  Definition red_lam {G : red_ctx M} {T : RTy G} {B : RTy (red_ext M U El G T)}
    (b : RTm (red_ext M U El G T) B) : RTm G (rpi T B)
    := (pi_lam P b.1; red_lam_wit T B b.1 b.2).

  Example red_lam_fst {G : red_ctx M} {T : RTy G} {B : RTy (red_ext M U El G T)}
    (b : RTm (red_ext M U El G T) B) : (red_lam b).1 = pi_lam P b.1
    := idpath.

  Lemma isequiv_red_lam {G : red_ctx M} (T : RTy G) (B : RTy (red_ext M U El G T))
    : IsEquiv (@red_lam G T B).
  Proof.
    exact (@isequiv_functor_sigma _ _ _ _ (pi_lam P) (pi_lam_equiv M P _ _ _) (red_lam_wit T B)
             (fun b => equiv_isequiv (red_lam_wit_equiv T B b))).
  Defined. (* computes: its inverse unlams the term and applies the witness *)

  (** * 3. Stability under substitution, so a Π-structure *)

  (** Witnesses of a term at equal points agree along any codes. *)
  Lemma red_wit_path {G : red_ctx M} {T : RTy G} (N : RTm G T) {x x' : G.1} (p : x = x') {c : U}
    (l : T.2 x (tm_subst Ty Tm (G.2.2 x) N.1) = c) (l' : T.2 x' (tm_subst Ty Tm (G.2.2 x') N.1) = c)
    : transport El l (N.2 x) = transport El l' (N.2 x').
  Proof. destruct p. apply transport_el_path. Qed.

  (** [(λb)[s] = λ(b[m⁺])] in [M], with their types. *)
  Lemma red_lam_subst_fst {G G' : red_ctx M} (m : hom G' G) (T : RTy G)
    (B : RTy (red_ext M U El G T)) (b : Tm (cwf_ext M G.2.1 T.1; B.1))
    : ((ty_subst Ty (snd m.1) (pi_ty P T.1 B.1); tm_subst Ty Tm (snd m.1) (pi_lam P b)) : TT G'.2.1)
      = (pi_ty P (ty_subst Ty (snd m.1) T.1)
           (ty_subst Ty (snd (cwf_weaken (red_cwf M U El) m T).1) B.1);
         pi_lam P (tm_subst Ty Tm (snd (cwf_weaken (red_cwf M U El) m T).1) b)).
  Proof.
    refine ((total_transport_fwd M (pi_ty_subst M P _ _ (snd m.1) T.1 B.1) _)^ @ _).
    refine (ap (fun t => (_; t) : TT G'.2.1) (pi_lam_subst M P _ _ (snd m.1) T.1 B.1 b) @ _).
    exact (ap (fun k => (pi_ty P (ty_subst Ty (snd m.1) T.1) (ty_subst Ty k B.1);
                         pi_lam P (tm_subst Ty Tm k b)) : TT G'.2.1)
             (red_weaken_snd M U El m T)).
  Qed.

  Theorem red_lam_subst {G G' : red_ctx M} (m : hom G' G) (T : RTy G)
    (B : RTy (red_ext M U El G T)) (b : RTm (red_ext M U El G T) B)
    : transport (fun B' => RTm G' B') (red_pi_ty_subst M P U El pic tmc El_tmc m T B)
        (tm_subst (red_ty M U) (red_tm M U El) m (red_lam b))
      = red_lam (tm_subst (red_ty M U) (red_tm M U El) (cwf_weaken (red_cwf M U El) m T) b).
  Proof.
    srefine (path_redtm M U El _ _ _ _).
    - apply path_tm_total.
      refine (red_tm_transport_fam_fst M U El (fun B0 => B0) _ _ @ _).
      exact (red_lam_subst_fst m T B b.1).
    - intros y l.
      refine (ap (transport El l) (red_tm_transport_fam M U El (fun B0 => B0) _ _ y).2 @ _).
      unfold red_lam, tm_subst; cbn [fmor red_tm red_tm_fmor red_tm_sub pr1 pr2 transport].
      rewrite <- !transport_pp. unfold red_lam_wit.
      srefine (transport_red_pi_wit
                 (path_clsig M (snd m.1) T.1 B.1 _ (red_weaken_snd M U El m T) (G'.2.2 y) _
                    (red_sq M m y)^)
                 _ _ _ _ _ _ _ _ _ _ _ _ _).
      + intros u u' eu. cbn beta. apply (ap (T.2 (fst m.1 y))). apply path_tm_total.
        exact (eu @ (total_transport_fwd M _ _)^).
      + intros u u' eu v v' hv t t' ht. cbn beta.
        srefine (red_ty_ap M U B (red_weaken_pt M U El m T y u u' eu v v' _ hv) _ _ _).
        refine (total_transport_fwd M _ _ @ ht @ _). symmetry.
        exact (total_transport_fwd M _ _ @ total_transport_fwd M _ _).
      + refine (total_transport_fwd M _ _ @ _ @ (total_transport_fwd M _ _)^).
        refine (ap (fun g => total_tm_fmor M g ((pi_ty P T.1 B.1; pi_lam P b.1) : TT G.2.1)) (red_sq M m y)
                @ total_tm_fmor_comp M _ _ _ @ _).
        exact (ap (total_tm_fmor M (G'.2.2 y)) (red_lam_subst_fst m T B b.1)).
      + intros u u' eu v v' hv L. cbn beta. rewrite <- !transport_pp.
        exact (red_wit_path b (red_weaken_pt M U El m T y u u' eu v v' _ hv) _ _).
  Qed.

  (** The reducibility cwf has Π-types. *)
  Definition red_pi_str : PiStr (red_cwf M U El)
    := @Build_PiStr _ _ (red_cwf M U El) (fun G T B => rpi T B) (fun G T B => @red_lam G T B)
         (fun G T B => isequiv_red_lam T B)
         (fun G G' m T B => red_pi_ty_subst M P U El pic tmc El_tmc m T B)
         (fun G G' m T B b => red_lam_subst m T B b).

  (** Its inverse of abstraction unlams the term of [M]. *)
  Example red_pi_str_unlam {G : red_ctx M} {T : RTy G} {B : RTy (red_ext M U El G T)}
    (c : RTm G (rpi T B))
    : (pi_unlam (red_cwf M U El) red_pi_str c).1 = pi_unlam M P c.1
    := idpath.

  (** * 4. The projection preserves it *)

  Definition red_proj_pi : PreservesPi (red_proj M U El) red_pi_str P
    := @Build_PreservesPi _ _ _ (red_cwf M U El) M (red_proj M U El) red_pi_str P
         (fun G T B => idpath) (fun G T B b => idpath).

  Example red_proj_pi_ty {G : red_ctx M} (T : RTy G) (B : RTy (red_ext M U El G T))
    : pres_pi_ty red_proj_pi G T B = idpath
    := idpath.

End ReducibilityLam.
