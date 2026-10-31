(** The category laws of R(T), up to provable equivalence. The
    identity [p(x̄) ∧ x̄ = x̄'] is a unit for the composite
    [∃ȳ (γ(x̄, ȳ) ∧ χ(ȳ, z̄))] on both sides, and the composite is
    associative: both bracketings are [∃z̄ ∃ȳ (γ ∧ χ ∧ ω)]. Each law is
    a pair of derivations; the unit laws use replacement one way and
    introduction at the outer variables the other, and associativity
    uses Frobenius and introduction at two blocks at once.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, pp. 26-27,
    which concludes "summing up this construction we get a small
    category R(T)" without proving the laws. Only the unit laws use
    functionality, and only the domain condition: [γ ⊢ p(x̄)] on the
    left, [γ ⊢ q(ȳ)] on the right.

    Contents:
    1. Substitutions through blocks, pointwise
    2. Equations between tuples
    3. The unit laws
    4. Associativity
    5. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose;
    TypeTheory Binding, Substitution; Hierarchy FinSets, FinBlocks;
    HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose.

(** * 1. Substitutions through blocks, pointwise *)

Section Pointwise.

  Context {Sg : FolSig} `{Funext}.

  Lemma rsubst_reqs_pw {k m n : nat} (s t : Fin k -> term Sg m) (σ : Fin m -> term Sg n)
    (s' t' : Fin k -> term Sg n) (hs : forall i, subst (s i) σ = s' i)
    (ht : forall i, subst (t i) σ = t' i)
    : rsubst (reqs s t) σ = reqs s' t'.
  Proof. exact (rsubst_reqs s t σ @ ap011 reqs (path_forall _ _ hs) (path_forall _ _ ht)). Qed.

  (** Weakening under the first block reads the other two. *)
  Lemma rwk_blk {a b c : nat} (φ : rform Sg (b + c)%nat)
    : rwk a φ = rsubst φ (fin_app b c (blk2 a b c) (blk3 a b c)).
  Proof. apply rsubst_ext. blk_pw. Qed.

  (** The identity on the left: [p(x̄) ∧ x̄ = ȳ'] in the composite, and
      at the witness [ȳ' := x̄]. *)
  Lemma lid_eqs {m k : nat}
    : rsubst (reqs (ovar (Sg := Sg) m m) (bvar m m)) (fin_app m m (blk1 m k m) (blk3 m k m))
      = reqs (blk3 m k m) (blk1 m k m).
  Proof. apply rsubst_reqs_pw; intro; blk_simp. Qed.

  Lemma lid_p {m k : nat} (p : rform Sg m)
    : rsubst (rsubst (rwk m p) (fin_app m m (blk1 m k m) (blk3 m k m)))
        (fin_app m (k + m) (ovar k m) tvar)
      = rwk k p.
  Proof. apply rsubst3_pw; intro; blk_simp. Qed.

  Lemma lid_eqs2 {m k : nat}
    : rsubst (rsubst (reqs (ovar (Sg := Sg) m m) (bvar m m)) (fin_app m m (blk1 m k m) (blk3 m k m)))
        (fin_app m (k + m) (ovar k m) tvar)
      = reqs (ovar k m) (ovar k m).
  Proof. refine (ap (fun φ => rsubst φ _) lid_eqs @ _). apply rsubst_reqs_pw; intro; blk_simp. Qed.

  Lemma lid_g {m k : nat} (γ : rform Sg (k + m)%nat)
    : rsubst (rsubst γ (fin_app k m (blk2 m k m) (blk1 m k m))) (fin_app m (k + m) (ovar k m) tvar)
      = γ.
  Proof. refine (rsubst_rsubst_pw γ _ _ tvar _ @ rsubst_var γ). blk_pw. Qed.

  (** The identity on the right: [q(ȳ) ∧ ȳ = z̄] in the composite, and
      at the witness [ȳ := z̄]. *)
  Lemma rid_eqs {m k : nat}
    : rsubst (reqs (ovar (Sg := Sg) k k) (bvar k k)) (fin_app k k (blk2 k k m) (blk1 k k m))
      = reqs (blk1 k k m) (blk2 k k m).
  Proof. apply rsubst_reqs_pw; intro; blk_simp. Qed.

  Lemma rid_g {m k : nat} (γ : rform Sg (k + m)%nat)
    : rsubst (rsubst γ (fin_app k m (blk1 k k m) (blk3 k k m))) (fin_app k (k + m) (bvar k m) tvar)
      = γ.
  Proof. refine (rsubst_rsubst_pw γ _ _ tvar _ @ rsubst_var γ). blk_pw. Qed.

  Lemma rid_q {m k : nat} (q : rform Sg k)
    : rsubst (rsubst (rwk k q) (fin_app k k (blk2 k k m) (blk1 k k m)))
        (fin_app k (k + m) (bvar k m) tvar)
      = rsubst q (bvar k m).
  Proof. apply rsubst3_pw; intro; blk_simp. Qed.

  Lemma rid_eqs2 {m k : nat}
    : rsubst (rsubst (reqs (ovar (Sg := Sg) k k) (bvar k k)) (fin_app k k (blk2 k k m) (blk1 k k m)))
        (fin_app k (k + m) (bvar k m) tvar)
      = reqs (bvar k m) (bvar k m).
  Proof. refine (ap (fun φ => rsubst φ _) rid_eqs @ _). apply rsubst_reqs_pw; intro; blk_simp. Qed.

End Pointwise.

(** * 2. Equations between tuples *)

Section Tuples.

  Context {Sg : FolSig} (T : RegTheory Sg).

  Definition rd_reqs_sym {n a : nat} {χ0 : rform Sg n} {s t : Fin a -> term Sg n}
    (d : rderiv T χ0 (reqs s t)) : rderiv T χ0 (reqs t s)
    := rd_rconj_intro T _ (fun i => rd_sym T (rd_cut _ _ _ d (rd_rconj_proj T _ i))).

End Tuples.

(** * 3. The unit laws *)

Section Units.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {m k : nat} {p : rform Sg m}
    {q : rform Sg k} {γ : rform Sg (k + m)%nat}.

  (** [∃ȳ' (p(x̄) ∧ x̄ = ȳ' ∧ γ(ȳ', z̄)) ⊢ γ(x̄, z̄)], by replacement. *)
  Definition rd_rcomp_id_l : rderiv T (rcomp (rid_form p) γ) γ.
  Proof.
    refine (rd_exs_elim T m _ γ (transport (rderiv T _) (rwk_blk γ)^ _)).
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ _ (rd_and_snd T _ _)) (rd_replace T γ _ _)).
    refine (rd_reqs_app T (rd_reqs_refl T _) (rd_reqs_sym T _)).
    exact (transport (rderiv T _) lid_eqs (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_snd T _ _))).
  Defined. (* data: a derivation, which the category's laws use *)

  Definition rd_rcomp_id_r : rderiv T (rcomp γ (rid_form q)) γ.
  Proof.
    refine (rd_exs_elim T k _ γ (transport (rderiv T _) (rwk_blk γ)^ _)).
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ _ (rd_and_fst T _ _)) (rd_replace T γ _ _)).
    refine (rd_reqs_app T _ (rd_reqs_refl T _)).
    exact (transport (rderiv T _) rid_eqs (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_snd T _ _))).
  Defined. (* data: a derivation, which the category's laws use *)

  Context (fg : RFunctional T p q γ).

  (** The converses introduce the witness [x̄], resp. [z̄], and take
      [p(x̄)], resp. [q(z̄)], from [γ]'s domain condition. *)
  Definition rd_rcomp_id_l_inv : rderiv T γ (rcomp (rid_form p) γ).
  Proof.
    refine (rd_cut _ _ _ _ (rd_exs_intro T m _ (ovar k m))).
    refine (transport (rderiv T γ) (ap011 rand (ap011 rand (lid_p p) lid_eqs2) (lid_g γ))^ _).
    exact (rd_and_intro T _ _ _ (rd_and_intro T _ _ _
             (rd_cut _ _ _ (rf_dom T _ _ _ fg) (rd_and_fst T _ _)) (rd_reqs_refl T _)) (rd_refl _)).
  Defined. (* data: a derivation, which the category's laws use *)

  Definition rd_rcomp_id_r_inv : rderiv T γ (rcomp γ (rid_form q)).
  Proof.
    refine (rd_cut _ _ _ _ (rd_exs_intro T k _ (bvar k m))).
    refine (transport (rderiv T γ) (ap011 rand (rid_g γ) (ap011 rand (rid_q q) rid_eqs2))^ _).
    exact (rd_and_intro T _ _ _ (rd_refl _) (rd_and_intro T _ _ _
             (rd_cut _ _ _ (rf_dom T _ _ _ fg) (rd_and_snd T _ _)) (rd_reqs_refl T _))).
  Defined. (* data: a derivation, which the category's laws use *)

End Units.

(** * 4. Associativity *)

Section Assoc.

  Context {Sg : FolSig} `{Funext} {m k l n : nat}.

  (** Opening [(γ ; χ) ; ω] leaves the scope [k + (l + (n + m))] of
      [ȳ], [z̄], [w̄], [x̄]; opening [γ ; (χ ; ω)] leaves
      [l + (k + (n + m))] of [z̄], [ȳ], [w̄], [x̄]. *)
  Local Notation xs := (fun i => blk3 (Sg := Sg) k l (n + m) (fin_r n m i)).
  Local Notation ws := (fun j => blk3 (Sg := Sg) k l (n + m) (fin_l n m j)).
  Local Notation xs' := (fun i => blk3 (Sg := Sg) l k (n + m) (fin_r n m i)).
  Local Notation ws' := (fun j => blk3 (Sg := Sg) l k (n + m) (fin_l n m j)).
  Local Notation sigL := (fin_app l m (blk1 (Sg := Sg) l n m) (blk3 l n m)).
  Local Notation tauR := (fin_app n k (blk2 (Sg := Sg) k n m) (blk1 k n m)).
  Local Notation thL := (fin_app l (k + (n + m)) (blk2 (Sg := Sg) k l (n + m))
                           (fin_app k (n + m) (blk1 k l (n + m)) (blk3 k l (n + m)))).
  Local Notation thR := (fin_app k (l + (n + m)) (blk2 (Sg := Sg) l k (n + m))
                           (fin_app l (n + m) (blk1 l k (n + m)) (blk3 l k (n + m)))).

  (** The factors of [(γ ; χ) ; ω], opened, and of [γ ; (χ ; ω)] at the
      witnesses [z̄], [ȳ]. *)
  Lemma assoc_gl (γ : rform Sg (k + m)%nat)
    : rsubst (rsubst γ (fin_app k m (blk1 k l m) (blk3 k l m))) (lift_sub k sigL)
      = rsubst γ (fin_app k m (blk1 k l (n + m)) xs).
  Proof. apply rsubst_rsubst_pw. blk_pw. Qed.

  Lemma assoc_xl (χ : rform Sg (l + k)%nat)
    : rsubst (rsubst χ (fin_app l k (blk2 k l m) (blk1 k l m))) (lift_sub k sigL)
      = rsubst χ (fin_app l k (blk2 k l (n + m)) (blk1 k l (n + m))).
  Proof. apply rsubst_rsubst_pw. blk_pw. Qed.

  Lemma assoc_wl (ω : rform Sg (n + l)%nat)
    : rwk k (rsubst ω (fin_app n l (blk2 l n m) (blk1 l n m)))
      = rsubst ω (fin_app n l ws (blk2 k l (n + m))).
  Proof. apply rsubst_rsubst_pw. blk_pw. Qed.

  Lemma assoc_gr (γ : rform Sg (k + m)%nat)
    : rsubst (rwk l (rsubst γ (fin_app k m (blk1 k n m) (blk3 k n m)))) thL
      = rsubst γ (fin_app k m (blk1 k l (n + m)) xs).
  Proof. apply rsubst3_pw. blk_pw. Qed.

  Lemma assoc_xr (χ : rform Sg (l + k)%nat)
    : rsubst (rsubst (rsubst χ (fin_app l k (blk1 l n k) (blk3 l n k))) (lift_sub l tauR)) thL
      = rsubst χ (fin_app l k (blk2 k l (n + m)) (blk1 k l (n + m))).
  Proof. apply rsubst3_pw. blk_pw. Qed.

  Lemma assoc_wr (ω : rform Sg (n + l)%nat)
    : rsubst (rsubst (rsubst ω (fin_app n l (blk2 l n k) (blk1 l n k))) (lift_sub l tauR)) thL
      = rsubst ω (fin_app n l ws (blk2 k l (n + m))).
  Proof. apply rsubst3_pw. blk_pw. Qed.

  (** The same, the other way round. *)
  Lemma assoc_inv_gl (γ : rform Sg (k + m)%nat)
    : rsubst (rsubst (rsubst γ (fin_app k m (blk1 k l m) (blk3 k l m))) (lift_sub k sigL)) thR
      = rsubst γ (fin_app k m (blk2 l k (n + m)) xs').
  Proof. apply rsubst3_pw. blk_pw. Qed.

  Lemma assoc_inv_xl (χ : rform Sg (l + k)%nat)
    : rsubst (rsubst (rsubst χ (fin_app l k (blk2 k l m) (blk1 k l m))) (lift_sub k sigL)) thR
      = rsubst χ (fin_app l k (blk1 l k (n + m)) (blk2 l k (n + m))).
  Proof. apply rsubst3_pw. blk_pw. Qed.

  Lemma assoc_inv_wl (ω : rform Sg (n + l)%nat)
    : rsubst (rwk k (rsubst ω (fin_app n l (blk2 l n m) (blk1 l n m)))) thR
      = rsubst ω (fin_app n l ws' (blk1 l k (n + m))).
  Proof. apply rsubst3_pw. blk_pw. Qed.

  Lemma assoc_inv_gr (γ : rform Sg (k + m)%nat)
    : rwk l (rsubst γ (fin_app k m (blk1 k n m) (blk3 k n m)))
      = rsubst γ (fin_app k m (blk2 l k (n + m)) xs').
  Proof. apply rsubst_rsubst_pw. blk_pw. Qed.

  Lemma assoc_inv_xr (χ : rform Sg (l + k)%nat)
    : rsubst (rsubst χ (fin_app l k (blk1 l n k) (blk3 l n k))) (lift_sub l tauR)
      = rsubst χ (fin_app l k (blk1 l k (n + m)) (blk2 l k (n + m))).
  Proof. apply rsubst_rsubst_pw. blk_pw. Qed.

  Lemma assoc_inv_wr (ω : rform Sg (n + l)%nat)
    : rsubst (rsubst ω (fin_app n l (blk2 l n k) (blk1 l n k))) (lift_sub l tauR)
      = rsubst ω (fin_app n l ws' (blk1 l k (n + m))).
  Proof. apply rsubst_rsubst_pw. blk_pw. Qed.

  Context (T : RegTheory Sg).

  (** Introduction under a substitution, at one block and at two. *)
  Definition rd_exs_intro_at (a : nat) {N M : nat} (ψ : rform Sg (a + N)%nat)
    (ts : Fin a -> term Sg M) (ρ : Fin N -> term Sg M)
    : rderiv T (rsubst ψ (fin_app a N ts ρ)) (rsubst (rexs a ψ) ρ)
    := transport (rderiv T _) (rwk_join a (rexs a ψ) ts ρ) (rd_subst _ _ _ (rd_exs_unit T a ψ)).

  Definition rd_exs_intro2_at (a b : nat) {N M : nat} (Ψ : rform Sg (b + (a + N))%nat)
    (zs : Fin b -> term Sg M) (ys : Fin a -> term Sg M) (ρ : Fin N -> term Sg M)
    : rderiv T (rsubst Ψ (fin_app b (a + N) zs (fin_app a N ys ρ))) (rsubst (rexs a (rexs b Ψ)) ρ)
    := rd_cut _ _ _ (rd_exs_intro_at b Ψ zs (fin_app a N ys ρ)) (rd_exs_intro_at a (rexs b Ψ) ys ρ).

  Context (γ : rform Sg (k + m)%nat) (χ : rform Sg (l + k)%nat) (ω : rform Sg (n + l)%nat).

  (** Eliminate [z̄] and, after Frobenius, [ȳ]; then introduce them in
      the other order. *)
  Definition rd_rcomp_assoc : rderiv T (rcomp (rcomp γ χ) ω) (rcomp γ (rcomp χ ω)).
  Proof.
    refine (rd_exs_elim T l _ _ _).
    refine (transport (fun φ => rderiv T (rand φ _) _) (rsubst_rexs k _ _)^ _).
    refine (rd_cut _ _ _ (rd_exs_frob T k _ _) (rd_exs_elim T k _ _ _)).
    refine (transport (rderiv T _) (rsubst_rsubst_pw _ (ovar l (n + m)) (ovar k (l + (n + m)))
                                      (blk3 k l (n + m)) (fun _ => idpath))^ _).
    refine (rd_cut _ _ _ _ (rd_subst _ _ (blk3 k l (n + m))
              (transport (fun φ => rderiv T _ (rexs k (rand _ φ))) (rsubst_rexs l _ _)^
                 (rd_exs_mono T k (rd_cut _ _ _ (rd_exs_frob_inv T l _ _) (rd_and_comm T _ _)))))).
    refine (rd_cut _ _ _ _
              (rd_exs_intro2_at k l _ (blk2 k l (n + m)) (blk1 k l (n + m)) (blk3 k l (n + m)))).
    refine (transport (rderiv T _) (ap011 rand (ap011 rand (assoc_xr χ) (assoc_wr ω)) (assoc_gr γ))^ _).
    refine (transport (fun φ => rderiv T φ _)
              (ap011 rand (ap011 rand (assoc_gl γ) (assoc_xl χ)) (assoc_wl ω))^ _).
    exact (rd_and_intro T _ _ _
             (rd_and_intro T _ _ _ (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_snd T _ _))
                (rd_and_snd T _ _))
             (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_fst T _ _))).
  Defined. (* data: a derivation, which the category's laws use *)

  Definition rd_rcomp_assoc_inv : rderiv T (rcomp γ (rcomp χ ω)) (rcomp (rcomp γ χ) ω).
  Proof.
    refine (rd_exs_elim T k _ _ _).
    refine (transport (fun φ => rderiv T (rand _ φ) _) (rsubst_rexs l _ _)^ _).
    refine (rd_cut _ _ _ (rd_and_comm T _ _)
              (rd_cut _ _ _ (rd_exs_frob T l _ _) (rd_exs_elim T l _ _ _))).
    refine (transport (rderiv T _) (rsubst_rsubst_pw _ (ovar k (n + m)) (ovar l (k + (n + m)))
                                      (blk3 l k (n + m)) (fun _ => idpath))^ _).
    refine (rd_cut _ _ _ _ (rd_subst _ _ (blk3 l k (n + m))
              (transport (fun φ => rderiv T _ (rexs l (rand φ _))) (rsubst_rexs k _ _)^
                 (rd_exs_mono T l (rd_exs_frob_inv T k _ _))))).
    refine (rd_cut _ _ _ _
              (rd_exs_intro2_at l k _ (blk2 l k (n + m)) (blk1 l k (n + m)) (blk3 l k (n + m)))).
    refine (transport (rderiv T _)
              (ap011 rand (ap011 rand (assoc_inv_gl γ) (assoc_inv_xl χ)) (assoc_inv_wl ω))^ _).
    refine (transport (fun φ => rderiv T φ _)
              (ap011 rand (ap011 rand (assoc_inv_xr χ) (assoc_inv_wr ω)) (assoc_inv_gr γ))^ _).
    exact (rd_and_intro T _ _ _
             (rd_and_intro T _ _ _ (rd_and_snd T _ _)
                (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_fst T _ _)))
             (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_snd T _ _))).
  Defined. (* data: a derivation, which the category's laws use *)

End Assoc.

(** * 5. Examples *)

Example rd_reqs_sym_zero {Sg : FolSig} (T : RegTheory Sg) {n : nat} (χ0 : rform Sg n)
  (s t : Fin 0 -> term Sg n) (d : rderiv T χ0 (reqs s t))
  : rd_reqs_sym T d = rd_top χ0 := idpath.

Example rd_exs_intro_at_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) (a : nat) {N M : nat}
  (ψ : rform Sg (a + N)%nat) (ts : Fin a -> term Sg M) (ρ : Fin N -> term Sg M)
  : rd_exs_intro_at T a ψ ts ρ
    = transport (rderiv T _) (rwk_join a (rexs a ψ) ts ρ) (rd_subst _ _ _ (rd_exs_unit T a ψ))
  := idpath.

Example rd_exs_intro2_at_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) (a b : nat) {N M : nat}
  (Ψ : rform Sg (b + (a + N))%nat) (zs : Fin b -> term Sg M) (ys : Fin a -> term Sg M)
  (ρ : Fin N -> term Sg M)
  : rd_exs_intro2_at T a b Ψ zs ys ρ
    = rd_cut _ _ _ (rd_exs_intro_at T b Ψ zs (fin_app a N ys ρ))
        (rd_exs_intro_at T a (rexs b Ψ) ys ρ)
  := idpath.

(** The identity is a unit for itself, both ways, and composing it
    three times is associative. *)
Example rid_rcomp_id_l `{Funext} {Sg : FolSig} (T : RegTheory Sg) {m : nat} (p : rform Sg m)
  : rderiv T (rcomp (rid_form p) (rid_form p)) (rid_form p)
    * rderiv T (rid_form p) (rcomp (rid_form p) (rid_form p))
  := (rd_rcomp_id_l T, rd_rcomp_id_l_inv T (rid_functional T p)).

Example rid_rcomp_id_r `{Funext} {Sg : FolSig} (T : RegTheory Sg) {m : nat} (p : rform Sg m)
  : rderiv T (rcomp (rid_form p) (rid_form p)) (rid_form p)
    * rderiv T (rid_form p) (rcomp (rid_form p) (rid_form p))
  := (rd_rcomp_id_r T, rd_rcomp_id_r_inv T (rid_functional T p)).

Example rid_rcomp_assoc `{Funext} {Sg : FolSig} (T : RegTheory Sg) {m : nat} (p : rform Sg m)
  : rderiv T (rcomp (rcomp (rid_form p) (rid_form p)) (rid_form p))
      (rcomp (rid_form p) (rcomp (rid_form p) (rid_form p)))
    * rderiv T (rcomp (rid_form p) (rcomp (rid_form p) (rid_form p)))
        (rcomp (rcomp (rid_form p) (rid_form p)) (rid_form p))
  := (rd_rcomp_assoc T _ _ _, rd_rcomp_assoc_inv T _ _ _).
