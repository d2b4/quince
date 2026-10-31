(** Natural-deduction derivations are enumerable. The checker [chk]
    of [NdCheck] accepts every derivable sequent with some code from
    some fuel on ([chk_complete]), so a sequent is derivable exactly
    when some code checks with some fuel. Consequently derivability
    from an enumerable theory is semi-decidable
    ([semi_decider_ndctheory]): a step names how many of the theory's
    enumerated axioms to take as hypotheses, a fuel and a code.

    Original, following Forster, Kirst and Wehr, "Completeness
    theorems for first-order logic analysed in constructive type
    theory (extended version)", arXiv 2006.04399v2, Fact 6, p. 6
    (derivability is enumerable), and Kirst and Peters, "Gödel's
    theorem without tears: essential incompleteness in synthetic
    computability", CSL 2023, LIPIcs 252, p. 30:5 (the deductive
    closure of an enumerable axiomatisation is enumerable).

    Contents:
    1. Completeness
    2. Derivability from an enumerable theory

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, ContextIncl,
    TarskiSound, SyntheticComputability, FormEnum, FormDec, NdCheck;
    Combinatorics Maybe; Hierarchy FinSets, List, DiagonalSum; HoTT
    Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List DiagonalSum.
From Quince.Combinatorics Require Import Maybe.
From Quince.Logic Require Import Syntax NaturalDeduction ContextIncl TarskiSound.
From Quince.Logic Require Import SyntheticComputability FormEnum FormDec NdCheck.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Completeness *)

Section Complete.

  Context `{Funext} {Sg : FolSig} `{DecidablePaths (fol_func Sg)}
    `{DecidablePaths (fol_pred Sg)}
    (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg))
    (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P) (m : ndmode).

  (** Some code checks [Γ ⊢ φ] at every fuel from some bound on. *)
  Definition Checks {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : Type
    := {h : nat & {c : nat & forall d, h <= d -> chk fe pe m d n c Γ φ = true}}.

  Lemma checks_rule {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (h t x y z u v : nat)
    (K : forall d, h <= d -> rule fe pe m (chk fe pe m d) t x y z u v Γ φ = true)
    : Checks Γ φ.
  Proof.
    refine (S h; (code6 t x y z u v; _)). intros [|d] hd.
    - exact (Empty_rec (not_lt_zero_r _ hd)).
    - rewrite chk_code. exact (K d (leq_pred' hd)).
  Qed.

  Lemma with_form_hit {k : nat} (c : nat) (a : form Sg k) (h : fenum fe pe c = just a)
    (K : form Sg k -> Bool) : with_form fe pe c K = K a.
  Proof.
    unfold with_form. rewrite h. reflexivity.
  Qed.

  Lemma with_term_hit {k : nat} (c : nat) (s : term Sg k) (h : tenum fe c = just s)
    (K : term Sg k -> Bool) : with_term fe c K = K s.
  Proof.
    unfold with_term. rewrite h. reflexivity.
  Qed.

  Local Ltac fuel_l := exact (leq_trans (leq_nat_max_l _ _) ltac:(eassumption)).
  Local Ltac fuel_r := exact (leq_trans (leq_nat_max_r _ _) ltac:(eassumption)).

  Theorem chk_complete {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (D : nd m Γ φ)
    : merely (Checks Γ φ).
  Proof.
    induction D as [n Γ φ i | n Γ φ ψ D IH | n Γ φ ψ D1 IH1 D2 IH2 | n Γ φ D IH
                   | n Γ φ ψ D1 IH1 D2 IH2 | n Γ φ ψ D IH | n Γ φ ψ D IH
                   | n Γ φ ψ D IH | n Γ φ ψ D IH | n Γ φ ψ χ D1 IH1 D2 IH2 D3 IH3
                   | n Γ φ D IH | n Γ φ s D IH | n Γ φ s D IH | n Γ φ ψ D1 IH1 D2 IH2
                   | n Γ φ ψ p].
    - apply tr. apply (checks_rule 0 0 0 0 0 0 0). intros d _.
      exact (bool_of_dec_of _ i).
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      pose proof (fenum_hits fe pe hfe hpe ψ) as hψ.
      strip_truncations. destruct IH as [h [c K]], hφ as [cφ eφ], hψ as [cψ eψ].
      apply tr. apply (checks_rule h 1 c 0 0 cφ cψ). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ), (with_form_hit _ _ eψ).
      rewrite (bool_of_dec_of _ idpath), (K d hd). reflexivity.
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      strip_truncations. destruct IH1 as [h1 [c1 K1]], IH2 as [h2 [c2 K2]], hφ as [cφ eφ].
      apply tr. apply (checks_rule (nat_max h1 h2) 2 c1 c2 0 cφ 0). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ).
      rewrite (K1 d ltac:(fuel_l)), (K2 d ltac:(fuel_r)). reflexivity.
    - strip_truncations. destruct IH as [h [c K]].
      apply tr. apply (checks_rule h 3 c 0 0 0 0). intros d hd.
      exact (K d hd).
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      pose proof (fenum_hits fe pe hfe hpe ψ) as hψ.
      strip_truncations. destruct IH1 as [h1 [c1 K1]], IH2 as [h2 [c2 K2]],
        hφ as [cφ eφ], hψ as [cψ eψ].
      apply tr. apply (checks_rule (nat_max h1 h2) 4 c1 c2 0 cφ cψ). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ), (with_form_hit _ _ eψ).
      rewrite (bool_of_dec_of _ idpath), (K1 d ltac:(fuel_l)), (K2 d ltac:(fuel_r)). reflexivity.
    - pose proof (fenum_hits fe pe hfe hpe ψ) as hψ.
      strip_truncations. destruct IH as [h [c K]], hψ as [cψ eψ].
      apply tr. apply (checks_rule h 5 c 0 0 0 cψ). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eψ). exact (K d hd).
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      strip_truncations. destruct IH as [h [c K]], hφ as [cφ eφ].
      apply tr. apply (checks_rule h 6 c 0 0 cφ 0). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ). exact (K d hd).
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      pose proof (fenum_hits fe pe hfe hpe ψ) as hψ.
      strip_truncations. destruct IH as [h [c K]], hφ as [cφ eφ], hψ as [cψ eψ].
      apply tr. apply (checks_rule h 7 c 0 0 cφ cψ). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ), (with_form_hit _ _ eψ).
      rewrite (bool_of_dec_of _ idpath), (K d hd). reflexivity.
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      pose proof (fenum_hits fe pe hfe hpe ψ) as hψ.
      strip_truncations. destruct IH as [h [c K]], hφ as [cφ eφ], hψ as [cψ eψ].
      apply tr. apply (checks_rule h 8 c 0 0 cφ cψ). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ), (with_form_hit _ _ eψ).
      rewrite (bool_of_dec_of _ idpath), (K d hd). reflexivity.
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      pose proof (fenum_hits fe pe hfe hpe ψ) as hψ.
      strip_truncations. destruct IH1 as [h1 [c1 K1]], IH2 as [h2 [c2 K2]],
        IH3 as [h3 [c3 K3]], hφ as [cφ eφ], hψ as [cψ eψ].
      apply tr. apply (checks_rule (nat_max h1 (nat_max h2 h3)) 9 c1 c2 c3 cφ cψ).
      intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ), (with_form_hit _ _ eψ).
      rewrite (K1 d ltac:(fuel_l)).
      rewrite (K2 d (leq_trans (leq_nat_max_l _ _) (leq_trans (leq_nat_max_r _ _) hd))).
      rewrite (K3 d (leq_trans (leq_nat_max_r _ _) (leq_trans (leq_nat_max_r _ _) hd))).
      reflexivity.
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      strip_truncations. destruct IH as [h [c K]], hφ as [cφ eφ].
      apply tr. apply (checks_rule h 10 c 0 0 cφ 0). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ).
      rewrite (bool_of_dec_of _ idpath), (K d hd). reflexivity.
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      pose proof (tenum_hits fe hfe s) as hs.
      strip_truncations. destruct IH as [h [c K]], hφ as [cφ eφ], hs as [cs es].
      apply tr. apply (checks_rule h 11 c 0 0 cφ cs). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ), (with_term_hit _ _ es).
      rewrite (bool_of_dec_of _ idpath), (K d hd). reflexivity.
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      pose proof (tenum_hits fe hfe s) as hs.
      strip_truncations. destruct IH as [h [c K]], hφ as [cφ eφ], hs as [cs es].
      apply tr. apply (checks_rule h 12 c 0 0 cφ cs). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ), (with_term_hit _ _ es).
      rewrite (bool_of_dec_of _ idpath), (K d hd). reflexivity.
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      strip_truncations. destruct IH1 as [h1 [c1 K1]], IH2 as [h2 [c2 K2]], hφ as [cφ eφ].
      apply tr. apply (checks_rule (nat_max h1 h2) 13 c1 c2 0 cφ 0). intros d hd.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ).
      rewrite (K1 d ltac:(fuel_l)), (K2 d ltac:(fuel_r)). reflexivity.
    - pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
      pose proof (fenum_hits fe pe hfe hpe ψ) as hψ.
      strip_truncations. destruct hφ as [cφ eφ], hψ as [cψ eψ].
      apply tr. apply (checks_rule 0 14 0 0 0 cφ cψ). intros d _.
      cbv beta iota delta [rule]. rewrite (with_form_hit _ _ eφ), (with_form_hit _ _ eψ).
      rewrite (bool_of_dec_of _ idpath), p. reflexivity.
  Qed.

End Complete.

(** * 2. Derivability from an enumerable theory *)

Definition option_cases {A : Type} (w : option A) : {a : A & w = Some a} + (w = None)
  := match w with Some a => inl (a; idpath) | None => inr idpath end.

Section Theory.

  Context `{Funext} {Sg : FolSig} `{DecidablePaths (fol_func Sg)}
    `{DecidablePaths (fol_pred Sg)}
    (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg))
    (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P)
    {n : nat} (T : form Sg n -> Type) (e : nat -> option (form Sg n)).

  (** The axioms among the first [N] outputs of [e]. *)
  Fixpoint ax_list (N : nat) : list (form Sg n)
    := match N with
       | 0 => nil
       | S N => match e N with Some ψ => ψ :: ax_list N | None => ax_list N end
       end.

  Lemma ax_list_succ (N : nat) : ctx_incl (ax_list N) (ax_list (S N)).
  Proof.
    intros ψ i. cbn. destruct (e N); [exact (inr i) | exact i].
  Qed.

  Lemma ax_list_mono {N N' : nat} (h : N <= N') : ctx_incl (ax_list N) (ax_list N').
  Proof.
    induction h as [|N' h IH].
    - exact (fun ψ i => i).
    - exact (fun ψ i => ax_list_succ N' ψ (IH ψ i)).
  Qed.

  Lemma ax_list_hit (k : nat) (ψ : form Sg n) (hk : e k = Some ψ) : InList ψ (ax_list (S k)).
  Proof.
    cbn. rewrite hk. exact (inl idpath).
  Qed.

  Context (he : enumerator T e).

  Lemma ax_list_sound (N : nat) (ψ : form Sg n) (i : InList ψ (ax_list N)) : T ψ.
  Proof.
    induction N as [|N IH].
    - destruct i.
    - cbn in i. destruct (option_cases (e N)) as [[χ hN]|hN]; rewrite hN in i.
      + destruct i as [p|i].
        * destruct p. exact (snd (he χ) (tr (N; hN))).
        * exact (IH i).
      + exact (IH i).
  Qed.

  Lemma ax_list_cover (Γ : list (form Sg n)) (hΓ : forall ψ, InList ψ Γ -> T ψ)
    : merely {N : nat & ctx_incl Γ (ax_list N)}.
  Proof.
    induction Γ as [|ψ Γ IH].
    - exact (tr (0; fun χ (i : Empty) => Empty_rec i)).
    - pose proof (fst (he ψ) (hΓ ψ (inl idpath))) as hk.
      pose proof (IH (fun χ i => hΓ χ (inr i))) as hN.
      strip_truncations. destruct hk as [k hk], hN as [N hN].
      refine (tr (nat_max N (S k); _)). intros χ [p|i].
      + destruct p. exact (ax_list_mono (leq_nat_max_r _ _) _ (ax_list_hit k ψ hk)).
      + exact (ax_list_mono (leq_nat_max_l _ _) _ (hN χ i)).
  Qed.

  (** A step names how many outputs of [e] to take as hypotheses, a
      fuel and a code. *)
  Definition ndc_semi (φ : form Sg n) (k : nat) : Bool
    := let '(N, c) := diag_pair k in
       let '(d, c') := diag_pair c in
       chk fe pe clas d n c' (ax_list N) φ.

  Theorem semi_decider_ndctheory : semi_decider (fun φ => merely (NdcTheory T φ)) ndc_semi.
  Proof.
    intro φ. split.
    - intro h. strip_truncations. destruct h as [Γ [hΓ D]].
      pose proof (ax_list_cover Γ hΓ) as hN. strip_truncations. destruct hN as [N hN].
      pose proof (chk_complete fe pe hfe hpe clas (nd_weaken clas D _ hN)) as hc.
      strip_truncations. destruct hc as [h [c K]].
      refine (tr (pair_code N (pair_code h c); _)).
      unfold ndc_semi. rewrite !diag_pair_code. exact (K h (leq_refl h)).
    - intro h. strip_truncations. destruct h as [k hk].
      unfold ndc_semi in hk.
      destruct (diag_pair k) as [N c]. destruct (diag_pair c) as [d c'].
      exact (tr (ax_list N; (ax_list_sound N, chk_sound fe pe clas d c' _ φ hk))).
  Qed.

End Theory.
