(** Undecidability by diagonalisation, and the abstract Gödel–Rosser
    theorem. For an enumeration [theta] of partial functions on [nat],
    the self-halting problem [self_halt] and its halves
    [self_halt_val 1] and [self_halt_val 0] are semi-decidable. A
    candidate decider [d] of [self_halt] diverges at a code of its
    diagonal [diag_halt d], where the self-halting problem fails
    ([self_halt_diverges_at]); a candidate separator [s] of the two
    halves diverges at a code of [diag_sep s], where both fail
    ([self_halt_inseparable_at]). Under the hypothesis [EPF], that
    every deterministic partial function has a code, such a point
    merely exists (Facts 15 and 19: [self_halt_undecidable],
    [self_halt_inseparable]); so a formal system that weakly represents
    [self_halt] soundly, or strongly separates its two halves, has an
    independent sentence in every consistent extension
    ([goedel_incompleteness], [goedel_rosser]), and no extension is
    decidable ([essential_undecidability]).

    [EPF] is a class taken as a section hypothesis, never an axiom; it
    contradicts excluded middle, and nothing here assumes it.

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, 30:1-30:18: Axiom 13, Definitions 14, 17 and 18,
    Facts 15 and 19, Theorems 16, 20 and 21, pp. 30:7-30:9.

    Contents:
    1. Self-halting problems
    2. Diagonalisation at a code
    3. Under the hypothesis EPF

    Layer: Logic.
    Dependencies: SyntheticComputability, FormalSystem; HoTT Basics,
    Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Logic Require Import SyntheticComputability FormalSystem.

Local Open Scope nat_scope.

(** * 1. Self-halting problems *)

Section SelfHalt.

  Context (theta : nat -> pfun nat nat).

  (** [c] is a code of [f] when [theta c] returns what [f] returns. *)
  Definition is_code (c : nat) (f : pfun nat nat) : Type
    := forall x y, pf_returns (theta c) x y <-> pf_returns f x y.

  (** Definition 14. *)
  Definition self_halt (x : nat) : HProp := hexists (fun y => pf_returns (theta x) x y).

  (** Definition 18: [self_halt_val 1] and [self_halt_val 0]. *)
  Definition self_halt_val (b x : nat) : HProp := pf_returns (theta x) x b.

  Definition self_halt_semi : nat -> nat -> Bool := fun x k => is_some (theta x x k).

  Definition self_halt_val_semi (b : nat) : nat -> nat -> Bool
    := fun x k => match theta x x k with
                  | Some y => if dec_paths y b then true else false
                  | None => false
                  end.

  Lemma semi_decider_self_halt : semi_decider (fun x => self_halt x) self_halt_semi.
  Proof.
    intro x. split.
    - apply Trunc_rec. intros [y hy]. revert hy. refine (Trunc_functor (-1) _).
      intros [k hk]. exists k. unfold self_halt_semi. rewrite hk. reflexivity.
    - refine (Trunc_functor (-1) _). intros [k hk]. unfold self_halt_semi in hk.
      exists (get_some _ hk). exact (tr (k; get_some_spec _ hk)).
  Qed.

  Lemma semi_decider_self_halt_val (b : nat)
    : semi_decider (fun x => self_halt_val b x) (self_halt_val_semi b).
  Proof.
    intro x. split.
    - refine (Trunc_functor (-1) _). intros [k hk]. exists k.
      unfold self_halt_val_semi. rewrite hk. destruct (dec_paths b b) as [_ | n].
      + reflexivity.
      + destruct (n idpath).
    - refine (Trunc_functor (-1) _). intros [k hk]. exists k. revert hk.
      unfold self_halt_val_semi. destruct (theta x x k) as [y |].
      + destruct (dec_paths y b) as [p | _].
        * intros _. exact (ap Some p).
        * intro h. destruct (false_ne_true h).
      + intro h. destruct (false_ne_true h).
  Qed.

  (** Facts 15 and 19, first halves: the problems are enumerable. *)
  Corollary enumerator_self_halt : enumerator (fun x => self_halt x) (enum_of_semi self_halt_semi).
  Proof.
    exact (enumerator_of_semi_decider _ _ semi_decider_self_halt).
  Qed.

  Corollary enumerator_self_halt_val (b : nat)
    : enumerator (fun x => self_halt_val b x) (enum_of_semi (self_halt_val_semi b)).
  Proof.
    exact (enumerator_of_semi_decider _ _ (semi_decider_self_halt_val b)).
  Qed.

End SelfHalt.

(** The code [c] returns [c] at once: [self_halt] holds everywhere,
    [self_halt_val 1] only at [1]. *)
Definition theta_const : nat -> pfun nat nat := fun c _ _ => Some c.

Example self_halt_const (x : nat) : self_halt theta_const x := tr (x; tr (0; idpath)).

Example self_halt_val_semi_const
  : (self_halt_val_semi theta_const 1 1 0, self_halt_val_semi theta_const 1 2 0)
    = (true, false) := idpath.

Example self_halt_semi_const : self_halt_semi theta_const 5 0 = true := idpath.

(** * 2. Diagonalisation at a code *)

(** The proof of Fact 15: [diag_halt d] returns [0] where [d] returns
    [false], and diverges elsewhere. *)
Definition diag_halt (d : pfun nat Bool) : pfun nat nat
  := fun x k => match d x k with Some false => Some 0 | _ => None end.

(** The proof of Fact 19: [diag_sep s] returns [0] where [s] returns
    [true], and [1] where it returns [false]. *)
Definition diag_sep (s : pfun nat Bool) : pfun nat nat
  := fun x k => match s x k with
                | Some true => Some 0
                | Some false => Some 1
                | None => None
                end.

(** A partial function returning [true] at [2], [false] at [3], and
    diverging elsewhere. *)
Definition pf_two_three : pfun nat Bool
  := fun x _ => match x with 2 => Some true | 3 => Some false | _ => None end.

Example diag_halt_two_three
  : (diag_halt pf_two_three 2 0, diag_halt pf_two_three 3 0) = (None, Some 0) := idpath.

Example diag_sep_two_three
  : (diag_sep pf_two_three 2 0, diag_sep pf_two_three 3 0, diag_sep pf_two_three 4 0)
    = (Some 0, Some 1, None) := idpath.

Lemma pf_returns_bool_clash {X : Type} (s : pfun X Bool) (hs : pf_deterministic s) (x : X)
  (ht : pf_returns s x true) (hf : pf_returns s x false) : Empty.
Proof.
  exact (false_ne_true (pf_returns_unique s hs x _ _ ht hf)^).
Qed.

Lemma diag_halt_returns (d : pfun nat Bool) (x y : nat)
  : pf_returns (diag_halt d) x y -> pf_returns d x false.
Proof.
  refine (Trunc_functor (-1) _). intros [k hk]. exists k. revert hk. unfold diag_halt.
  destruct (d x k) as [[|] |]; intro h.
  - destruct (none_ne_some h).
  - reflexivity.
  - destruct (none_ne_some h).
Qed.

Lemma diag_halt_of_false (d : pfun nat Bool) (x : nat)
  : pf_returns d x false -> pf_returns (diag_halt d) x 0.
Proof.
  refine (Trunc_functor (-1) _). intros [k hk]. exists k. unfold diag_halt. rewrite hk.
  reflexivity.
Qed.

Lemma diag_sep_returns_zero (s : pfun nat Bool) (x : nat)
  : pf_returns (diag_sep s) x 0 <-> pf_returns s x true.
Proof.
  split; refine (Trunc_functor (-1) _); intros [k hk]; exists k; revert hk; unfold diag_sep.
  - destruct (s x k) as [[|] |]; intro h.
    + reflexivity.
    + destruct (neq_nat_zero_succ _ (some_inj h)^).
    + destruct (none_ne_some h).
  - intro h. rewrite h. reflexivity.
Qed.

Lemma diag_sep_returns_one (s : pfun nat Bool) (x : nat)
  : pf_returns (diag_sep s) x 1 <-> pf_returns s x false.
Proof.
  split; refine (Trunc_functor (-1) _); intros [k hk]; exists k; revert hk; unfold diag_sep.
  - destruct (s x k) as [[|] |]; intro h.
    + destruct (neq_nat_zero_succ _ (some_inj h)).
    + reflexivity.
    + destruct (none_ne_some h).
  - intro h. rewrite h. reflexivity.
Qed.

Lemma diag_halt_deterministic (d : pfun nat Bool) : pf_deterministic (diag_halt d).
Proof.
  intros x k k' y y'. unfold diag_halt.
  destruct (d x k) as [[|] |]; intro h; try destruct (none_ne_some h).
  destruct (d x k') as [[|] |]; intro h'; try destruct (none_ne_some h').
  exact ((some_inj h)^ @ some_inj h').
Qed.

Lemma diag_sep_deterministic (s : pfun nat Bool) (hs : pf_deterministic s)
  : pf_deterministic (diag_sep s).
Proof.
  intros x k k' y y'. unfold diag_sep.
  recall (s x k) as u eqn:E. rewrite E.
  recall (s x k') as u' eqn:E'. rewrite E'.
  destruct u as [b |]; intro h; [| destruct (none_ne_some h)].
  destruct u' as [b' |]; intro h'; [| destruct (none_ne_some h')].
  destruct (hs x k k' b b' E E').
  destruct b; exact ((some_inj h)^ @ some_inj h').
Qed.

Section AtCode.

  Context (theta : nat -> pfun nat nat).

  (** Fact 15 at a code [c] of [diag_halt d]: [self_halt c] fails and
      [d] diverges at [c]. *)
  Lemma self_halt_diverges_at (d : pfun nat Bool) (hd : pf_deterministic d)
    (h : forall x, self_halt theta x <-> pf_returns d x true)
    (c : nat) (hc : is_code theta c (diag_halt d))
    : (self_halt theta c -> Empty) * (forall b, pf_returns d c b -> Empty).
  Proof.
    assert (nk : self_halt theta c -> Empty).
    { intro kc. apply (pf_returns_bool_clash d hd c (fst (h c) kc)). revert kc.
      apply Trunc_rec. intros [y hy]. exact (diag_halt_returns d c y (fst (hc c y) hy)). }
    refine (nk, _). intros [|] hb.
    - exact (nk (snd (h c) hb)).
    - exact (nk (tr (0; snd (hc c 0) (diag_halt_of_false d c hb)))).
  Qed.

  (** Fact 19 at a code [c] of [diag_sep s]: both halves fail at [c],
      and [s] diverges there. *)
  Lemma self_halt_inseparable_at (s : pfun nat Bool) (hs : pf_deterministic s)
    (h : forall x, (self_halt_val theta 1 x -> pf_returns s x true)
                   * (self_halt_val theta 0 x -> pf_returns s x false))
    (c : nat) (hc : is_code theta c (diag_sep s))
    : (self_halt_val theta 1 c -> Empty) * (self_halt_val theta 0 c -> Empty)
      * (forall b, pf_returns s c b -> Empty).
  Proof.
    assert (n1 : self_halt_val theta 1 c -> Empty).
    { intro k1. exact (pf_returns_bool_clash s hs c (fst (h c) k1)
                         (fst (diag_sep_returns_one s c) (fst (hc c 1) k1))). }
    assert (n0 : self_halt_val theta 0 c -> Empty).
    { intro k0. exact (pf_returns_bool_clash s hs c
                         (fst (diag_sep_returns_zero s c) (fst (hc c 0) k0)) (snd (h c) k0)). }
    refine (n1, n0, _). intros [|] hb.
    - exact (n0 (snd (hc c 0) (snd (diag_sep_returns_zero s c) hb))).
    - exact (n1 (snd (hc c 1) (snd (diag_sep_returns_one s c) hb))).
  Qed.

End AtCode.

(** Definition 17: [r] strongly separates [P] and [Q] in [prv]. *)
Definition strongly_separates {S X : Type} (neg : S -> S) (prv : S -> HProp)
  (P Q : X -> Type) (r : X -> S) : Type
  := forall x, (P x -> prv (r x)) * (Q x -> prv (neg (r x))).

Example strongly_separates_bool
  : strongly_separates negb bool_prv (fun b => b = true) (fun b => b = false) idmap.
Proof.
  intro b. split; intro p; [exact p | exact (ap negb p)].
Qed.

(** The candidate decider and separator a formal system gives through
    [r]. *)
Definition fs_pdec_along {S : Type} (neg : S -> S) (prv : S -> HProp)
  `{!IsFormalSystem S neg prv} (r : nat -> S) : pfun nat Bool
  := fun x => fs_pdec neg prv (r x).

Lemma fs_pdec_along_deterministic {S : Type} (neg : S -> S) (prv : S -> HProp)
  `{!IsFormalSystem S neg prv} (r : nat -> S) : pf_deterministic (fs_pdec_along neg prv r).
Proof.
  intro x. exact (fs_pdec_deterministic neg prv (r x)).
Qed.

Lemma fs_independent_of_diverges {S : Type} (neg : S -> S) (prv : S -> HProp)
  `{!IsFormalSystem S neg prv} (r : nat -> S) (x : nat)
  (hx : forall b, pf_returns (fs_pdec_along neg prv r) x b -> Empty)
  : fs_independent neg prv (r x).
Proof.
  split; intro p.
  - exact (hx true (fst (fs_pdec_returns_true neg prv (r x)) p)).
  - exact (hx false (fst (fs_pdec_returns_false neg prv (r x)) p)).
Qed.

(** * 3. Under the hypothesis EPF *)

(** Axiom 13, as a class: an enumeration of the deterministic partial
    functions on [nat]. *)
Class EPF := {
  epf_theta : nat -> pfun nat nat ;
  epf_theta_det : forall c, pf_deterministic (epf_theta c) ;
  epf_universal : forall f : pfun nat nat, pf_deterministic f ->
    hexists (fun c => is_code epf_theta c f) }.

Section UnderEPF.

  Context `{EPF}.

  (** Fact 15. *)
  Theorem self_halt_undecidable (d : pfun nat Bool) (hd : pf_deterministic d)
    (h : forall x, self_halt epf_theta x <-> pf_returns d x true)
    : hexists (fun x => ((self_halt epf_theta x -> Empty)
                         * (forall b, pf_returns d x b -> Empty))%type).
  Proof.
    refine (Trunc_functor (-1) _ (epf_universal _ (diag_halt_deterministic d))).
    intros [c hc]. exact (c; self_halt_diverges_at epf_theta d hd h c hc).
  Qed.

  Corollary self_halt_not_decidable (d : nat -> Bool)
    (hd : decider (fun x => self_halt epf_theta x) d) : Empty.
  Proof.
    pose (d' := fun x (_ : nat) => Some (d x)).
    assert (hd' : pf_deterministic d').
    { intros x k k' y y' p p'. exact ((some_inj p)^ @ some_inj p'). }
    refine (Trunc_rec _ (self_halt_undecidable d' hd' _)).
    - intros [x [_ hx]]. exact (hx (d x) (tr (0; idpath))).
    - intro x. refine (iff_compose (hd x) _). split.
      + intro p. exact (tr (0; ap Some p)).
      + apply Trunc_rec. intros [k p]. exact (some_inj p).
  Qed.

  (** Fact 19. *)
  Theorem self_halt_inseparable (s : pfun nat Bool) (hs : pf_deterministic s)
    (h : forall x, (self_halt_val epf_theta 1 x -> pf_returns s x true)
                   * (self_halt_val epf_theta 0 x -> pf_returns s x false))
    : hexists (fun x => ((self_halt_val epf_theta 1 x -> Empty)
                         * (self_halt_val epf_theta 0 x -> Empty)
                         * (forall b, pf_returns s x b -> Empty))%type).
  Proof.
    refine (Trunc_functor (-1) _ (epf_universal _ (diag_sep_deterministic s hs))).
    intros [c hc]. exact (c; self_halt_inseparable_at epf_theta s hs h c hc).
  Qed.

  (** Theorem 16: a system weakly representing [self_halt] has an
      independent sentence in every extension sound for it. *)
  Theorem goedel_incompleteness {S : Type} (neg : S -> S) (prv prv' : S -> HProp)
    `{!IsFormalSystem S neg prv'} (r : nat -> S)
    (hr : weakly_represents prv (fun x => self_halt epf_theta x) r)
    (ext : forall φ, prv φ -> prv' φ) (sound : forall x, prv' (r x) -> self_halt epf_theta x)
    : hexists (fun φ => fs_independent neg prv' φ).
  Proof.
    refine (Trunc_functor (-1) _
              (self_halt_undecidable _ (fs_pdec_along_deterministic neg prv' r) _)).
    - intros [x [_ hx]]. exact (r x; fs_independent_of_diverges neg prv' r x hx).
    - intro x. refine (iff_compose _ (fs_pdec_returns_true neg prv' (r x))).
      exact (fun k => ext _ (fst (hr x) k), sound x).
  Qed.

  (** Theorem 20: a system strongly separating the two halves has an
      independent sentence in every consistent extension. *)
  Theorem goedel_rosser {S : Type} (neg : S -> S) (prv prv' : S -> HProp)
    `{!IsFormalSystem S neg prv'} (r : nat -> S)
    (hr : strongly_separates neg prv (self_halt_val epf_theta 1) (self_halt_val epf_theta 0) r)
    (ext : forall φ, prv φ -> prv' φ)
    : hexists (fun φ => fs_independent neg prv' φ).
  Proof.
    refine (Trunc_functor (-1) _
              (self_halt_inseparable _ (fs_pdec_along_deterministic neg prv' r) _)).
    - intros [x [_ hx]]. exact (r x; fs_independent_of_diverges neg prv' r x hx).
    - intro x. split; intro k.
      + exact (fst (fs_pdec_returns_true neg prv' (r x)) (ext _ (fst (hr x) k))).
      + exact (fst (fs_pdec_returns_false neg prv' (r x)) (ext _ (snd (hr x) k))).
  Qed.

  (** Theorem 21: no extension of such a system is decidable. *)
  Theorem essential_undecidability {S : Type} (neg : S -> S) (prv prv' : S -> HProp)
    `{!IsFormalSystem S neg prv'} (r : nat -> S)
    (hr : strongly_separates neg prv (self_halt_val epf_theta 1) (self_halt_val epf_theta 0) r)
    (ext : forall φ, prv φ -> prv' φ) (d : S -> Bool) (hd : decider (fun φ => prv' φ) d)
    : Empty.
  Proof.
    pose (s := fun x (_ : nat) => Some (d (r x))).
    assert (hs : pf_deterministic s).
    { intros x k k' y y' p p'. exact ((some_inj p)^ @ some_inj p'). }
    refine (Trunc_rec _ (self_halt_inseparable s hs _)).
    - intros [x [_ hx]]. exact (hx (d (r x)) (tr (0; idpath))).
    - intro x. split; intro k.
      + exact (tr (0; ap Some (fst (hd (r x)) (ext _ (fst (hr x) k))))).
      + apply tr. exists 0. apply (ap Some). recall (d (r x)) as b eqn:E. destruct b.
        * destruct (fs_consistent (r x) (snd (hd (r x)) E) (ext _ (snd (hr x) k))).
        * exact E.
  Qed.

End UnderEPF.
