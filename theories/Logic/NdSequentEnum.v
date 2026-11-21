(** Derivable sequents are enumerable. A data type is a type with
    decidable paths and an enumeration that hits every element
    ([IsDataType]). On a data type a predicate is semi-decidable exactly
    when it is enumerable: a semi-decider is run on the [c]-th element
    for [k] steps at stage [(c, k)] ([enumerator_of_semi_decider_on]),
    and an enumerator is tested for equality
    ([semi_decider_of_enumerator_on]). Lists of an enumerated type are
    enumerated by their length and the codes of their entries
    ([lenum_hits]), and so are sequents, pairs of a context and a
    formula ([senum_hits]). Terms and formulas are data types
    ([isdatatype_term], [isdatatype_form]), and the checker of [NdCheck]
    semi-decides derivability of a sequent ([semi_decider_nd]), so the
    derivable sequents of either mode, intuitionistic or classical, are
    enumerable ([enumerator_nd]).

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Definition 5 and Fact 6, p. 6
    ("T and F are data types and Γ ⊢ φ and Γ ⊢c φ are enumerable"), and
    Kirst and Peters, "Gödel's theorem without tears: essential
    incompleteness in synthetic computability", CSL 2023, LIPIcs 252,
    Definition 1 and Fact 2, p. 30:4, which states the agreement of
    semi-decidability and enumerability on [nat]; here it is proved on
    any data type, [Logic/SyntheticComputability] having the case of
    [nat]. Departures: derivability is truncated to a proposition, as in
    [NdEnum], since the enumerator only says that a sequent appears; the
    signature's symbols are enumerated by functions into [maybe], as in
    [FormEnum].

    Contents:
    1. Data types
    2. Lists and sequents
    3. Derivable sequents

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List DiagonalSum.
From Quince.Combinatorics Require Import Maybe.
From Quince.Logic Require Import Syntax NaturalDeduction SyntheticComputability FormEnum
  FormDec NdCheck NdEnum.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Data types *)

(** Forster, Kirst and Wehr, Definition 5: discrete and enumerable. *)
Definition IsDataType (X : Type) : Type
  := DecidablePaths X * {ex : nat -> maybe X & forall x, Hits ex x}.

Section DataType.

  Context {X : Type}.

  (** Stage [(c, k)] runs the semi-decider on the [c]-th element for [k]
      steps. *)
  Definition enum_of_semi_on (ex : nat -> maybe X) (f : X -> nat -> Bool) : nat -> option X
    := fun n => match ex (fst (diag_pair n)) with
                | inl x => if f x (snd (diag_pair n)) then Some x else None
                | inr _ => None
                end.

  (** Stage [n] asks whether the [n]-th output is [x]. *)
  Definition semi_of_enum_on `{DecidablePaths X} (e : nat -> option X) : X -> nat -> Bool
    := fun x n => match e n with
                  | Some y => if dec_paths y x then true else false
                  | None => false
                  end.

  (** Kirst and Peters, Fact 2, on a data type: semi-decidable predicates
      are enumerable. *)
  Lemma enumerator_of_semi_decider_on (ex : nat -> maybe X) (hx : forall x, Hits ex x)
    (P : X -> Type) (f : X -> nat -> Bool) (hf : semi_decider P f)
    : enumerator P (enum_of_semi_on ex f).
  Proof.
    intro x; split.
    - intro px. pose proof (fst (hf x) px) as hk. pose proof (hx x) as hc.
      strip_truncations. destruct hk as [k hk], hc as [c hc].
      refine (tr (pair_code c k; _)). unfold enum_of_semi_on.
      rewrite diag_pair_code. cbn [fst snd]. rewrite hc. cbn. rewrite hk. reflexivity.
    - intro h. apply (snd (hf x)). revert h. refine (Trunc_functor (-1) _). intros [n hn].
      exists (snd (diag_pair n)). unfold enum_of_semi_on in hn.
      destruct (ex (fst (diag_pair n))) as [y | u].
      + recall (f y (snd (diag_pair n))) as b eqn:E. rewrite E in hn.
        destruct b.
        * exact (transport (fun z => f z _ = true) (some_inj hn) E).
        * destruct (none_ne_some hn).
      + destruct (none_ne_some hn).
  Qed.

  (** And enumerable predicates on a discrete type are semi-decidable. *)
  Lemma semi_decider_of_enumerator_on `{DecidablePaths X} (P : X -> Type)
    (e : nat -> option X) (he : enumerator P e) : semi_decider P (semi_of_enum_on e).
  Proof.
    intro x; split.
    - intro px. refine (Trunc_functor (-1) _ (fst (he x) px)). intros [n hn].
      exists n. unfold semi_of_enum_on. rewrite hn.
      destruct (dec_paths x x) as [_ | ne]; [reflexivity | destruct (ne idpath)].
    - intro h. apply (snd (he x)). revert h. refine (Trunc_functor (-1) _). intros [n hn].
      exists n. unfold semi_of_enum_on in hn. destruct (e n) as [y |].
      + destruct (dec_paths y x) as [p | _].
        * exact (ap Some p).
        * destruct (false_ne_true hn).
      + destruct (false_ne_true hn).
  Qed.

End DataType.

(** On [nat], with every number its own code, the stage of [enumerator_of_semi_decider_on]
    is the stage of [enum_of_semi]. *)
Example enum_of_semi_on_nat (f : nat -> nat -> Bool) (n : nat)
  : enum_of_semi_on (fun c => just c) f n = enum_of_semi f n
  := idpath.

Example semi_of_enum_on_nat (e : nat -> option nat) (x n : nat)
  : semi_of_enum_on e x n = semi_of_enum e x n
  := idpath.

(** * 2. Lists and sequents *)

Section Lists.

  Context {X : Type} (ex : nat -> maybe X).

  (** A list of length [k]: the code of its head paired with the code of
      its tail. *)
  Fixpoint lenum_len (k c : nat) : maybe (list X)
    := match k with
       | O => just nil
       | S k => flatmap (fun x => flatmap (fun l => just (x :: l)) (lenum_len k (snd (diag_pair c))))
                  (ex (fst (diag_pair c)))
       end.

  (** A list: its length paired with its code. *)
  Definition lenum (c : nat) : maybe (list X)
    := lenum_len (fst (diag_pair c)) (snd (diag_pair c)).

  Lemma lenum_len_hits (hx : forall x, Hits ex x) (l : list X)
    : merely {c : nat & lenum_len (length l) c = just l}.
  Proof.
    induction l as [| x l IH]; [exact (tr (0; idpath)) |].
    pose proof (hx x) as hc. strip_truncations. destruct hc as [a ha], IH as [b hb].
    refine (tr (pair_code a b; _)). cbn [lenum_len length].
    rewrite diag_pair_code. cbn [fst snd]. rewrite ha. cbn. rewrite hb. reflexivity.
  Qed.

  Theorem lenum_hits (hx : forall x, Hits ex x) (l : list X) : Hits lenum l.
  Proof.
    pose proof (lenum_len_hits hx l) as h. strip_truncations. destruct h as [c hc].
    refine (tr (pair_code (length l) c; _)). unfold lenum.
    rewrite diag_pair_code. exact hc.
  Qed.

End Lists.

Example lenum_len_two (a b : nat)
  : lenum_len (fun c => just c) 2 (pair_code a (pair_code b 0)) = just [a, b].
Proof. unfold lenum_len. rewrite !diag_pair_code. reflexivity. Qed.

Example lenum_one (a : nat)
  : lenum (fun c => just c) (pair_code 1 (pair_code a 0)) = just [a].
Proof. unfold lenum. rewrite diag_pair_code. cbn [fst snd lenum_len]. rewrite diag_pair_code. reflexivity. Qed.

Section Sequents.

  Context {Sg : FolSig} (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg)).

  (** A sequent: the code of its context paired with the code of its
      conclusion. *)
  Definition senum {n : nat} (c : nat) : maybe (list (form Sg n) * form Sg n)
    := flatmap (fun Γ => flatmap (fun φ => just (Γ, φ)) (fenum fe pe (snd (diag_pair c))))
         (lenum (fenum fe pe) (fst (diag_pair c))).

  Example senum_code {n : nat} (a b : nat)
    : senum (n := n) (pair_code a b)
      = flatmap (fun Γ => flatmap (fun φ => just (Γ, φ)) (fenum fe pe b)) (lenum (fenum fe pe) a).
  Proof. unfold senum. rewrite diag_pair_code. reflexivity. Qed.

  Theorem senum_hits `{Funext} (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P)
    {n : nat} (s : list (form Sg n) * form Sg n) : Hits (senum (n := n)) s.
  Proof.
    destruct s as [Γ φ].
    pose proof (lenum_hits _ (fun ψ => fenum_hits fe pe hfe hpe ψ) Γ) as hΓ.
    pose proof (fenum_hits fe pe hfe hpe φ) as hφ.
    strip_truncations. destruct hΓ as [a ha], hφ as [b hb].
    refine (tr (pair_code a b; _)). unfold senum.
    rewrite diag_pair_code. cbn [fst snd]. rewrite ha. cbn. rewrite hb. reflexivity.
  Qed.

End Sequents.

(** * 3. Derivable sequents *)

Section Derivable.

  Context `{Funext} {Sg : FolSig} `{DecidablePaths (fol_func Sg)}
    `{DecidablePaths (fol_pred Sg)}
    (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg))
    (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P).

  (** Forster, Kirst and Wehr, Fact 6: terms and formulas are data types. *)
  Definition isdatatype_term (n : nat) : IsDataType (term Sg n)
    := (_, (tenum fe; fun t => tenum_hits fe hfe t)).

  Definition isdatatype_form (n : nat) : IsDataType (form Sg n)
    := (_, (fenum fe pe; fun φ => fenum_hits fe pe hfe hpe φ)).

  (** Stage [(d, c)] checks the sequent with fuel [d] and code [c]. *)
  Definition nd_semi (m : ndmode) {n : nat} (s : list (form Sg n) * form Sg n) (k : nat) : Bool
    := chk fe pe m (fst (diag_pair k)) n (snd (diag_pair k)) (fst s) (snd s).

  Example nd_semi_code (m : ndmode) {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) (d c : nat)
    : nd_semi m (Γ, φ) (pair_code d c) = chk fe pe m d n c Γ φ.
  Proof. unfold nd_semi. rewrite diag_pair_code. reflexivity. Qed.

  Theorem semi_decider_nd (m : ndmode) (n : nat)
    : semi_decider (fun s : list (form Sg n) * form Sg n => merely (nd m (fst s) (snd s)))
        (nd_semi m).
  Proof.
    intros [Γ φ]. split.
    - intro h. strip_truncations.
      pose proof (chk_complete fe pe hfe hpe m h) as hc. strip_truncations.
      destruct hc as [d [c K]].
      refine (tr (pair_code d c; _)). unfold nd_semi. rewrite diag_pair_code.
      exact (K d (leq_refl d)).
    - intro h. strip_truncations. destruct h as [k hk].
      exact (tr (chk_sound fe pe m _ _ Γ φ hk)).
  Qed.

  (** Forster, Kirst and Wehr, Fact 6: [Γ ⊢ φ] and [Γ ⊢c φ] are
      enumerable. *)
  Theorem enumerator_nd (m : ndmode) (n : nat)
    : enumerator (fun s : list (form Sg n) * form Sg n => merely (nd m (fst s) (snd s)))
        (enum_of_semi_on (senum fe pe) (nd_semi m)).
  Proof.
    exact (enumerator_of_semi_decider_on _ (senum_hits fe pe hfe hpe) _ _ (semi_decider_nd m n)).
  Qed.

End Derivable.
