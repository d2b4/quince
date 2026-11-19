(** Polynomial time, the classes P and NP, and polynomial-time
    reductions, in the weak call-by-value λ-calculus L over bit strings.
    A function is computable in polynomial time when some program
    computes it within a polynomially bounded time and its results have
    polynomially bounded size. P decides by such a function, NP verifies
    a certificate of polynomially bounded length with a decider in P on
    Scott-encoded pairs, and a reduction is such a function preserving
    the problem. Polynomial-time functions compose, so reductions form a
    preorder and P is closed under them; every problem in P is in NP,
    with the empty certificate.

    Original, following Gäher and Kunze, "Mechanising complexity
    theory: the Cook-Levin theorem in Coq", ITP 2021, section 3,
    pp. 5-6: Definition 1 (polynomial bounds, by a monotone
    polynomial), Definition 2 (polynomial-time computability, with the
    result size bounded), Definitions 3-5 (P, NP by verifiers,
    reductions) and Lemma 7.3 (reductions a preorder). Here inputs and
    certificates are bit strings measured by their length, where theirs
    are general encodable types measured by encoding size and, in
    Definition 4, L-terms; length and encoding size differ by a constant
    factor ([tsize_enc_list_le]). The proofs are original.

    Contents:
    1. Pairs of bit strings
    2. Polynomial time
    3. P, NP and reductions

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Complexity Require Import WeakCbv ScottEncoding LComputable PolyBound.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Pairs of bit strings *)

(** The Scott encoding of a pair, [λc. c ⌜x⌝ ⌜y⌝], at every scope. *)
Definition enc_pair_at {n : nat} (x y : list Bool) : Ter n
  := lam_abs (lam_app (lam_app (tvar var0) (enc_list_at x)) (enc_list_at y)).

Definition enc_pair (z : list Bool * list Bool) : Ter 0 := enc_pair_at (fst z) (snd z).

Example lam_tree_enc_pair_nil
  : lam_tree (enc_pair (nil, nil))
    = lt_abs (lt_app (lt_app (lt_var 0) (list_tree nil)) (list_tree nil))
  := idpath.

Definition isabs_enc_pair (z : list Bool * list Bool) : IsAbs (enc_pair z) := (_; idpath).

(** A pair's size is the sum of the lengths. *)
Definition pair_size (z : list Bool * list Bool) : nat := length (fst z) + length (snd z).

Example pair_size_ex : pair_size ([true], [false, false]) = 3 := idpath.

(** The first projection, [λz. z (λab. a)]. *)
Definition lam_fst : Ter 1 := lam_app (tvar var0) (lam_abs (lam_abs (tvar var1))).

Example lam_tree_fst
  : lam_tree lam_fst = lt_app (lt_var 0) (lt_abs (lt_abs (lt_var 1))) := idpath.

Section Fst.

  (** The first projection takes four steps: into the program, into the
      pair, and twice into [λab. a]. *)
  Theorem lcomputable_fst
      `{H : Funext} : IsLComputableIn enc_pair enc_list pair_size fst (fun _ => 4).
  Proof.
    exists lam_fst. intros [x y]. exists 4. split; [split|].
    2: exact (isabs_enc_list x). 2: exact (leq_refl 4).
    pose (k := lam_abs (lam_abs (tvar var1)) : Ter 0).
    refine (_; (lstep_to (t' := lam_app (enc_pair (x, y)) k)
                  (lstep_beta_abs lam_fst (isabs_enc_pair (x, y))) (subst_lam_app _ _ _), _)).
    refine (_; (lstep_to (t' := lam_app (lam_app k (enc_list x)) (enc_list y))
                  (lstep_beta _ (lam_abs (tvar var1))) _, _)).
    { refine (inst_app2 _ _ _ _ @ _).
      exact (ap011 (fun u v => lam_app (lam_app k u) v)
               (subst_enc_list_at x _) (subst_enc_list_at y _)). }
    refine (_; (lstep_appl _ _ _ (lstep_beta_abs (lam_abs (tvar var1)) (isabs_enc_list x)), _)).
    refine (_; (lstep_to (t' := enc_list x) (lstep_beta_abs _ (isabs_enc_list y)) _, idpath)).
    unfold inst. exact (subst_rename _ _ _ @ subst_enc_list_at x _).
  Qed.

End Fst.

(** * 2. Polynomial time *)

(** [f] is computable in polynomial time (Gäher and Kunze, Definition
    2): within a polynomially bounded time [T], with the size of its
    results bounded by a polynomially bounded [r]. *)
Definition IsPolyTime `{lem : ExcludedMiddle} `{ua : Univalence}
    {X Y : Type} (encX : X -> Ter 0) (encY : Y -> Ter 0)
  (sizeX : X -> nat) (sizeY : Y -> nat) (f : X -> Y) : HProp
  := Build_HProp (merely {T : nat -> nat & {r : nat -> nat &
       (IsLComputableIn encX encY sizeX f T * poly_bounded T * poly_bounded r
        * forall x, sizeY (f x) <= r (sizeX x))%type}}).

(** The identity takes one step and keeps the size. *)
Lemma polytime_id `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (encX : X -> Ter 0) (size : X -> nat)
  (a : forall x, IsAbs (encX x))
  : IsPolyTime encX encX size size idmap.
Proof.
  exact (tr (_; (idmap; (lcomputable_id encX size a, poly_bounded_const 1, poly_bounded_id,
                         fun x => leq_refl _)))).
Qed.

Section Compose.

  (** Polynomial-time functions compose. The bounds of [f] are first
      raised to monotone polynomials, so that they may be applied to
      the bound [r_g] on the size of [g]'s results. *)
  Theorem polytime_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {X Y Z : Type} {encX : X -> Ter 0} {encY : Y -> Ter 0}
    {encZ : Z -> Ter 0} {sizeX : X -> nat} {sizeY : Y -> nat} {sizeZ : Z -> nat}
    {f : Y -> Z} {g : X -> Y} (a : forall x, IsAbs (encX x))
    : IsPolyTime encY encZ sizeY sizeZ f -> IsPolyTime encX encY sizeX sizeY g
      -> IsPolyTime encX encZ sizeX sizeZ (f o g).
  Proof.
    intros pf pg. strip_truncations.
    destruct pf as [Tf [rf [[[cf hTf] hrf] bf]]], pg as [Tg [rg [[[cg hTg] hrg] bg]]].
    pose proof (poly_bounded_le_poly_bound Tf hTf) as qT.
    pose proof (poly_bounded_le_poly_bound rf hrf) as qr.
    clear hTf hrf. strip_truncations.
    (* [strip_truncations] also opened [hTg] and [hrg]; [tr] gives them back. *)
    destruct qT as [c [d qT]], qr as [c' [d' qr]].
    refine (tr (_; (fun n => poly_bound c' d' (rg n); (_, _, _, fun x => _)))).
    - refine (lcomputable_compose_bounded rg a bg (fun n m l => poly_bound_monotone c d l)
                (lcomputable_mono qT cf) cg).
    - refine (poly_bounded_add _ _ (poly_bounded_add _ _ (poly_bounded_const 1) (tr hTg)) _).
      exact (poly_bounded_compose rg _ (tr hrg) (poly_bounded_poly_bound c d)).
    - exact (poly_bounded_compose rg _ (tr hrg) (poly_bounded_poly_bound c' d')).
    - exact (leq_trans (bf (g x)) (leq_trans (qr _) (poly_bound_monotone c' d' (bg x)))).
  Qed.

End Compose.

(** * 3. P, NP and reductions *)

(** [p] is decided in polynomial time on inputs encoded by [encX] and
    measured by [sizeX] (Definition 3). *)
Definition InPOn `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (encX : X -> Ter 0) (sizeX : X -> nat) (p : X -> Type) : HProp
  := Build_HProp (merely {f : X -> Bool &
       (IsPolyTime encX enc_bool sizeX (fun _ => 0) f * forall x, p x <-> f x = true)%type}).

(** P, on bit strings measured by their length. *)
Definition InP `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : list Bool -> Type) : HProp := InPOn enc_list length p.

(** NP by verifiers (Definition 4): a relation decided in polynomial
    time on pairs, which implies [p], with a certificate of polynomially
    bounded length for each instance of [p]. Gäher and Kunze's item 3
    bounds the certificate by [f ‖⌜y⌝‖]; the input [x] is meant. Their
    certificates are L-terms; here they are bit strings. *)
Definition InNP `{lem : ExcludedMiddle} `{ua : Univalence} (p : list Bool -> Type) : HProp
  := Build_HProp (merely {R : list Bool -> list Bool -> Type & {b : nat -> nat &
       (InPOn enc_pair pair_size (fun z => R (fst z) (snd z))
        * (forall x y, R x y -> p x)
        * (forall x, p x -> {y : list Bool & (length y <= b (length x)) * R x y})
        * poly_bounded b)%type}}).

(** Polynomial-time many-one reductions (Definition 5). *)
Definition PolyReduces `{lem : ExcludedMiddle} `{ua : Univalence} (p q : list Bool -> Type) : HProp
  := Build_HProp (merely {g : list Bool -> list Bool &
       (IsPolyTime enc_list enc_list length length g * forall x, p x <-> q (g x))%type}).

Lemma polyreduces_refl `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : list Bool -> Type) : PolyReduces p p.
Proof. exact (tr (idmap; (polytime_id enc_list length isabs_enc_list, fun x => (idmap, idmap)))). Qed.

Section Classes.

  (** Reductions compose (Lemma 7.3). *)
  Theorem polyreduces_trans `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (p q r : list Bool -> Type)
    : PolyReduces p q -> PolyReduces q r -> PolyReduces p r.
  Proof.
    intros hpq hqr. strip_truncations.
    destruct hpq as [g [cg hg]], hqr as [h [ch hh]].
    refine (tr (h o g; (polytime_compose isabs_enc_list ch cg, fun x => _))).
    exact (iff_compose (hg x) (hh (g x))).
  Qed.

  (** P is closed under reductions. *)
  Theorem inP_polyreduces `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (p q : list Bool -> Type) : InP q -> PolyReduces p q -> InP p.
  Proof.
    intros hq hpq. strip_truncations.
    destruct hq as [f [cf hf]], hpq as [g [cg hg]].
    refine (tr (f o g; (polytime_compose isabs_enc_list cf cg, fun x => _))).
    exact (iff_compose (hg x) (hf (g x))).
  Qed.

  (** The first projection is computable in polynomial time. *)
  Lemma polytime_fst `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} : IsPolyTime enc_pair enc_list pair_size length fst.
  Proof.
    exact (tr (fun _ => 4; (idmap; (lcomputable_fst, poly_bounded_const 4, poly_bounded_id,
                                    fun z => leq_add_r _ _)))).
  Qed.

  (** Every problem in P is in NP: the verifier ignores the
      certificate, and the empty certificate serves. *)
  Theorem inP_inNP `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (p : list Bool -> Type) : InP p -> InNP p.
  Proof.
    intro hp. strip_truncations. destruct hp as [f [cf hf]].
    refine (tr (fun x _ => p x; (fun _ => 0; (_, fun x y h => h, fun x h => (nil; (leq_refl 0, h)),
                                             poly_bounded_const 0)))).
    exact (tr (f o fst; (polytime_compose isabs_enc_pair cf polytime_fst, fun z => hf (fst z)))).
  Qed.

  (** The empty string is recognised in polynomial time, by [is_nil] in
      at most five steps; so it is in NP. *)
  Example inP_nil `{lem : ExcludedMiddle} `{ua : Univalence} `{H : Funext} : InP (fun x => x = nil).
  Proof.
    refine (tr (is_nil; (tr (fun _ => 5; (fun _ => 0; (lcomputable_is_nil, poly_bounded_const 5,
                                                      poly_bounded_const 0, fun _ => leq_refl 0))),
                         fun x => _))).
    destruct x as [| b y].
    - exact (fun _ => idpath, fun _ => idpath).
    - exact (ap is_nil, fun h => Empty_rec (false_ne_true h)).
  Qed.

  Example inNP_nil `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} : InNP (fun x => x = nil) := inP_inNP _ inP_nil.

End Classes.
