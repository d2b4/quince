(** FRACTRAN halting is Diophantine: for a FRACTRAN program [Q] and
    Diophantine [f] and [g], one step [Q : f ν ↦ g ν] is a [Drel]
    (Lemma 7.1, [drel_fr_step]), so is stopping at [f ν] (Lemma 7.2,
    [drel_fr_stop]), and so is halting from [f ν] (Theorem 7.3,
    [drel_fr_halts]), as one step of the reflexive-transitive closure
    of [Logic/DioIterate] followed by a stop. Each of the first two is
    by induction on [Q], through the equivalence that unfolds one
    fraction.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 7, Lemmas 7.1 and 7.2 and Theorem 7.3, pp.
    35:19-35:20, whose proofs give the two equivalences; the proofs
    are written here.

    Contents:
    1. One step (Lemma 7.1)
    2. Stopping (Lemma 7.2)
    3. Halting (Theorem 7.3)

    Layer: Logic.
    Dependencies: Logic Fractran, DioLogic, DioFun, DioPow, DioIterate;
    Combinatorics GraphPaths, NatDivides; Hierarchy List; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Combinatorics Require Import GraphPaths NatDivides.
From Quince.Logic Require Import Fractran DioLogic DioFun DioPow DioIterate.

Local Open Scope nat_scope.
Local Open Scope list_scope.

Section DioFractran.

  Context `{Funext}.

  (** * 1. One step (Lemma 7.1) *)

  Theorem drel_fr_step (Q : list (nat * nat)) {f g : (nat -> nat) -> nat} (hf : Dfun f)
    (hg : Dfun g)
    : Drel (fun ν => fr_step Q (f ν) (g ν)).
  Proof.
    induction Q as [| [p q] Q IH].
    - exact (drel_equiv (fun ν => (idmap, idmap)) drel_false).
    - refine (drel_equiv (R := fun ν => hor (q * g ν = p * f ν)
                                          (prod (~ (q | p * f ν)) (fr_step Q (f ν) (g ν))))
                _ _).
      + intro ν. split.
        * exact tr.
        * exact (Trunc_rec (IsTrunc0 := ishprop_fr_step ((p, q) :: Q) (f ν) (g ν)) idmap).
      + exact (drel_or (drel_feq (dfun_mul (dfun_cst q) hg) (dfun_mul (dfun_cst p) hf))
                 (drel_and (drel_ndivides (dfun_cst q) (dfun_mul (dfun_cst p) hf)) IH)).
  Qed.

  (** * 2. Stopping (Lemma 7.2) *)

  Theorem drel_fr_stop (Q : list (nat * nat)) {f : (nat -> nat) -> nat} (hf : Dfun f)
    : Drel (fun ν => fr_stop Q (f ν)).
  Proof.
    induction Q as [| [p q] Q IH].
    - exact (drel_equiv (fun ν => (fun _ => tt, fun _ => fr_stop_nil (f ν))) drel_true).
    - exact (drel_equiv (fun ν => fr_stop_cons_iff p q Q (f ν))
               (drel_and (drel_ndivides (dfun_cst q) (dfun_mul (dfun_cst p) hf)) IH)).
  Qed.

  (** * 3. Halting (Theorem 7.3) *)

  Theorem drel_fr_halts (Q : list (nat * nat)) {f : (nat -> nat) -> nat} (hf : Dfun f)
    : Drel (fun ν => fr_halts Q (f ν)).
  Proof.
    refine (drel_ex (fun x ν => prod (merely (gpaths (fr_step Q) (f ν) x)) (fr_stop Q x)) _).
    exact (drel_and (drel_rt_closure (drel_fr_step Q (dfun_var 1) (dfun_var 0))
                       (dfun_ren S hf) (dfun_var 0))
             (drel_fr_stop Q (dfun_var 0))).
  Qed.

End DioFractran.

(** [[1/2]] halts from [2ᵏ] for every [k]: a [Drel] in [k]. *)
Example drel_fr_halts_example `{Funext}
  : Drel (fun ν => fr_halts ((1, 2) :: nil) (nat_pow 2 (ν 0)))
  := drel_fr_halts _ (dfun_pow (dfun_cst 2) (dfun_var 0)).
