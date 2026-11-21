(** The Eckmann–Hilton 3-loops. For a pointed type [A] and a path
    [p : pt = x], the paths [pt = x] pointed at [p] are the loops of
    [A], by [q ↦ q @ p^], so their loops are the 2-loops of [A]. For a
    2-loop [s], the kernel's [eckmann_hilton s s : s @ s = s @ s] is a
    loop at [s @ s] in the 2-loops of [A], and so a 3-loop of [A]:
    [eh_3loop s]. The kernel's argument exchanges [whiskerR p 1] past
    [whiskerL 1 q], the shape of upstream's [inv-eckmann-hilton-Ω²],
    which braids [p] under [q]; exchanging [whiskerL 1 p] past
    [whiskerR q 1] instead gives a second path [eckmann_hilton' p q],
    the shape of upstream's [eckmann-hilton-Ω²], braiding [p] over [q];
    and [eckmann_hilton' q p] is the inverse of
    [eckmann_hilton p q], so the two 3-loops are inverse. This is not
    the syllepsis, which relates [eckmann_hilton p q] to
    [eckmann_hilton q p] for 3-loops (SyntheticHomotopy/Syllepsis's [eh_V]).

    Adapted from agda-unimath (commit 75518656), modules
    synthetic-homotopy-theory.loop-spaces
    ([pointed-equiv-loop-pointed-identity]),
    synthetic-homotopy-theory.double-loop-spaces
    ([pointed-equiv-2-loop-pointed-identity]) and
    synthetic-homotopy-theory.eckmann-hilton-argument
    ([inv-eckmann-hilton-Ω²], [compute-inv-inv-eckmann-hilton-Ω²],
    [3-loop-eckmann-hilton-Ω²], [inv-3-loop-eckmann-hilton-Ω²],
    [compute-inv-inv-3-loop-eckmann-hilton-Ω²]); Egbert Rijke, Fredrik
    Bakke, Raymond Baker and the agda-unimath contributors. Upstream's
    [inv-eckmann-hilton-Ω²] is the kernel's [eckmann_hilton]
    (Basics/PathGroupoids) and its [eckmann-hilton-Ω²] is
    [eckmann_hilton'], so [eh_3loop] is upstream's
    [inv-3-loop-eckmann-hilton-Ω²] and [eh_3loop'] its
    [3-loop-eckmann-hilton-Ω²]; upstream's whiskering unit laws are by the kernel's [whiskerR_p1],
    [whiskerL_1p] and [concat_whisker]; upstream's [map-Ω] is
    SyntheticHomotopy/LoopsFunctor's [ploops_fun].

    Contents:
    1. Loops of a path type
    2. Eckmann–Hilton by the other exchange
    3. The Eckmann–Hilton 3-loops

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module synthetic-homotopy-theory.loop-spaces
    (`pointed-equiv-loop-pointed-identity`),
    synthetic-homotopy-theory.double-loop-spaces
    (`pointed-equiv-2-loop-pointed-identity`),
    synthetic-homotopy-theory.eckmann-hilton-argument
    (`inv-eckmann-hilton-Ω²`, `compute-inv-inv-eckmann-hilton-Ω²`, the two
    3-loops and `compute-inv-inv-3-loop-eckmann-hilton-Ω²`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 212, 140, 799 upstream lines;
    adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv Pointed.Loops.
From Quince.Algebra Require Import OoGroup.
From Quince.SyntheticHomotopy Require Import LoopsFunctor.

Local Open Scope pointed_scope.

(** * 1. Loops of a path type *)

Section PathLoops.

  Context (A : pType) {x : A} (p : point A = x).

  (** The paths [pt = x], pointed at [p], are the loops of [A]. *)
  Definition pequiv_path_loops : [point A = x, p] <~>* loops A
    := Build_pEquiv' (equiv_concat_r p^ (point A)) (concat_pV p).

  Example pequiv_path_loops_apply (q : point A = x) : pequiv_path_loops q = q @ p^
    := idpath.

  (** So their loops are the 2-loops of [A]. *)
  Definition pequiv_loops_path_loops2 : loops [point A = x, p] <~>* loops (loops A)
    := Build_pEquiv (ploops_fun pequiv_path_loops) _.

  Example pequiv_loops_path_loops2_apply (r : p = p)
    : pequiv_loops_path_loops2 r = (concat_pV p)^ @ (ap (fun q => q @ p^) r @ concat_pV p)
    := idpath.

End PathLoops.

(** * 2. Eckmann–Hilton by the other exchange *)

Section Other.

  Context {X : Type} {a : X}.

  (** The kernel's [eckmann_hilton] exchanges [whiskerR p 1] past
      [whiskerL 1 q]; this one exchanges [whiskerL 1 p] past
      [whiskerR q 1]. *)
  Definition eckmann_hilton' (p q : idpath a = idpath a) : p @ q = q @ p
    := (whiskerL_1p p @@ whiskerR_p1 q)^
       @ (concat_p1 _ @@ concat_p1 _)
       @ (concat_1p _ @@ concat_1p _)
       @ (concat_whisker _ _ _ _ q p)^
       @ (concat_1p _ @@ concat_1p _)^
       @ (concat_p1 _ @@ concat_p1 _)^
       @ (whiskerR_p1 q @@ whiskerL_1p p).

  Example eckmann_hilton'_1 : eckmann_hilton' (idpath (idpath a)) 1 = 1 := idpath.

  (** Braiding [p] under [q] and then [q] over [p] is trivial. *)
  Lemma inv_eckmann_hilton' (p q : idpath a = idpath a)
    : (eckmann_hilton' q p)^ = eckmann_hilton p q.
  Proof.
    unfold eckmann_hilton', eckmann_hilton.
    rewrite !inv_pp, !inv_V, !concat_pp_p. reflexivity.
  Qed.

End Other.

(** * 3. The Eckmann–Hilton 3-loops *)

Section ThreeLoops.

  Context (A : pType).

  (** For a 2-loop [s], [eckmann_hilton s s] is a loop at [s @ s] in
      the 2-loops, so a 3-loop. *)
  Definition eh_3loop (s : loops (loops A)) : loops (loops (loops A))
    := pequiv_loops_path_loops2 (loops A) (s @ s) (eckmann_hilton s s).

  Example eh_3loop_1 : eh_3loop 1 = 1 := idpath.

  (** The 3-loop of the other exchange. *)
  Definition eh_3loop' (s : loops (loops A)) : loops (loops (loops A))
    := pequiv_loops_path_loops2 (loops A) (s @ s) (eckmann_hilton' s s).

  Example eh_3loop'_1 : eh_3loop' 1 = 1 := idpath.

  (** The two 3-loops are inverse. *)
  Theorem eh_3loop'_inv (s : loops (loops A)) : eh_3loop' s = (eh_3loop s)^.
  Proof.
    unfold eh_3loop', eh_3loop.
    refine (_ @ loops_fun_V _ _). apply ap.
    refine (_ @ ap inverse (inv_eckmann_hilton' s s)). exact (inv_V _)^.
  Qed.

End ThreeLoops.
