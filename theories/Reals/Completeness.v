(** Completeness of the real numbers: every predicate [E : R -> HProp]
    that is merely bounded above and merely inhabited has a least upper
    bound. Until 2026-11-18 this file declared [completeness] as the
    tenth axiom of [R]; since the switch of the foundation gap "The
    Dedekind cuts as the reals" (concept map), it declares nothing and
    re-exports Reals/Dedekind, whose section 4 defines [is_upper_bound],
    [is_lub], [bound] and [completeness] at the cuts, the last under
    [ExcludedMiddle] and [Univalence] as instance arguments. The
    axiomatic version is at commit 4a036699
    ([git show 4a036699:theories/Reals/Completeness.v]).

    Original: re-exports Reals/Dedekind; nothing is ported.

    Layer: Reals.

    License: MIT (this repository's LICENSE). *)

From Quince.Reals Require Export Dedekind.
