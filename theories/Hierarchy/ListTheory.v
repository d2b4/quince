(** The theory of lists, a facade: it re-exports the files that
    re-prove Coq-HoTT's Spaces.List.Theory, so a file that imported
    that kernel module imports this one. ListLength (lengths of maps,
    concatenations and folds), ListReverse (reversal), ListNth
    (getting elements), ListRemove (drop, take, remove, filter),
    ListSeq (sequences of naturals) and ListForall (repeat,
    [for_all] and [list_exists]).

    Re-exported from Coq-HoTT (commit fd312335), module
    Spaces.List.Theory; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md).

    Layer: Hierarchy.
    Dependencies: Hierarchy ListLength, ListReverse, ListNth,
    ListRemove, ListSeq, ListForall.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From Quince.Hierarchy Require Export ListLength ListReverse ListNth
  ListRemove ListSeq ListForall.
