# Source attribution

Every ported file says where it came from in two places that must agree:
the file's docstring and its row in `docs/sources/ledger.md`.

## In the file header

- The upstream library and module path
  (`UniMath.OrderTheory.DCPOs.Core.Basics`), or the book and section.
- The upstream author when the source names one.
- The upstream identifier when the source has one (StatProofBook proof
  ID and slug).
- The word `Original` when the file has no upstream.

## In the ledger

One section per source with: upstream URL, license (name, the URL where
it was read, and the date), and the pinned commit. Then one row per
file with the upstream path or identifier, the Quince path, the line
counts, and the port kind.

## License obligations

- **BSD 2-clause** (Coq-HoTT): keep the copyright notice when copying
  code; Quince imports Coq-HoTT rather than copying it.
- **UniMath license** (MIT-style): the notice must accompany copies or
  substantial portions. Translated files cite the module and author in
  the header; that is the notice.
- **CC BY-SA 4.0** (StatProofBook): attribution plus share-alike for
  adaptations. The formal proofs are new work stating the same theorem;
  the header cites the proof ID and the ledger links the page. If a
  file ever reproduces StatProofBook prose, that file is CC BY-SA 4.0
  and says so in its header.

Licenses were read on 2026-10-16 from the upstream repositories; the
ledger carries the URLs.
