# Source attribution

Every ported file says where it came from in two places that must agree:
the file's docstring and its row in the ledger, in the file under `docs/sources/ledger/` that
the index `docs/sources/ledger.md` names.

## In the file header

- The upstream library and module path
  (`UniMath.OrderTheory.DCPOs.Core.Basics`), or the book and section.
- The upstream author when the source names one.
- The upstream identifier when the source has one (StatProofBook proof
  ID and slug).
- The word `Original` when the file has no upstream.

## In the ledger

One file per source under `docs/sources/ledger/` with: upstream URL, license (name, the URL where
it was read, and the date), and the pinned commit. Then one row per
file with the upstream path or identifier, the Quince path, the
upstream line count, and the port kind. Original files have no source and are
split by top-level directory; `docs/sources/ledger.md` says where a
new row goes and how a long cell is noted.

## License obligations

The rules are in `docs/standards/licensing.md`; this is how they show
up in a file.

- **UniMath** (MIT-style, notice required): the header's `License:`
  line points at the verbatim notice in `docs/sources/licenses/`.
- **StatProofBook** (CC BY-SA 4.0): the port is an adaptation. The
  header's `Source:` line gives the proof ID, slug, title, author, date,
  and page URL; the `License:` line says CC BY-SA 4.0 and points at the
  directory `LICENSE`. The whole of `theories/StatsBook/` is under that
  license.
- **Coq-HoTT** (BSD 2-clause): imported, not copied. A file whose
  proof follows a Coq-HoTT construction as a pattern says so in its
  `License:` line and the notice is kept in `docs/sources/licenses/`.
- **Original**: `License: MIT (this repository's LICENSE). Original.`

Licenses were read on 2026-10-16 from the upstream repositories; the
ledger and `docs/sources/licenses/` carry the URLs and texts.
