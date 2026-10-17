# Licensing

The repository is MIT (`LICENSE` at the root) except where a directory
says otherwise. Ported material brings obligations with it; these rules
keep every obligation visible in the tree and checked by the script.

## Rules

**Every file header ends with a `License:` line** naming one of the
licenses in the allow-list in `scripts/check_standards.sh`: `MIT`,
`CC BY-SA 4.0`, `UniMath license`, `BSD 2-clause`. The line also says
where the notice lives when the license requires one to be kept. The
script rejects a header without it.

**Share-alike material lives in its own directory with its own
`LICENSE`.** Today that is `theories/StatsBook/` (CC BY-SA 4.0, adapted
from StatProofBook). Every file in such a directory declares that
license; the script checks the directory. Share-alike files never move
into an MIT directory, and MIT files never move into a share-alike one
without the move being a deliberate relicensing.

**Upstream notices are kept verbatim** in `docs/sources/licenses/`, one
file per source, with the URL, commit, and date retrieved at the top.
The root `NOTICE` lists them. Permissive licenses (UniMath, BSD) allow
derived work under MIT as long as the notice travels with it; keeping
the notice here is what satisfies that condition.

**Attribution is per file, not per repository.** A ported file names
the upstream module or page, its author, and, for CC-licensed
sources, the page URL and date. The ledger row carries the commit.

**A source is admitted only after the license gate**, recorded in the
ledger before any file is written:

1. The license is identified by name and read at its URL; the text is
   saved under `docs/sources/licenses/`.
2. It permits derivative work. Sources with no license, or with
   NonCommercial or NoDerivatives terms, are not ported.
3. Its obligations are listed: notice, attribution fields,
   share-alike. Share-alike sources get their own directory and
   `LICENSE` before the first port.
4. It is added to the table below, and to the allow-list in the
   script if its name is new.

## Sources and their treatment

| Source | License | Treatment |
| --- | --- | --- |
| Coq-HoTT | BSD 2-clause | The kernel directories are a build dependency, imported not copied. Files re-proved from `Classes` (`theories/Hierarchy/`) are derived work kept under BSD 2-clause; the notice is kept verbatim and each header names the module. |
| UniMath | UniMath license (MIT-style) | Translated files are derived work, kept under MIT; the UniMath notice is kept verbatim and cited in each header. |
| StatProofBook | CC BY-SA 4.0 | Formal proofs are treated as adaptations: `theories/StatsBook/` is CC BY-SA 4.0 with its own `LICENSE`, and each file attributes page, author, date, and URL. |
| Rocq Stdlib | LGPL 2.1 | Only the ring/field tactic modules are imported. `Reals/Axioms.v` follows the shape of `Raxioms.v`, and the files whose ledger rows name a Stdlib module (`Reals/Inequalities`, `Sum`, `Pow`, `MinMax`, `Abs`, `AbsTriangle`, `Dist`, `Combinatorics/Permutation`) take its statement list as shape only; all are written fresh; nothing is copied. |
| HoTT Book | CC BY-SA 3.0 | Not yet ported. Would need its own share-alike directory, as StatsBook does. |

## Why

Two of the sources carry conditions that an MIT banner alone does not
meet: UniMath requires its notice to accompany copies, and
StatProofBook requires attribution and share-alike. Treating formal
proofs as adaptations is the conservative reading; it costs one
directory license and a header line, and it removes the need to argue
the point later. Putting the gate before the first port, rather than
at review, keeps a disallowed source from ever entering the tree.
