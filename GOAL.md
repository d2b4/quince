# Goal

The `/goal` condition for the current effort, kept here so it can be
re-set on a resumed session with `/goal <condition>`:

> In ~/quince, port these six UniMath modules from the pinned commit
> 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94 (clone it read-only into the
> scratchpad to read upstream and measure line counts):
> OrderTheory.Lattice.Bounded, OrderTheory.Lattice.Distributive,
> OrderTheory.Lattice.Complement, OrderTheory.Lattice.Boolean,
> OrderTheory.DCPOs.Core.WayBelow, Combinatorics.BoundedSearch. Each
> lands as a new theories/OrderTheory/ or theories/Combinatorics/ file
> following docs/process/porting-workflow.md: header docstring naming
> the UniMath module and author, _CoqProject line, ledger row with
> upstream line count, Quince line count, and port kind. At least five
> of the six have no Admitted; any stuck port keeps the TODO: stuck
> marker and a docs/process/backlog.md line naming what was tried. Also
> replace the six "not measured" upstream line counts in the existing
> UniMath ledger rows with real numbers. make clean && make verify
> exits 0, and everything is committed on main and pushed to origin.
> Stop after 60 turns if not met.

Previous goal (met 2026-10-16): `make verify` exits 0 on a clean
checkout with all 41 ported files compiling under -noinit
-indices-matter, no Admitted, no standards violations, docs linked from
AGENTS.md and README.md, committed on main and pushed.
