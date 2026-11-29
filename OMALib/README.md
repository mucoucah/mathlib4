# OMALib (local / fork use only)

Harvested reusable Lean lemmas from merged Left to Solve proofs, landed here on
`mucoucah/mathlib4` branch `oma-lemmas` for our local library use.

**Do not open an upstream Mathlib PR from this tree until Thiago decides.**
His words, 29 Nov 2026 11:11 AM CT: "just use for our mathlib fork and local
usage. we will decide if we PR anythig later, probably after they merge our
existing PR." The existing upstream Mathlib PR is #46604 (Sauer–Spencer). That
freeze still stands.

These files target the contest toolchain (Lean 4.33.1, the formal-conjectures
pinned Mathlib). They have not been ported to this worktree's Mathlib revision
and are not wired into `Mathlib.lean`. Official `lemmas/check.sh` on the contest
checker was still pending when they were copied (the box Lean slot was in use
by the live relay). Status in `lemmas/MATCH.json` is `extracted_unchecked`
until that check passes.

Each file has a `CREDIT:` header with the original contestant handle and PR
URL. Do not drop those headers.

Source of truth on the box: `/workspace/left-to-solve/lemmas/src/`.
Only Mathlib-only packs are copied here; packs that `import FormalConjectures`
stay in the local lemmas library.
