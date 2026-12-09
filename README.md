# Event Algebras in Lean

Lean 4 / [mathlib](https://github.com/leanprover-community/mathlib4) formalization accompanying the doctoral thesis
*Event Algebras* (Konstantin Gegier, ETH Zurich).

## Structure

One folder per thesis chapter, below `EventAlgebras/`:

| Folder | Thesis |
|---|---|
| `Ch02Preliminaries` | Chapter 2, Preliminaries |
| `Ch03EventAlgebras` | Chapter 3, Event Algebras |
| `Ch04Reasoning` | Chapter 4, Event-Based Reasoning |
| `Ch05Liveness` | Chapter 5, (Bounded) Liveness |
| `Ch06Unforgeability` | Chapter 6, Unforgeability |
| `Ch07Byzantine` | Chapter 7, Byzantine Protocols |
| `AppAFiniteLaws` | Appendix A, Finite Joins and Meets |
| `AppBDerivedLaws` | Appendix B, Laws for the Derived Operations |

Each folder has a chapter file next to it (e.g. `EventAlgebras/Ch05Liveness.lean`) that imports the folder's files,
and `EventAlgebras.lean` imports all chapter files.
