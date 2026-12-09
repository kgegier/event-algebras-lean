import Mathlib.Order.Heyting.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Data.Finset.Lattice.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NthRewrite

/-!
# Dual Heyting algebras (Chapter 2)

Thesis: `def:dualHeyting` and the remark after it. The thesis defines dual Heyting algebras
by residuation (`a ∖ b ≤ c ↔ a ≤ b ⊔ c`) and notes that, equivalently, they are the bounded
lattices with an operation `∖` satisfying axioms (E1)–(E4) of `def:eventalgebra`.
We use the axiomatic form, as in the proofs of the thesis.
The equivalence with Mathlib's `CoheytingAlgebra` is shown in
`EventAlgebras/Ch03EventAlgebras/Relation.lean`.
-/

namespace EventAlgebras

/-- A bounded lattice with an operation `\` ("without") satisfying (E1)–(E4). -/
class DualHeytingAlgebra (α : Type*) extends Lattice α, BoundedOrder α, SDiff α where
  E1 (a : α) : a \ a = ⊥
  E2 (a b : α) : a = (a \ b) ⊔ a
  E3 (a b : α) : a ⊔ b = (a \ b) ⊔ b
  E4 (a b c : α) : (a ⊔ b) \ c = (a \ c) ⊔ (b \ c)

end EventAlgebras
