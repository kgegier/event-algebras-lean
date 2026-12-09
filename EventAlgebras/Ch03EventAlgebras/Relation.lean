import EventAlgebras.Ch03EventAlgebras.Properties

/-!
# Relation to Mathlib's co-Heyting algebras (Chapters 2 and 3)

The thesis defines dual Heyting algebras by residuation (`def:dualHeyting`) and uses the
equivalent form (E1)–(E4). Mathlib calls them `CoheytingAlgebra`. The two constructions below
show that both notions agree.
-/

namespace EventAlgebras

/-- Every Mathlib `CoheytingAlgebra` satisfies (E1)–(E4). -/
def CoheytingAlgebra.toDualHeyting {γ : Type*} [CoheytingAlgebra γ] : DualHeytingAlgebra γ where
  E1 _ := sdiff_self
  E2 _ _ := (sup_of_le_right sdiff_le).symm
  E3 a b := by rw [sdiff_sup_self]
  E4 _ _ _ := sup_sdiff

/-- Every lattice satisfying (E1)–(E4) is a Mathlib `CoheytingAlgebra`, via `lem:univprop`. -/
def DualHeytingAlgebra.toCoheyting {γ : Type*} [DualHeytingAlgebra γ] : CoheytingAlgebra γ :=
  CoheytingAlgebra.ofSDiff (· \ ·) (fun a b c => (univprop a b c).symm)

end EventAlgebras
