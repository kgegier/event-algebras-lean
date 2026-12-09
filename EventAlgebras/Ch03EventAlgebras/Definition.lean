import EventAlgebras.Ch02Preliminaries.DualHeyting

/-!
# Event algebras (Chapter 3, `def:eventalgebra`)
-/

namespace EventAlgebras

/-- `def:eventalgebra`: an event algebra is a dual Heyting algebra satisfying (E5). -/
class EventAlgebra (α : Type*) extends DualHeytingAlgebra α where
  E5 (a b : α) : (a \ b) ⊓ (b \ a) = ⊥

end EventAlgebras
