import EventAlgebras.Ch03EventAlgebras.Parameters
import EventAlgebras.AppAFiniteLaws.FiniteJoins

/-!
# Universal event inequalities (Chapter 4, Section "Universal Event Inequalities")
-/

namespace EventAlgebras

/-- `lem:transaut`: `nPre_X(E,G) ≤ nPre_X(E,F) ⊔ nPre_X(F,G)`.
Proved for dual Heyting algebras, hence in particular for event algebras. -/
lemma transaut {α X : Type*} [DualHeytingAlgebra α] (s : Finset X) (E F G : X → α) :
    nPre s E G ≤ nPre s E F ⊔ nPre s F G := by
  unfold nPre
  calc
    s.sup (fun x => E x \ G x) ≤ s.sup (fun x => E x \ F x ⊔ (F x \ G x)) := by
      apply Finset.sup_mono_fun
      intro x _
      exact cd2 (E x) (G x) (F x)
    _ ≤ s.sup (fun x => E x \ F x) ⊔ s.sup (fun x => F x \ G x) := indexdist_le _ _ _

end EventAlgebras
