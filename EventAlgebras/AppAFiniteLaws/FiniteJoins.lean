import EventAlgebras.Ch03EventAlgebras.Properties

/-!
# Finite joins (Appendix A, "Finite Joins and Meets")

Finite joins `⋁_{x ∈ X}` are Mathlib's `Finset.sup`.
-/

namespace EventAlgebras

/-- (F*) (`ax:reorderjoin`) for a product of index sets: two joins equal one join over pairs. -/
lemma reorderjoin {α X Y : Type*} [SemilatticeSup α] [OrderBot α]
    (sX : Finset X) (sY : Finset Y) (f : X → Y → α) :
    (sX ×ˢ sY).sup (fun p => f p.1 p.2) = sX.sup (fun x => sY.sup (f x)) := by
  rw [Finset.sup_product_left]

/-- (SJ*) (`lem:indexdist`), direction `≤`. -/
lemma indexdist_le {α X : Type*} [SemilatticeSup α] [OrderBot α]
    (s : Finset X) (A B : X → α) :
    s.sup (fun x => A x ⊔ B x) ≤ s.sup A ⊔ s.sup B := by
  apply Finset.sup_le
  intro x hx
  exact sup_le_sup (Finset.le_sup hx) (Finset.le_sup hx)

/-- (E4') (`ax:finiteevent4`, `lem:finiteevent`): `(⋁_x A x) ∖ b = ⋁_x (A x ∖ b)`. -/
lemma finiteevent4 {α X : Type*} [DualHeytingAlgebra α]
    (s : Finset X) (f : X → α) (b : α) :
    s.sup f \ b = s.sup (fun x => f x \ b) := by
  refine s.cons_induction ?_ ?_
  · simp [botwo]
  · intro a s' _ ih
    rw [Finset.sup_cons, Finset.sup_cons, DualHeytingAlgebra.E4, ih]

end EventAlgebras
