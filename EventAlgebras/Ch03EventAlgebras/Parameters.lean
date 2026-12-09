import EventAlgebras.Ch02Preliminaries.DualHeyting

/-!
# Parameterized events (Chapter 3, Section "Parameterized Events")

Finite joins `⋁_{x ∈ X}` are Mathlib's `Finset.sup`.
-/

namespace EventAlgebras

variable {α X Y : Type*} [DualHeytingAlgebra α]

/-- `eq:abstractAutF`: `nPre_X(E,F) = ⋁_x (E x ∖ F x)`. -/
def nPre (s : Finset X) (E F : X → α) : α :=
  s.sup fun x => E x \ F x

/-- `eq:abstractForg`: `pnPre_{X,Y}(E,F) = ⋁_{x,y} (E x y ∖ ⋁_{y'} F x y')`. -/
def pnPre (sX : Finset X) (sY : Finset Y) (E F : X → Y → α) : α :=
  (sX ×ˢ sY).sup fun p => E p.1 p.2 \ sY.sup (F p.1)

end EventAlgebras
