import EventAlgebras.Ch03EventAlgebras.Parameters
import EventAlgebras.AppAFiniteLaws.FiniteJoins

/-!
# Authentication from unforgeability (Chapter 6)
-/

namespace EventAlgebras

variable {α X Y : Type*} [DualHeytingAlgebra α]

/-- `lem:abstractautfromunforg`, with the right-hand side in the order of the original proof. -/
lemma abstractautfromunforg_aux (sX : Finset X) (sY : Finset Y) (E F : X → α)
    (G H : X → Y → α) :
    sX.sup (fun x => E x \ F x) ≤
      sX.sup (fun x => E x \ sY.sup (G x)) ⊔
      (sX ×ˢ sY).sup (fun p => G p.1 p.2 \ sY.sup (H p.1)) ⊔
      (sX ×ˢ sY).sup (fun p => H p.1 p.2 \ F p.1) := by
  -- first proof block
  have h1 : sX.sup (fun x => E x \ F x) ≤
      sX.sup (fun x => E x \ sY.sup (G x)) ⊔ sX.sup (fun x => sY.sup (G x) \ F x) :=
    calc
      sX.sup (fun x => E x \ F x)
          ≤ sX.sup (fun x => E x \ sY.sup (G x) ⊔ (sY.sup (G x) \ F x)) := by
        apply Finset.sup_mono_fun
        intro x _
        exact cd2 (E x) (F x) (sY.sup (G x))
      _ ≤ sX.sup (fun x => E x \ sY.sup (G x)) ⊔ sX.sup (fun x => sY.sup (G x) \ F x) :=
        indexdist_le _ _ _
  have h1a : sX.sup (fun x => sY.sup (G x) \ F x) =
      (sX ×ˢ sY).sup (fun p => G p.1 p.2 \ F p.1) :=
    calc
      sX.sup (fun x => sY.sup (G x) \ F x)
          = sX.sup (fun x => sY.sup (fun y => G x y \ F x)) := by
        apply Finset.sup_congr rfl
        intro x _
        exact finiteevent4 sY (G x) (F x)
      _ = (sX ×ˢ sY).sup (fun p => G p.1 p.2 \ F p.1) := by rw [← reorderjoin]
  rw [h1a] at h1
  -- second proof block
  have h2 : (sX ×ˢ sY).sup (fun p => G p.1 p.2 \ F p.1) ≤
      (sX ×ˢ sY).sup (fun p => G p.1 p.2 \ sY.sup (H p.1)) ⊔
      (sX ×ˢ sY).sup (fun p => sY.sup (H p.1) \ F p.1) :=
    calc
      (sX ×ˢ sY).sup (fun p => G p.1 p.2 \ F p.1)
          ≤ (sX ×ˢ sY).sup
              (fun p => G p.1 p.2 \ sY.sup (H p.1) ⊔ sY.sup (H p.1) \ F p.1) := by
        apply Finset.sup_mono_fun
        intro p _
        exact cd2 (G p.1 p.2) (F p.1) (sY.sup (H p.1))
      _ ≤ (sX ×ˢ sY).sup (fun p => G p.1 p.2 \ sY.sup (H p.1)) ⊔
          (sX ×ˢ sY).sup (fun p => sY.sup (H p.1) \ F p.1) :=
        indexdist_le _ _ _
  -- the join over pairs of a term not depending on the second component
  have h2a : (sX ×ˢ sY).sup (fun p => sY.sup (H p.1) \ F p.1) ≤
      (sX ×ˢ sY).sup (fun p => H p.1 p.2 \ F p.1) :=
    calc
      (sX ×ˢ sY).sup (fun p => sY.sup (H p.1) \ F p.1)
          ≤ sX.sup (fun x => sY.sup (H x) \ F x) := by
        apply Finset.sup_le
        intro p hp
        exact Finset.le_sup (f := fun x => sY.sup (H x) \ F x) (Finset.mem_product.mp hp).1
      _ = sX.sup (fun x => sY.sup (fun y => H x y \ F x)) := by
        apply Finset.sup_congr rfl
        intro x _
        exact finiteevent4 sY (H x) (F x)
      _ = (sX ×ˢ sY).sup (fun p => H p.1 p.2 \ F p.1) := by rw [← reorderjoin]
  -- combine the two proof blocks
  have h3 : (sX ×ˢ sY).sup (fun p => G p.1 p.2 \ F p.1) ≤
      (sX ×ˢ sY).sup (fun p => G p.1 p.2 \ sY.sup (H p.1)) ⊔
      (sX ×ˢ sY).sup (fun p => H p.1 p.2 \ F p.1) :=
    le_trans h2 (sup_le_sup_left h2a _)
  rw [sup_assoc]
  exact le_trans h1 (sup_le_sup_left h3 _)

/-- `lem:abstractautfromunforg`:
`nPre_X(E,F) ≤ pnPre_{X,Y}(G,H) ⊔ ⋁_{x,y} (H x y ∖ F x) ⊔ ⋁_x (E x ∖ ⋁_{y'} G x y')`.
Proved for dual Heyting algebras, hence in particular for event algebras. -/
lemma abstractautfromunforg (sX : Finset X) (sY : Finset Y) (E F : X → α)
    (G H : X → Y → α) :
    nPre sX E F ≤
      pnPre sX sY G H ⊔
      (sX ×ˢ sY).sup (fun p => H p.1 p.2 \ F p.1) ⊔
      sX.sup (fun x => E x \ sY.sup (G x)) := by
  unfold nPre pnPre
  refine le_trans (abstractautfromunforg_aux sX sY E F G H) (le_of_eq ?_)
  ac_rfl

end EventAlgebras
