import EventAlgebras.Ch03EventAlgebras.Definition

/-!
# Examples of event algebras (Chapter 3, Section "Examples")
-/

namespace EventAlgebras

/-- `lem:booleanareevent`: every Boolean algebra is an event algebra with `a ∖ b := a ⊓ bᶜ`
(Mathlib's `\` on a Boolean algebra is this operation, see `sdiff_eq`). -/
def booleanareevent {γ : Type*} [BooleanAlgebra γ] : EventAlgebra γ where
  E1 a :=
    calc
      a \ a = a ⊓ aᶜ := by rw [sdiff_eq]
      _ = ⊥ := by rw [inf_compl_eq_bot]
  E2 a b :=
    calc
      a = a ⊓ (a ⊔ bᶜ) := by rw [inf_sup_self]
      _ = (a ⊔ a) ⊓ (a ⊔ bᶜ) := by rw [sup_idem]
      _ = a ⊔ (a ⊓ bᶜ) := by rw [sup_inf_left]
      _ = (a \ b) ⊔ a := by rw [sdiff_eq, sup_comm]
  E3 a b :=
    calc
      a ⊔ b = (a ⊔ b) ⊓ ⊤ := by rw [inf_top_eq]
      _ = (a ⊔ b) ⊓ (bᶜ ⊔ b) := by rw [compl_sup_eq_top]
      _ = (a ⊓ bᶜ) ⊔ b := by rw [sup_inf_right]
      _ = (a \ b) ⊔ b := by rw [sdiff_eq]
  E4 a b c :=
    calc
      (a ⊔ b) \ c = (a ⊔ b) ⊓ cᶜ := by rw [sdiff_eq]
      _ = (a ⊓ cᶜ) ⊔ (b ⊓ cᶜ) := by rw [inf_sup_right]
      _ = (a \ c) ⊔ (b \ c) := by rw [sdiff_eq, sdiff_eq]
  E5 a b :=
    calc
      (a \ b) ⊓ (b \ a) = (a ⊓ bᶜ) ⊓ (b ⊓ aᶜ) := by rw [sdiff_eq, sdiff_eq]
      _ = a ⊓ (bᶜ ⊓ b) ⊓ aᶜ := by rw [inf_assoc, inf_assoc, inf_assoc]
      _ = a ⊓ ⊥ ⊓ aᶜ := by rw [inf_comm bᶜ b, inf_compl_eq_bot]
      _ = ⊥ := by rw [inf_bot_eq, bot_inf_eq]

end EventAlgebras
