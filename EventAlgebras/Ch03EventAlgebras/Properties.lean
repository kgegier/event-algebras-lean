import EventAlgebras.Ch03EventAlgebras.Definition

/-!
# Properties of event algebras (Chapter 3, Section "Properties")

Lean names follow the thesis labels (`lem:woord` ↦ `woord`, tag (W1) ↦ `W1`, …).
Results that only need (E1)–(E4) are stated for `DualHeytingAlgebra`, which is more
general than the thesis statement for event algebras.
-/

namespace EventAlgebras

section DualHeyting

variable {α : Type*} [DualHeytingAlgebra α]

/-- `lem:woord`: `a ∖ b ≤ a`. -/
lemma woord (a b : α) : a \ b ≤ a := by
  rw [← sup_eq_left, sup_comm]
  rw [← DualHeytingAlgebra.E2 a b]

/-- `lem:mon1`: if `a ≤ b` then `a ∖ c ≤ b ∖ c`. -/
lemma mon1 (a b c : α) (h : a ≤ b) : a \ c ≤ b \ c := by
  rw [← sup_eq_left, ← DualHeytingAlgebra.E4]
  rw [sup_eq_left.mpr h]

/-- `lem:univprop`: `a ≤ b ⊔ c ↔ a ∖ b ≤ c`. -/
lemma univprop (a b c : α) : a ≤ b ⊔ c ↔ a \ b ≤ c := by
  constructor
  · intro h1a
    apply mon1 a (b ⊔ c) b at h1a
    calc
      a \ b ≤ (b ⊔ c) \ b := by exact h1a
          _ = (b \ b) ⊔ (c \ b) := by rw [DualHeytingAlgebra.E4]
          _ = ⊥ ⊔ (c \ b) := by rw [DualHeytingAlgebra.E1]
          _ = c \ b := by rw [bot_sup_eq]
          _ ≤ c := by apply woord
  · intro h2a
    apply sup_eq_left.mpr at h2a
    have h2 : c ⊔ a \ b ⊔ b = c ⊔ b := by rw [h2a]
    rw [sup_assoc, ← DualHeytingAlgebra.E3, ← sup_assoc] at h2
    nth_rw 2 [sup_comm] at h2
    rw [sup_assoc, sup_comm] at h2
    nth_rw 2 [sup_comm] at h2
    nth_rw 3 [sup_comm] at h2
    exact sup_eq_left.mp h2

/-- `lem:mon2`: if `a ≤ b` then `c ∖ b ≤ c ∖ a`. -/
lemma mon2 (a b c : α) (h : a ≤ b) : c \ b ≤ c \ a := by
  have h1 : c ≤ b ⊔ (c \ a) :=
    calc
      c ≤ c ⊔ a := by apply le_sup_left
      _ ≤ (c \ a) ⊔ a := by rw [DualHeytingAlgebra.E3]
      _ ≤ (c \ a) ⊔ b := by apply sup_le_sup_left h
      _ = b ⊔ (c \ a) := by rw [sup_comm]
  exact (univprop c b (c \ a)).mp h1

/-- `lem:distributive`, nontrivial direction (the other one is `sup_inf_le`). -/
lemma distributive_le (a b c : α) : (a ⊔ b) ⊓ (a ⊔ c) ≤ a ⊔ b ⊓ c := by
  have h1 : ((a ⊔ b) ⊓ (a ⊔ c)) \ a ≤ b :=
    (univprop ((a ⊔ b) ⊓ (a ⊔ c)) a b).mp inf_le_left
  have h2 : ((a ⊔ b) ⊓ (a ⊔ c)) \ a ≤ c :=
    (univprop ((a ⊔ b) ⊓ (a ⊔ c)) a c).mp inf_le_right
  exact (univprop ((a ⊔ b) ⊓ (a ⊔ c)) a (b ⊓ c)).mpr (le_inf h1 h2)

/-- `lem:distributive`: every event algebra (indeed every dual Heyting algebra) is a
distributive lattice. -/
instance DualHeytingAlgebra.toDistribLattice : DistribLattice α :=
  { (inferInstance : Lattice α) with
    le_sup_inf := distributive_le }

/-- `lem:cd`: `a = (a ⊓ b) ⊔ (a ∖ b)`. -/
lemma cd (a b : α) : a = (a ⊓ b) ⊔ (a \ b) :=
  calc
    a = a ⊓ (a ⊔ b) := by rw [inf_sup_self]
    _ = a ⊓ (a \ b ⊔ b) := by rw [DualHeytingAlgebra.E3]
    _ = (a \ b ⊔ a) ⊓ (a \ b ⊔ b) := by rw [← DualHeytingAlgebra.E2]
    _ = (a ⊓ b) ⊔ (a \ b) := by rw [← sup_inf_left, sup_comm]

/-- `lem:curry`: `a ∖ (b ⊔ c) = (a ∖ b) ∖ c`. -/
lemma curry (a b c : α) : a \ (b ⊔ c) = (a \ b) \ c := by
  have h1 : a \ (b ⊔ c) ≤ (a \ b) \ c := by
    have h1a : a ≤ (b ⊔ c) ⊔ (a \ b) \ c :=
      calc
        a ≤ a ⊔ b := by apply le_sup_left
        _ = (a \ b) ⊔ b := by rw [DualHeytingAlgebra.E3]
        _ ≤ (a \ b) ⊔ b ⊔ c := by apply le_sup_left
        _ ≤ (b ⊔ c) ⊔ (a \ b) \ c := by
          rw [sup_assoc, sup_comm b c, ← sup_assoc, DualHeytingAlgebra.E3 (a \ b) c,
            sup_assoc, sup_comm]
    exact (univprop a (b ⊔ c) ((a \ b) \ c)).mp h1a
  have h2 : (a \ b) \ c ≤ a \ (b ⊔ c) := by
    have h2a : a ≤ b ⊔ (c ⊔ (a \ (b ⊔ c))) :=
      calc
        a ≤ a ⊔ (b ⊔ c) := by apply le_sup_left
        _ = (a \ (b ⊔ c)) ⊔ (b ⊔ c) := by rw [DualHeytingAlgebra.E3]
        _ = b ⊔ (c ⊔ (a \ (b ⊔ c))) := by rw [sup_comm, ← sup_assoc]
    apply (univprop a b _).mp at h2a
    exact (univprop (a \ b) c _).mp h2a
  exact le_antisymm h1 h2

/-- (W1) (`lem:event6`): `a ∖ (b ⊓ c) = (a ∖ b) ⊔ (a ∖ c)`. -/
lemma W1 (a b c : α) : a \ (b ⊓ c) = (a \ b) ⊔ (a \ c) := by
  have h1 : (a \ b) ⊔ (a \ c) ≤ a \ (b ⊓ c) :=
    calc
      (a \ b) ⊔ (a \ c) ≤ (a \ (b ⊓ c)) ⊔ (a \ c) :=
        sup_le_sup_right (mon2 (b ⊓ c) b a inf_le_left) _
      _ ≤ (a \ (b ⊓ c)) ⊔ (a \ (b ⊓ c)) :=
        sup_le_sup_left (mon2 (b ⊓ c) c a inf_le_right) _
      _ = a \ (b ⊓ c) := by rw [sup_idem]
  have h2 : a \ (b ⊓ c) ≤ (a \ b) ⊔ (a \ c) := by
    have h2a : a ≤ (b ⊓ c) ⊔ ((a \ b) ⊔ (a \ c)) :=
      calc
        a = a ⊓ a := by rw [inf_idem]
        _ ≤ (a ⊔ b) ⊓ (a ⊔ c) := inf_le_inf le_sup_left le_sup_left
        _ = (a \ b ⊔ b) ⊓ (a \ c ⊔ c) := by
          rw [← DualHeytingAlgebra.E3, ← DualHeytingAlgebra.E3]
        _ = (a \ b ⊓ (a \ c ⊔ c)) ⊔ (b ⊓ (a \ c ⊔ c)) := by rw [inf_sup_right]
        _ ≤ a \ b ⊔ (b ⊓ (a \ c ⊔ c)) := sup_le_sup_right inf_le_left _
        _ = a \ b ⊔ ((b ⊓ a \ c) ⊔ (b ⊓ c)) := by rw [inf_sup_left]
        _ ≤ a \ b ⊔ (a \ c ⊔ (b ⊓ c)) :=
          sup_le_sup_left (sup_le_sup_right inf_le_right (b ⊓ c)) _
        _ ≤ (b ⊓ c) ⊔ ((a \ b) ⊔ (a \ c)) := by rw [← sup_assoc, sup_comm]
    exact (univprop a (b ⊓ c) _).mp h2a
  exact le_antisymm h2 h1

/-- `lem:wobot`: `a ∖ b = ⊥ ↔ a ≤ b`. -/
lemma wobot (a b : α) : a \ b = ⊥ ↔ a ≤ b :=
  calc
    a \ b = ⊥ ↔ a \ b ≤ ⊥ := le_bot_iff.symm
    _ ↔ a ≤ b ⊔ ⊥ := (univprop a b ⊥).symm
    _ ↔ a ≤ b := by rw [sup_bot_eq]

/-- `cor:cd1`: `a ∖ b ≤ ((a ⊓ c) ∖ b) ⊔ (a ∖ c)`. -/
lemma cd1 (a b c : α) : a \ b ≤ (a ⊓ c) \ b ⊔ a \ c :=
  calc
    a \ b = (a ⊓ c ⊔ (a \ c)) \ b := by nth_rw 1 [cd a c]
    _ = (a ⊓ c) \ b ⊔ (a \ c) \ b := by rw [DualHeytingAlgebra.E4]
    _ ≤ (a ⊓ c) \ b ⊔ (a \ c) := sup_le_sup_left (woord (a \ c) b) _

/-- `cor:cd2`: `a ∖ b ≤ (a ∖ c) ⊔ (c ∖ b)`. -/
lemma cd2 (a b c : α) : a \ b ≤ a \ c ⊔ c \ b :=
  calc
    a \ b ≤ (a ⊓ c) \ b ⊔ a \ c := cd1 a b c
    _ ≤ c \ b ⊔ a \ c := sup_le_sup_right (mon1 (a ⊓ c) c b inf_le_right) _
    _ = a \ c ⊔ c \ b := by rw [sup_comm]

/-- `lem:botwo`: `⊥ ∖ a = ⊥`. -/
lemma botwo (a : α) : ⊥ \ a = ⊥ := by
  apply le_bot_iff.mp
  apply (univprop ⊥ a ⊥).mp
  rw [sup_bot_eq]
  apply bot_le

/-- `lem:doublewobot`: a dual Heyting algebra satisfying (W2) or (W3) satisfies (E5). -/
lemma doublewobot
    (hyp : (∀ a b c : α, (a ⊓ b) \ c = (a \ c) ⊓ (b \ c)) ∨
      (∀ a b c : α, a \ (b ⊔ c) = (a \ b) ⊓ (a \ c))) :
    ∀ a b : α, a \ b ⊓ (b \ a) = ⊥ := by
  intro a b
  rcases hyp with hypl | hypr
  · calc
      a \ b ⊓ (b \ a) = (⊥ ⊔ a \ b) ⊓ (⊥ ⊔ b \ a) := by rw [bot_sup_eq, bot_sup_eq]
      _ = (a \ a ⊔ a \ b) ⊓ (⊥ ⊔ b \ a) := by rw [DualHeytingAlgebra.E1]
      _ = (a \ a ⊔ a \ b) ⊓ (b \ b ⊔ b \ a) := by rw [← DualHeytingAlgebra.E1]
      _ = (a \ (a ⊓ b)) ⊓ (b \ (b ⊓ a)) := by rw [W1, W1]
      _ = (a \ (a ⊓ b)) ⊓ (b \ (a ⊓ b)) := by rw [inf_comm b a]
      _ = (a ⊓ b) \ (a ⊓ b) := by rw [hypl]
      _ = ⊥ := by rw [DualHeytingAlgebra.E1]
  · calc
      a \ b ⊓ (b \ a) = (⊥ ⊔ a \ b) ⊓ (⊥ ⊔ b \ a) := by rw [bot_sup_eq, bot_sup_eq]
      _ = (b \ b ⊔ a \ b) ⊓ (⊥ ⊔ b \ a) := by nth_rw 1 [← DualHeytingAlgebra.E1]
      _ = (b \ b ⊔ a \ b) ⊓ (a \ a ⊔ b \ a) := by nth_rw 1 [← DualHeytingAlgebra.E1]
      _ = ((b ⊔ a) \ b) ⊓ ((a ⊔ b) \ a) := by
        rw [DualHeytingAlgebra.E4, DualHeytingAlgebra.E4]
      _ = ((b ⊔ a) \ b) ⊓ ((b ⊔ a) \ a) := by rw [sup_comm a b]
      _ = (b ⊔ a) \ (b ⊔ a) := by rw [hypr]
      _ = ⊥ := by rw [DualHeytingAlgebra.E1]

/-- `lem:doublewobot` as a construction: (W2) or (W3) turns a dual Heyting algebra into an
event algebra. -/
def EventAlgebra.ofW2OrW3
    (hyp : (∀ a b c : α, (a ⊓ b) \ c = (a \ c) ⊓ (b \ c)) ∨
      (∀ a b c : α, a \ (b ⊔ c) = (a \ b) ⊓ (a \ c))) :
    EventAlgebra α :=
  { (‹_› : DualHeytingAlgebra α) with E5 := doublewobot hyp }

end DualHeyting

section Event

variable {β : Type*} [EventAlgebra β]

/-- (W2) (`lem:event5`): `(a ⊓ b) ∖ c = (a ∖ c) ⊓ (b ∖ c)`. Needs (E5). -/
lemma W2 (a b c : β) : (a ⊓ b) \ c = a \ c ⊓ b \ c := by
  have h1 : a \ c ⊓ b \ c ≤ (a ⊓ b) \ c :=
    calc
      a \ c ⊓ b \ c = ((a ⊓ b) ⊔ (a \ b)) \ c ⊓ b \ c := by nth_rw 1 [cd a b]
      _ = ((a ⊓ b) ⊔ (a \ b)) \ c ⊓ ((b ⊓ a) ⊔ (b \ a)) \ c := by nth_rw 3 [cd b a]
      _ = ((a ⊓ b) \ c ⊔ (a \ b) \ c) ⊓ ((b ⊓ a) ⊔ (b \ a)) \ c := by
        rw [DualHeytingAlgebra.E4]
      _ = ((a ⊓ b) \ c ⊔ (a \ b) \ c) ⊓ ((b ⊓ a) \ c ⊔ (b \ a) \ c) := by
        rw [DualHeytingAlgebra.E4]
      _ = (a ⊓ b) \ c ⊔ ((a \ b) \ c ⊓ (b \ a) \ c) := by rw [inf_comm a b, sup_inf_left]
      _ ≤ (a ⊓ b) \ c ⊔ ((a \ b) ⊓ (b \ a) \ c) :=
        sup_le_sup_left (inf_le_inf_right _ (woord (a \ b) c)) _
      _ ≤ (a ⊓ b) \ c ⊔ ((a \ b) ⊓ (b \ a)) :=
        sup_le_sup_left (inf_le_inf_left _ (woord (b \ a) c)) _
      _ = (a ⊓ b) \ c ⊔ ⊥ := by rw [EventAlgebra.E5]
      _ = (a ⊓ b) \ c := by rw [sup_bot_eq]
  have h2 : (a ⊓ b) \ c ≤ a \ c ⊓ b \ c :=
    calc
      (a ⊓ b) \ c = (a ⊓ b) \ c ⊓ (a ⊓ b) \ c := by rw [inf_idem]
      _ ≤ a \ c ⊓ (a ⊓ b) \ c := inf_le_inf_right _ (mon1 (a ⊓ b) a c inf_le_left)
      _ ≤ a \ c ⊓ b \ c := inf_le_inf_left _ (mon1 (a ⊓ b) b c inf_le_right)
  exact le_antisymm h2 h1

/-- (W3) (`lem:event7`): `a ∖ (b ⊔ c) = (a ∖ b) ⊓ (a ∖ c)`. Needs (E5). -/
lemma W3 (a b c : β) : a \ (b ⊔ c) = a \ b ⊓ a \ c := by
  have h1 : a \ b ⊓ a \ c ≤ a \ (b ⊔ c) :=
    calc
      a \ b ⊓ a \ c ≤ (a ⊔ c) \ b ⊓ a \ c :=
        inf_le_inf_right _ (mon1 a (a ⊔ c) b le_sup_left)
      _ ≤ (a ⊔ c) \ b ⊓ (a ⊔ b) \ c := inf_le_inf_left _ (mon1 a (a ⊔ b) c le_sup_left)
      _ = (a \ c ⊔ c) \ b ⊓ (a \ b ⊔ b) \ c := by
        rw [DualHeytingAlgebra.E3 a c, DualHeytingAlgebra.E3 a b]
      _ = ((a \ c) \ b ⊔ c \ b) ⊓ ((a \ b) \ c ⊔ b \ c) := by
        rw [DualHeytingAlgebra.E4, DualHeytingAlgebra.E4]
      _ = (a \ (c ⊔ b) ⊔ c \ b) ⊓ (a \ (b ⊔ c) ⊔ b \ c) := by rw [curry, curry]
      _ = a \ (c ⊔ b) ⊔ (c \ b ⊓ b \ c) := by rw [sup_comm b c, sup_inf_left]
      _ = a \ (c ⊔ b) ⊔ ⊥ := by rw [EventAlgebra.E5]
      _ = a \ (b ⊔ c) := by rw [sup_bot_eq, sup_comm]
  have h2 : a \ (b ⊔ c) ≤ a \ b ⊓ a \ c :=
    calc
      a \ (b ⊔ c) = a \ (b ⊔ c) ⊓ a \ (b ⊔ c) := by rw [inf_idem]
      _ ≤ a \ b ⊓ a \ (b ⊔ c) := inf_le_inf_right _ (mon2 b (b ⊔ c) a le_sup_left)
      _ ≤ a \ b ⊓ a \ c := inf_le_inf_left _ (mon2 c (b ⊔ c) a le_sup_right)
  exact le_antisymm h2 h1

end Event

end EventAlgebras
