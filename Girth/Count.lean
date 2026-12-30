module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Counting independent choices in a finite product space. -/

@[expose] public section

namespace Girth

open Finset

noncomputable section
open scoped Classical

variable {α β ι : Type}

def event (Ω : Finset α) (p : α → Prop) := Ω.filter p

@[simp] lemma mem_event {Ω : Finset α} {p : α → Prop} {x : α} :
    x ∈ event Ω p ↔ x ∈ Ω ∧ p x := mem_filter

lemma union_bound {Ω : Finset α} {p : α → Prop} (I : Finset ι) (E : ι → α → Prop)
    {b : ι → ℝ} (cover : ∀ x ∈ Ω, p x → ∃ i ∈ I, E i x)
    (hb : ∀ i ∈ I, (#(event Ω (E i)) : ℝ) ≤ b i) :
    (#(event Ω p) : ℝ) ≤ ∑ i ∈ I, b i := by
  have sub : event Ω p ⊆ I.biUnion (fun i => event Ω (E i)) := by
    intro x hx
    obtain ⟨hx, hp⟩ := mem_event.mp hx
    obtain ⟨i, hi, h⟩ := cover x hx hp
    exact mem_biUnion.mpr ⟨i, hi, mem_event.mpr ⟨hx, h⟩⟩
  have hl := (card_le_card sub).trans card_biUnion_le
  exact (show (#(event Ω p) : ℝ) ≤ ∑ i ∈ I, (#(event Ω (E i)) : ℝ) by
    exact_mod_cast hl).trans (sum_le_sum hb)

lemma uniform_bound {Ω : Finset α} {p : α → Prop} (I : Finset ι) (E : ι → α → Prop)
    {b : ℝ} (cover : ∀ x ∈ Ω, p x → ∃ i ∈ I, E i x)
    (hb : ∀ i ∈ I, (#(event Ω (E i)) : ℝ) ≤ b) :
    (#(event Ω p) : ℝ) ≤ #I * b := by
  simpa using union_bound I E (b := fun _ => b) cover hb

lemma avoid_two {Ω : Finset α} (hne : Ω.Nonempty) {p q : α → Prop}
    (hp : (#(event Ω p) : ℝ) ≤ #Ω / 4) (hq : (#(event Ω q) : ℝ) ≤ #Ω / 4) :
    ∃ x ∈ Ω, ¬p x ∧ ¬q x := by
  by_contra! h
  have sub : Ω ⊆ event Ω p ∪ event Ω q := by
    intro x hx
    by_cases h1 : p x
    · exact mem_union_left _ (mem_event.mpr ⟨hx, h1⟩)
    · exact mem_union_right _ (mem_event.mpr ⟨hx, h x hx h1⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  have hp0 : (0 : ℝ) < #Ω := by exact_mod_cast card_pos.mpr hne
  have hc' : (#Ω : ℝ) ≤ #(event Ω p) + (#(event Ω q) : ℝ) := by exact_mod_cast hc
  linarith

lemma box_bound [Fintype ι] [DecidableEq ι] (B : ι → Finset β) {p : (ι → β) → Prop}
    (D : Finset ι) (T : ι → Finset β) {r : ℝ}
    (force : ∀ w ∈ Fintype.piFinset B, p w → ∀ i ∈ D, w i ∈ T i)
    (prop : ∀ i ∈ D, (#(T i) : ℝ) ≤ r * #(B i)) :
    (#(event (Fintype.piFinset B) p) : ℝ) ≤ r ^ #D * #(Fintype.piFinset B) := by
  let F := fun i => if i ∈ D then T i else B i
  have sub : event (Fintype.piFinset B) p ⊆ Fintype.piFinset F := by
    intro w h
    obtain ⟨hw, hp⟩ := mem_event.mp h
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i ∈ D
    · simpa [F, hi] using force w hw hp i hi
    · simpa [F, hi] using Fintype.mem_piFinset.mp hw i
  calc
    _ ≤ (#(Fintype.piFinset F) : ℝ) := by exact_mod_cast card_le_card sub
    _ = ∏ i, (#(F i) : ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ i, (if i ∈ D then r else 1) * (#(B i) : ℝ) := by
      refine prod_le_prod₀ (by intros; positivity) ?_
      intro i _
      by_cases hi : i ∈ D
      · simpa [F, hi] using prop i hi
      · simp [F, hi]
    _ = _ := by
      rw [prod_mul_distrib, Fintype.card_piFinset, Nat.cast_prod, ← prod_filter]
      simp

end

end Girth
