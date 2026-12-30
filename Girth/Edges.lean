module

public import Girth.Greedy

/-! Directed double counting. We keep the orientation of each edge in the
host, and count both incidences for a symmetric subrelation. -/

@[expose] public section

namespace Girth
open Finset
open scoped Classical

variable {α : Type} {Q R : α → α → Prop} {X Y Z S T W : Finset α}

noncomputable def edges (R : α → α → Prop) (S T : Finset α) : Finset (α × α) :=
  (S ×ˢ T).filter fun p => R p.1 p.2

@[simp] lemma mem_edges {p : α × α} :
    p ∈ edges R S T ↔ p.1 ∈ S ∧ p.2 ∈ T ∧ R p.1 p.2 := by
  simp [edges, and_assoc]

def Stable (Q : α → α → Prop) (X : Finset α) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ¬ Q u v

lemma edges_sum (R : α → α → Prop) (S T : Finset α) :
    #(edges R S T) = ∑ u ∈ S, #(nbr R u T) := by
  simp only [edges, nbr, card_filter, sum_product]

lemma edges_lower {b : ℕ} (h : ∀ u ∈ S, b ≤ #(nbr R u T)) :
    b * #S ≤ #(edges R S T) := by
  rw [edges_sum]
  simpa [mul_comm b] using sum_le_sum h

lemma edges_upper {b : ℕ} (h : ∀ u ∈ S, #(nbr R u T) ≤ b) :
    #(edges R S T) ≤ b * #S := by
  rw [edges_sum]
  simpa [mul_comm b] using sum_le_sum h

lemma edges_flip (hs : Sym Q) (S T : Finset α) :
    #(edges Q S T) ≤ #(edges Q T S) := by
  refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
  intro p hp
  obtain ⟨hu, hv, h⟩ := mem_edges.mp hp
  exact mem_edges.mpr ⟨hv, hu, hs h⟩

lemma edges_cut (Q : α → α → Prop) (S : Finset α) (h : T ⊆ X ∪ Y ∪ Z) :
    #(edges Q S T) ≤ #(edges Q S X) + #(edges Q S Y) + #(edges Q S Z) := by
  have h1 : edges Q S T ⊆ edges Q S X ∪ edges Q S Y ∪ edges Q S Z := by
    intro p hp
    obtain ⟨hu, hv, hq⟩ := mem_edges.mp hp
    simp only [mem_union, mem_edges]
    rcases mem_union.mp (h hv) with hxy|hz
    · rcases mem_union.mp hxy with hx|hy
      · exact .inl (.inl ⟨hu, hx, hq⟩)
      · exact .inl (.inr ⟨hu, hy, hq⟩)
    · exact .inr ⟨hu, hz, hq⟩
  exact (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma edges_twice (hsub : ∀ ⦃u v⦄, Q u v → either R u v) (X : Finset α) :
    #(edges Q X X) ≤ 2 * #(edges R X X) := by
  have sub : edges Q X X ⊆ edges R X X ∪ (edges R X X).image Prod.swap := by
    intro p hp
    obtain ⟨hu, hv, h⟩ := mem_edges.mp hp
    rcases hsub h with he|he
    · exact mem_union_left _ (mem_edges.mpr ⟨hu, hv, he⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p.swap, mem_edges.mpr ⟨hv, hu, he⟩, rfl⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

/-- When W is stable, an edge incident to W is charged only once. -/
lemma edges_once (hsub : ∀ ⦃u v⦄, Q u v → either R u v)
    (hw : W ⊆ X) (h0 : Stable Q W) :
    #(edges Q W X) ≤ #(edges R X X) := by
  let f := fun p : α × α => if R p.1 p.2 then p else p.swap
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    obtain ⟨hu, hv, h⟩ := mem_edges.mp hp
    dsimp only [f]
    split
    · next h1 => exact mem_edges.mpr ⟨hw hu, hv, h1⟩
    · next h1 => exact mem_edges.mpr ⟨hv, hw hu, (hsub h).resolve_left h1⟩
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    obtain ⟨ha, _, hab⟩ := mem_edges.mp hp
    obtain ⟨hc, _, hcd⟩ := mem_edges.mp hq
    have hbc : b ≠ c := fun h => h0 a ha b (h.symm ▸ hc) hab
    dsimp [f] at he
    split_ifs at he <;> simp_all only [Prod.mk.injEq] <;> grind

end Girth
