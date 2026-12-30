module

public import Girth.Dense

/-! A list-coloring lemma for directed relations. Vertices are removed first
at the low end of the order, then colored in reverse order. -/

@[expose] public section

namespace Girth

open Finset
open scoped Classical

variable {α γ : Type}

def either (R : α → α → Prop) (u v : α) : Prop := R u v ∨ R v u

def Sym (R : α → α → Prop) : Prop := ∀ ⦃u v⦄, R u v → R v u

def Up (R : α → α → Prop) (r : α → ℕ) : Prop := ∀ ⦃u v⦄, R u v → r u < r v

def TriFree (R : α → α → Prop) : Prop :=
  ∀ ⦃u v z⦄, R u v → R v z → R u z → False

noncomputable def nbr (R : α → α → Prop) (u : α) (S : Finset α) : Finset α :=
  S.filter (R u)

@[simp] lemma mem_nbr {R : α → α → Prop} {u v : α} {S : Finset α} :
    v ∈ nbr R u S ↔ v ∈ S ∧ R u v := mem_filter

lemma nbr_mono {R : α → α → Prop} {u : α} {S T : Finset α} (h : S ⊆ T) :
    nbr R u S ⊆ nbr R u T := filter_subset_filter _ h

def conflict (R : α → α → Prop) (L : α → Finset γ) (u v : α) : Prop :=
  R u v ∧ ∃ a, a ∈ L u ∧ a ∈ L v

lemma greedy [Fintype α] [Nonempty γ] {R : α → α → Prop} (h0 : ∀ x, ¬R x x)
    (L : α → Finset γ)
    (pick : ∀ S : Finset α, S.Nonempty → ∃ u ∈ S,
      (∀ v ∈ S, R v u → R u v) ∧ #(nbr (conflict R L) u S) < #(L u)) :
    Paint R γ := by
  suffices aux : ∀ S : Finset α, ∃ c : α → γ,
      (∀ x ∈ S, c x ∈ L x) ∧ (∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y) by
    obtain ⟨c, -, h⟩ := aux univ
    exact ⟨c, fun x y => h x (mem_univ _) y (mem_univ _)⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · subst S
      exact ⟨fun _ => Classical.arbitrary γ, by simp⟩
    obtain ⟨u, hu, hf, hlt⟩ := pick S hne
    obtain ⟨c, hc, hp⟩ := ih (S.erase u) (erase_ssubset hu)
    obtain ⟨a, ha, hmiss⟩ := exists_mem_notMem_of_card_lt_card
      ((card_image_le (f := c)).trans_lt hlt)
    have hne' (v : α) (hv : v ∈ S) (h : R u v) : a ≠ c v := by
      intro h1
      have hne : v ≠ u := fun e => h0 u (e ▸ h)
      have hav := hc v (mem_erase.mpr ⟨hne, hv⟩)
      exact hmiss (mem_image.mpr ⟨v, mem_nbr.mpr
        ⟨hv, h, a, ha, h1.symm ▸ hav⟩, h1.symm⟩)
    refine ⟨fun x => if x = u then a else c x, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      · subst x; exact ha
      · next h => exact hc x (mem_erase.mpr ⟨h, hx⟩)
    · intro x hx y hy h
      dsimp only
      by_cases ex : x = u
      · subst x
        have ey : y ≠ u := fun e => h0 u (e ▸ h)
        simpa [ey] using hne' y hy h
      rw [ite_eq_right ex]
      by_cases ey : y = u
      · subst y
        rw [ite_eq_left rfl]
        exact (hne' x hx (hf x hx h)).symm
      rw [ite_eq_right ey]
      exact hp x (mem_erase.mpr ⟨ex, hx⟩) y (mem_erase.mpr ⟨ey, hy⟩) h

lemma greedy_up [Fintype α] [Nonempty γ] {R : α → α → Prop} {r : α → ℕ}
    (hr : Up R r) (L : α → Finset γ)
    (few : ∀ u, #(nbr (conflict R L) u univ) < #(L u)) : Paint R γ := by
  refine greedy (fun u h => (lt_irrefl _ (hr h))) L fun S hs => ?_
  obtain ⟨u, hu, hm⟩ := exists_min_image S r hs
  exact ⟨u, hu, fun v hv h => False.elim ((hr h).not_ge (hm v hv)),
    (card_le_card (nbr_mono (subset_univ S))).trans_lt (few u)⟩

lemma greedy_few [Fintype α] {d : ℕ} (hd : 0 < d) {R : α → α → Prop}
    {r : α → ℕ} (hr : Up R r) (few : ∀ u, #(nbr R u univ) < d) :
    Paint R (Fin d) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine greedy_up hr (fun _ => univ) fun u => ?_
  rw [card_univ, Fintype.card_fin]
  apply lt_of_le_of_lt _ (few u)
  apply card_le_card
  intro v hv
  exact mem_nbr.mpr ⟨mem_univ _, (mem_nbr.mp hv).2.1⟩

end Girth
