module

public import Girth.Greedy
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin

/-! The shift construction and a finite template for the layers. -/

@[expose] public section

namespace Girth

open Finset
open scoped Classical

variable {α γ : Type} {R : α → α → Prop}

abbrev Arc (R : α → α → Prop) := { p : α × α // R p.1 p.2 }

def step (p q : Arc R) : Prop := p.val.2 = q.val.1

lemma step_up {r : α → ℕ} (hr : Up R r) :
    Up (step (R := R)) (fun p => r p.val.1) := by
  intro p q hpq
  change r p.val.1 < r q.val.1
  rw [← (show p.val.2 = q.val.1 from hpq)]
  exact hr p.property

lemma step_triFree {r : α → ℕ} (hr : Up R r) :
    TriFree (either (step (R := R))) := by
  intro p q z
  have hp := hr p.property
  have hq := hr q.property
  have hz := hr z.property
  simp only [either, step]
  grind

/-- A color on each arc yields a set of outgoing colors at each vertex.
Along an arc this set loses at least the color of the arc itself. -/
lemma outgoing [Fintype γ] (h : Paint (step (R := R)) γ) : Paint R (Finset γ) := by
  obtain ⟨c, hc⟩ := h
  let f := fun u => univ.filter (fun a => ∃ p : Arc R, p.val.1 = u ∧ c p = a)
  refine ⟨f, ?_⟩
  intro u v huv he
  let p : Arc R := ⟨(u, v), huv⟩
  have h1 : c p ∈ f u := mem_filter.mpr ⟨mem_univ _, p, rfl, rfl⟩
  rw [he] at h1
  obtain ⟨-, q, hq, heq⟩ := mem_filter.mp h1
  exact hc p q hq.symm heq.symm

lemma complete_high (γ : Type) [Fintype γ] :
    ¬ Paint (fun i j : Fin (Fintype.card γ + 1) => i < j) γ := by
  rintro ⟨c, hc⟩
  have hi : Function.Injective c := by
    intro i j h
    rcases lt_trichotomy i j with he|he|he
    · exact False.elim (hc i j he h)
    · exact he
    · exact False.elim (hc j i he h.symm)
  have := Fintype.card_le_of_injective c hi
  rw [Fintype.card_fin] at this
  omega

lemma template_many {C q : ℕ} (hq : 0 < q) (Γ : Fin C → Fin C → Prop)
    (hs : Sym Γ) (ht : TriFree Γ) (hh : ¬ Paint Γ (Fin q × Fin (6*q*q))) : many q Γ := by
  intro c
  by_contra! hl
  let A := fun i j => i < j ∧ Γ i j ∧ c j = c i
  have hu : Up A Fin.val := fun _ _ h => h.1
  obtain ⟨a, ha⟩ := greedy_few (d := 6*q*q) (by positivity) hu (fun i =>
    (card_le_card (fun _ hv => mem_filter.mpr (mem_nbr.mp hv))).trans_lt (hl i))
  refine hh ⟨fun i => (c i, a i), ?_⟩
  intro i j h he
  obtain ⟨he1, he2⟩ := Prod.mk.inj he
  rcases lt_trichotomy i j with hij|hij|hij
  · exact ha i j ⟨hij, h, he1.symm⟩ he2
  · subst j
    exact ht h h h
  · exact ha j i ⟨hij, hs h, he1⟩ he2.symm

lemma template (q : ℕ) (hq : 0 < q) :
    ∃ (C : ℕ) (Γ : Fin C → Fin C → Prop), 0 < C ∧ TriFree Γ ∧ many q Γ := by
  let γ := Fin q × Fin (6*q*q)
  let N := Fintype.card (Finset γ) + 1
  let R := fun i j : Fin N => i < j
  have hr : Up R Fin.val := fun _ _ h => h
  have high : ¬ Paint (step (R := R)) γ := fun h =>
    complete_high (Finset γ) (outgoing h)
  have hne : Nonempty (Arc R) := by
    by_contra he
    have : IsEmpty (Arc R) := not_nonempty_iff.mp he
    exact high ⟨isEmptyElim, fun p => isEmptyElim p⟩
  let C := Fintype.card (Arc R)
  let e := Fintype.equivFin (Arc R)
  let Γ := fun i j => either step (e.symm i) (e.symm j)
  have hs : Sym Γ := fun _ _ h => Or.symm h
  have ht : TriFree Γ := fun _ _ _ h₁ h₂ h₃ => step_triFree hr h₁ h₂ h₃
  refine ⟨C, Γ, Fintype.card_pos_iff.mpr hne, ht, template_many hq Γ hs ht ?_⟩
  rintro ⟨c, hc⟩
  refine high ⟨fun p => c (e p), ?_⟩
  intro p q hpq
  apply hc
  simp only [Γ, Equiv.symm_apply_apply]
  exact Or.inl hpq

end Girth
