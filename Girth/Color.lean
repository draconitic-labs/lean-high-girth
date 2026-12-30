module

public import Girth.Incoming

/-! Give a large arc the color at its endpoint. All arcs must avoid the
color at their start. This leaves t choices for arcs with fewer than t
successors, and eliminates every conflict starting at a large arc. -/

@[expose] public section

namespace Girth
open Finset
open scoped Classical

variable {α β γ : Type} {R : α → α → Prop} {k s t C : ℕ}

lemma Paint.map (h : Paint R β) (f : β ↪ γ) : Paint R γ := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun u => f (c u), fun u v he h => hc u v he (f.injective h)⟩

section
variable [Fintype α] {F : Arc R → Arc R → Prop}

lemma color_arcs {r : α → ℕ} (hr : Up R r)
    (hf : ∀ ⦃p q⦄, F p q → step p q)
    (hc : Paint (either (flagged F t)) (Fin (t+1))) :
    Paint F (Fin (t+1)) := by
  obtain ⟨c, hc⟩ := hc
  let L := fun p : Arc R => if large F t p then ({c p.val.2} : Finset (Fin (t+1)))
    else univ.erase (c p.val.1)
  have avoid (p : Arc R) (a : Fin (t+1)) (ha : a ∈ L p) : a ≠ c p.val.1 := by
    by_cases h : large F t p
    · simp only [L, h, ite_true, mem_singleton] at ha
      rw [ha]
      exact (hc _ _ (Or.inl ⟨p.property, h⟩)).symm
    · simpa [L, h] using ha
  have up : Up F (fun p => r p.val.1) := fun _ _ h => step_up hr (hf h)
  refine greedy_up up L fun p => ?_
  by_cases h : large F t p
  · have he : nbr (conflict F L) p univ = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨-, hpq, a, ha, hb⟩ := mem_nbr.mp hq
      simp only [L, h, ite_true, mem_singleton] at ha
      have he : p.val.2 = q.val.1 := hf hpq
      exact avoid q a hb (ha.trans (congrArg c he))
    rw [he]
    simp [L, h]
  · have h1 : #(nbr F p univ) < t := lt_of_not_ge h
    have h2 : #(L p) = t := by
      simp only [L, h, ite_false, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    rw [h2]
    apply lt_of_le_of_lt (card_le_card ?_) h1
    intro q hq
    exact mem_nbr.mpr ⟨mem_univ _, (mem_nbr.mp hq).2.1⟩

lemma color_subgraph {r : α → ℕ} (hr : Up R r) (hd : degreeCap R C)
    (h : tame R (C + s * 2^C)) (hs : 0 < s) (ht : 2 ≤ t)
    (Q : Arc R → Arc R → Prop) (hq : Sym Q) (hsub : ∀ ⦃p q⦄, Q p q → either step p q)
    (ha : Avoid Q s t) : Paint Q (Fin (t+1)) := by
  let F := fun p q => Q p q ∧ step p q
  have hf : ∀ ⦃p q⦄, F p q → step p q := fun _ _ h => h.2
  have ha' : Avoid F s t := fun X Y hx hy hh => ha X Y hx hy
    (fun u hu v hv => (hh u hu v hv).1)
  have hc : Paint (either (flagged F t)) (Fin 3) := by
    refine h _ (fun _ _ hh => Or.symm hh) ?_ (flagged_cap hd hs hf ha')
    intro u v he
    rcases he with ⟨e, -⟩|⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  obtain ⟨c, hc⟩ := color_arcs hr hf
    (hc.map (Fin.castLEEmb (by omega : 3 ≤ t+1)))
  refine ⟨c, ?_⟩
  intro p q hpq
  rcases hsub hpq with he|he
  · exact hc p q ⟨hpq, he⟩
  · exact (hc q p ⟨hq hpq, he⟩).symm

end

/-- Relation form of the triangle-free construction. -/
theorem shift_exists (k s : ℕ) (hs : 0 < s) :
    ∃ (α : Type) (_ : Fintype α) (G : α → α → Prop),
      Sym G ∧ TriFree G ∧ ¬ Paint G (Fin k) ∧
        ∀ t : ℕ, 2 ≤ t → ∀ Q : α → α → Prop, Sym Q → (∀ ⦃u v⦄, Q u v → G u v) →
          Avoid Q s t → Paint Q (Fin (t+1)) := by
  let γ := Finset (Fin k)
  obtain ⟨V, inst, R, r, C, hr, hd, htame, hh⟩ :=
    host (Fintype.card γ) Fintype.card_pos (fun C => C + s * 2^C)
      (fun C hC => by omega)
  refine ⟨Arc R, inferInstance, either step, fun _ _ h => Or.symm h, step_triFree hr,
    ?_, fun _ ht => color_subgraph hr hd htame hs ht⟩
  rintro ⟨c, hc⟩
  have hp : Paint (step (R := R)) (Fin k) :=
    ⟨c, fun u v h => hc u v (Or.inl h)⟩
  exact hh ((outgoing hp).map (Fintype.equivFin γ).toEmbedding)

end Girth
