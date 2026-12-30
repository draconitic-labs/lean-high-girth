module

public import Girth.Color

/-! Trimming a finite component allows us to prescribe a different forbidden
complete bipartite graph at every color threshold in the countable example. -/

@[expose] public section

namespace Girth

open Finset
open scoped Classical

variable {α : Type} {k m : ℕ} {R : α → α → Prop}

/-- Delete the edges incident to one color class at a time until exactly
k+1 colors suffice. Restoring that class costs at most one color. -/
lemma trim (hs : Sym R) (hh : ¬ Paint R (Fin k)) (hp : Paint R (Fin m)) :
    ∃ T : α → α → Prop, Sym T ∧ (∀ ⦃x y⦄, T x y → R x y) ∧
      ¬ Paint T (Fin k) ∧ Paint T (Fin (k+1)) := by
  induction m generalizing R with
  | zero => exact False.elim (hh (hp.map (Fin.castLEEmb (Nat.zero_le _))))
  | succ m ih =>
    by_cases h0 : Paint R (Fin (k+1))
    · exact ⟨R, hs, fun _ _ h => h, hh, h0⟩
    have hm : 0 < m := by
      by_contra! hn
      exact h0 (hp.map (Fin.castLEEmb (by omega)))
    obtain ⟨c, hc⟩ := hp
    let T := fun x y => R x y ∧ c x ≠ Fin.last m ∧ c y ≠ Fin.last m
    have ht : Sym T := fun _ _ h => ⟨hs h.1, h.2.2, h.2.1⟩
    have ht1 : ¬ Paint T (Fin k) := by
      rintro ⟨f, hf⟩
      refine h0 ⟨fun x => if c x = Fin.last m then Fin.last k else (f x).castSucc, ?_⟩
      intro x y hxy
      dsimp only
      by_cases hx : c x = Fin.last m
      · have hy : c y ≠ Fin.last m := fun hy => hc x y hxy (hx.trans hy.symm)
        simpa [hx, hy] using (Fin.castSucc_ne_last (f y)).symm
      by_cases hy : c y = Fin.last m
      · simp [hx, hy]
      simpa [hx, hy] using hf x y ⟨hxy, hx, hy⟩
    have ht2 : Paint T (Fin m) := by
      let g := fun x => if h : c x ≠ Fin.last m then (c x).castPred h else ⟨0, hm⟩
      refine ⟨g, ?_⟩
      rintro x y ⟨hxy, hx, hy⟩ he
      apply hc x y hxy
      dsimp only [g] at he
      rw [dite_eq_left hx, dite_eq_left hy] at he
      simpa only [Fin.castSucc_castPred] using congrArg Fin.castSucc he
    obtain ⟨U, hU, hsub, h1, h2⟩ := ih ht ht1 ht2
    exact ⟨U, hU, fun _ _ h => (hsub h).1, h1, h2⟩

def protects (d : ℕ → ℕ) (R : α → α → Prop) : Prop :=
  ∀ t, 2 ≤ t → ∀ Q : α → α → Prop, Sym Q → (∀ ⦃u v⦄, Q u v → R u v) →
    Avoid Q (d t) t → Paint Q (Fin (t+1))

lemma component (k : ℕ) (d : ℕ → ℕ) :
    ∃ (α : Type) (_ : Fintype α) (R : α → α → Prop),
      Sym R ∧ TriFree R ∧ ¬ Paint R (Fin k) ∧ protects d R := by
  let s := (∑ i ∈ range k, d i) + 1
  obtain ⟨α, inst, G, hs, ht, hh, hal⟩ := shift_exists k s (Nat.succ_pos _)
  have hp : Paint G (Fin (Fintype.card α)) := by
    refine ⟨Fintype.equivFin α, fun x y hxy he => ?_⟩
    have := (Fintype.equivFin α).injective he
    subst y
    exact ht hxy hxy hxy
  obtain ⟨R, hR, hsub, hhigh, hlow⟩ := trim hs hh hp
  refine ⟨α, inst, R, hR, fun _ _ _ h1 h2 h3 => ht (hsub h1) (hsub h2) (hsub h3),
    hhigh, ?_⟩
  intro t ht Q hQ hq ha
  rcases lt_or_ge t k with h|h
  · have hb : d t ≤ s := (single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr h)).trans (Nat.le_succ _)
    refine hal t ht Q hQ (fun _ _ hh => hsub (hq hh)) ?_
    exact fun X Y hx hy => ha X Y (hb.trans hx) hy
  · obtain ⟨c, hc⟩ := hlow.map (Fin.castLEEmb (Nat.succ_le_succ h))
    exact ⟨c, fun x y hxy => hc x y (hq hxy)⟩

end Girth
