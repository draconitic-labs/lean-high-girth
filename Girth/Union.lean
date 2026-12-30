module

public import Girth.Trim
public import Mathlib.Basic.Denumerable

/-! Taking a countable disjoint union. -/

@[expose] public section

namespace Girth
open Finset
open scoped Classical

lemma Avoid.pull {α β : Type} {R : α → α → Prop} {s t : ℕ}
    (h : Avoid R s t) (e : β ↪ α) : Avoid (fun a b => R (e a) (e b)) s t := by
  intro X Y hx hy hc
  refine h (X.map e) (Y.map e) (by simpa using hx) (by simpa using hy) ?_
  intro u hu v hv
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
  exact hc a ha b hb

variable {A : ℕ → Type} {R : ∀ i, A i → A i → Prop}

inductive SumRel (R : ∀ i, A i → A i → Prop) : (Σ i, A i) → (Σ i, A i) → Prop
  | mk {i} {u v : A i} (h : R i u v) : SumRel R ⟨i,u⟩ ⟨i,v⟩

lemma sum_sym (hs : ∀ i, Sym (R i)) : Sym (SumRel R) := by
  rintro _ _ ⟨h⟩
  exact .mk (hs _ h)

lemma sum_free (hf : ∀ i, TriFree (R i)) : TriFree (SumRel R) := by
  rintro _ _ _ ⟨h1⟩ h2 h3
  cases h2 with
  | mk h2 =>
    cases h3 with
    | mk h3 => exact hf _ h1 h2 h3

lemma sum_high (hh : ∀ i, ¬ Paint (R i) (Fin i)) (k : ℕ) :
    ¬ Paint (SumRel R) (Fin k) := by
  rintro ⟨c, hc⟩
  exact hh k ⟨fun x => c ⟨k,x⟩, fun _ _ he => hc _ _ (.mk he)⟩

lemma sum_protects {d : ℕ → ℕ} (hp : ∀ i, protects d (R i)) : protects d (SumRel R) := by
  intro t ht Q hs hq ha
  let e : ∀ i, A i ↪ (Σ i, A i) := fun i =>
    ⟨Sigma.mk i, fun _ _ h => by cases h; rfl⟩
  have part (i : ℕ) : Paint (fun x y => Q (e i x) (e i y)) (Fin (t+1)) := by
    refine hp i t ht _ (fun _ _ h => hs h) ?_ (ha.pull (e i))
    intro x y h
    have he : SumRel R ⟨i,x⟩ ⟨i,y⟩ := hq h
    cases he with
    | mk he => exact he
  unfold Paint at part
  choose c hc using part
  refine ⟨fun u => c u.1 u.2, ?_⟩
  intro u v h
  cases hq h with
  | mk _ => exact hc _ _ _ h

lemma every_threshold (d : ℕ → ℕ) :
    ∃ G : ℕ → ℕ → Prop, Sym G ∧ TriFree G ∧ (∀ k, ¬ Paint G (Fin k)) ∧ protects d G := by
  choose A inst R hs ht hh hp using (fun k => component k d)
  have hhigh := sum_high hh
  let V := Σ i, A i
  have hv : Infinite V := by
    constructor
    intro hf
    let _ := Fintype.ofFinite V
    refine hhigh (Fintype.card V) ⟨Fintype.equivFin V, fun _ _ h he => ?_⟩
    have heq := (Fintype.equivFin V).injective he
    subst_vars
    exact sum_free ht h h h
  have hcv : Countable V := by
    let _ : ∀ i, Fintype (A i) := inst
    exact inferInstance
  obtain ⟨e⟩ : Nonempty (V ≃ ℕ) := inferInstance
  let G := fun x y => SumRel R (e.symm x) (e.symm y)
  refine ⟨G, fun _ _ h => sum_sym hs h, fun _ _ _ h1 h2 h3 => sum_free ht h1 h2 h3,
    ?_, ?_⟩
  · rintro k ⟨c, hc⟩
    refine hhigh k ⟨fun x => c (e x), ?_⟩
    intro u v h
    exact hc _ _ (by simpa [G] using h)
  intro t h Q hQ hq ha
  have sub (x y : V) (h : Q (e x) (e y)) : SumRel R x y := by simpa [G] using hq h
  obtain ⟨c, hc⟩ := sum_protects hp t h (fun x y => Q (e x) (e y))
    (fun _ _ he => hQ he) (fun _ _ => sub _ _) (ha.pull e.toEmbedding)
  exact ⟨fun x => c (e.symm x), fun x y he => hc _ _ (by simpa using he)⟩

end Girth
