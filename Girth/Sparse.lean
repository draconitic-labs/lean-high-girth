module

public import Girth.Layers
public import Girth.Estimates
public import Mathlib.Data.Finset.Powerset

/-! Very small sets span few selected pairs in the earlier layers. -/

@[expose] public section

namespace Girth
open Finset
open scoped Classical

variable {C K : ℕ} {n : Fin C → ℕ}

def excess (i : Fin C) (X : Finset (Vertex n)) (D : Finset (Slot n)) (w : Draw n) : Prop :=
  11 * #X < 10 * #D ∧ ∀ s ∈ D, s.2 < i ∧ w s ∈ X

def crowd (K : ℕ) (i : Fin C) (X : Finset (Vertex n)) (w : Draw n) : Prop :=
  #X ≤ K * n i ∧ ∃ D ⊆ X ×ˢ (univ : Finset (Fin C)), excess i X D w

def crowded (K : ℕ) (i : Fin C) (x : ℕ) (w : Draw n) : Prop :=
  ∃ X, #X = x ∧ crowd K i X w

def sparse (K : ℕ) (w : Draw n) : Prop :=
  ∀ (i : Fin C) (X : Finset (Vertex n)) (_ : #X ≤ K * n i)
    (D : Finset (Slot n)) (_ : D ⊆ X ×ˢ univ),
    (∀ s ∈ D, s.2 < i ∧ w s ∈ X) → 10 * #D ≤ 11 * #X

lemma event_if {α : Type} {Ω : Finset α} {p : α → Prop} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ w ∈ Ω, p w → (#(event Ω p) : ℝ) ≤ b) :
    (#(event Ω p) : ℝ) ≤ b := by
  rcases (event Ω p).eq_empty_or_nonempty with he|⟨w, hw⟩
  · simpa [he] using hb
  · exact h w (mem_event.mp hw).1 (mem_event.mp hw).2

lemma vertex_pos (h : Scales K n) (i : Fin C) : 0 < Fintype.card (Vertex n) :=
  Fintype.card_pos_iff.mpr ⟨⟨i, ⟨0, h.size_pos i⟩⟩⟩

lemma excess_bound (h : Scales K n) (i : Fin C) (X : Finset (Vertex n))
    (hx : 0 < #X) (hk : #X ≤ K * n i) (D : Finset (Slot n)) :
    (#(event (draws n) (excess i X D)) : ℝ) ≤
      ((#X : ℝ) / ↑((8*C+1) * 2^C * 3 * Fintype.card (Vertex n)))^#X * #(draws n) := by
  refine event_if (by positivity) fun w _ ⟨hm, hD⟩ => ?_
  obtain ⟨P, hp, hp', hscale⟩ := h.room i
  have hP : 0 < P := hx.trans_le (hk.trans hp')
  have hn := vertex_pos h i
  refine (box_bound (choices n) D (fun _ => X) (r := (#X : ℝ)/P)
    (p := excess i X D) (fun _ _ hw s hs => (hw.2 s hs).2) ?_).trans ?_
  · intro s hs
    have hps : (P : ℝ) ≤ #(choices n s) := by
      simpa only [choices, card_layer] using
        (show (P : ℝ) ≤ n s.2 by exact_mod_cast hp s.2 (hD s hs).1)
    calc
      _ = (#X : ℝ)/P * P := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hps (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact shrink_cost hx (hk.trans hp') (by positivity)
      ((Nat.mul_le_mul_left _ hk).trans hscale) hm.le

lemma crowd_bound (h : Scales K n) (i : Fin C) (X : Finset (Vertex n)) (hx : 0 < #X) :
    (#(event (draws n) (crowd K i X)) : ℝ) ≤ (2 : ℝ)^(#X*C) *
      (((#X : ℝ) / ↑((8*C+1) * 2^C * 3 * Fintype.card (Vertex n)))^#X * #(draws n)) := by
  refine event_if (by positivity) fun _ _ ⟨hk, _⟩ => ?_
  have eq : (2 : ℝ)^(#X*C) = #((X ×ˢ (univ : Finset (Fin C))).powerset) := by simp
  rw [eq]
  refine uniform_bound _ (excess i X) ?_ (fun D _ => excess_bound h i X hx hk D)
  rintro w _ ⟨-, D, hD, hw⟩
  exact ⟨D, mem_powerset.mpr hD, hw⟩

lemma crowded_bound (h : Scales K n) (i : Fin C) (x : ℕ) (hx : 0 < x) :
    (#(event (draws n) (crowded K i x)) : ℝ) ≤
      (1 / (↑(8*C+1) : ℝ))^x * #(draws n) := by
  let N := Fintype.card (Vertex n)
  let A := (8*C+1) * 2^C * 3 * N
  refine (uniform_bound (powersetCard x univ) (crowd K i)
    (b := 2^(x*C) * (((x : ℝ) / A)^x * #(draws n))) ?_ ?_).trans ?_
  · rintro w _ ⟨X, hx', hw⟩
    exact ⟨X, mem_powersetCard.mpr ⟨subset_univ _, hx'⟩, hw⟩
  · intro X hX
    obtain ⟨_, rfl⟩ := mem_powersetCard.mp hX
    exact crowd_bound h i X hx
  · rw [card_powersetCard, card_univ, ← mul_assoc (2^(_ : ℕ) : ℝ) _ _, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sparse_cost x N (8*C+1) C hx (vertex_pos h i)
      (by omega)) (by positivity)


lemma sparse_layer_bound (h : Scales K n) (i : Fin C) :
    (#(event (draws n) (fun w => ∃ X, crowd K i X w)) : ℝ) ≤
      1 / (8 * (C : ℝ)) * #(draws n) := by
  have hc := Nat.zero_lt_of_lt i.isLt
  let B := 8*C+1
  let N := Fintype.card (Vertex n)
  refine (union_bound (range N) (fun j => crowded K i (j+1))
    (b := fun j => (1 / (B : ℝ))^(j+1) * #(draws n)) ?_
    (fun j _ => crowded_bound h i (j+1) (by omega))).trans ?_
  · rintro w hw ⟨X, hX⟩
    have hpos : 0 < #X := by
      by_contra! h0
      have hx0 : X = ∅ := card_eq_zero.mp (by omega)
      obtain ⟨-, D, hd, he, -⟩ := hX
      have he0 : D = ∅ := by simpa [hx0] using hd
      simp [he0] at he
    have hle : #X ≤ N := card_le_univ X
    exact ⟨#X-1, mem_range.mpr (by omega), X, by omega, hX⟩
  · rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [B] using geom_sum (B := B) (by dsimp [B]; omega) N

lemma sparse_bound (h : Scales K n) (hc : 0 < C) :
    (#(event (draws n) (fun w => ¬ sparse K w)) : ℝ) ≤ #(draws n) / 4 := by
  refine (uniform_bound univ (fun i w => ∃ X, crowd K i X w) ?_
    (fun i _ => sparse_layer_bound h i)).trans ?_
  · intro w _ hw
    unfold sparse at hw
    push Not at hw
    obtain ⟨i, X, hX, D, hd, hh, hl⟩ := hw
    exact ⟨i, mem_univ _, X, hX, D, hd, hl, hh⟩
  · rw [card_univ, Fintype.card_fin]
    have h0 : (0 : ℝ) ≤ #(draws n) := by positivity
    field_simp
    linarith

end Girth
