module

public import Girth.Sparse

/-! Each labeling of the layers supplies many targets for a single color class.
An independent set cannot occupy that much of all those layers. -/

@[expose] public section

namespace Girth
open Finset
open scoped Classical

variable {C K q : ℕ} {n : Fin C → ℕ}

def Paint {α : Type} (R : α → α → Prop) (γ : Type) : Prop :=
  ∃ c : α → γ, ∀ u v, R u v → c u ≠ c v

def link (Γ : Fin C → Fin C → Prop) (w : Draw n) (u v : Vertex n) : Prop :=
  u.1 < v.1 ∧ Γ u.1 v.1 ∧ w (u, v.1) = v

noncomputable def popular (q : ℕ) (Γ : Fin C → Fin C → Prop)
    (i : Fin C) (S : Finset (Vertex n)) : Finset (Fin C) :=
  univ.filter fun j => i < j ∧ Γ i j ∧ n j ≤ q * #(layer n j ∩ S)

def emptyCut (q : ℕ) (Γ : Fin C → Fin C → Prop)
    (i : Fin C) (S : Finset (Vertex n)) (w : Draw n) : Prop :=
  n i ≤ q * #(layer n i ∩ S) ∧ 6*q*q ≤ #(popular q Γ i S) ∧
    ∀ u ∈ S, ∀ v ∈ S, ¬ link Γ w u v

lemma missed_fraction {m x y q : ℕ} (hq : 0 < q) (he : y+x = m)
    (hx : m ≤ q * x) : (y : ℝ) ≤ ((q : ℝ) / (q+1)) * m := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast (show y*(q+1) ≤ q*m by nlinarith)

lemma emptyCut_bound (hq : 0 < q) (Γ : Fin C → Fin C → Prop)
    (i : Fin C) (S : Finset (Vertex n)) :
    (#(event (draws n) (emptyCut q Γ i S)) : ℝ) ≤ (1/2 : ℝ)^(6*n i) * #(draws n) := by
  refine event_if (by positivity) fun _ _ ⟨ha, hj, _⟩ => ?_
  let D := (layer n i ∩ S) ×ˢ popular q Γ i S
  refine (box_bound (choices n) D (fun s => layer n s.2 \ S) (r := (q : ℝ)/(q+1))
    (p := emptyCut q Γ i S) ?_ ?_).trans ?_
  · intro w hw hp s hs
    obtain ⟨hu, hv⟩ := mem_product.mp hs
    obtain ⟨hu0, hu1⟩ := mem_inter.mp hu
    have he : s.1.1 = i := mem_layer.mp hu0
    obtain ⟨-, hlt, hΓ, -⟩ := mem_filter.mp hv
    have hws : w s ∈ layer n s.2 := Fintype.mem_piFinset.mp hw s
    have hw0 := mem_layer.mp hws
    refine mem_sdiff.mpr ⟨hws, fun hS => hp.2.2 s.1 hu1 (w s) hS ?_⟩
    exact ⟨by rw [he, hw0]; exact hlt, by rw [he, hw0]; exact hΓ, by rw [hw0]⟩
  · intro s hs
    have hh := (mem_filter.mp (mem_product.mp hs).2).2.2.2
    apply missed_fraction (x := #(layer n s.2 ∩ S)) hq (card_sdiff_add_card_inter _ _)
    simpa only [choices, card_layer] using hh
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply rare hq
    rw [show #D = #(layer n i ∩ S) * #(popular q Γ i S) from card_product _ _]
    calc
      _ ≤ q * (6 * (q * #(layer n i ∩ S))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)
      _ = #(layer n i ∩ S) * (6*q*q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hj

lemma dense_layer_bound (h : Scales K n) (hq : 0 < q) (Γ : Fin C → Fin C → Prop)
    (i : Fin C) :
    (#(event (draws n) (fun w => ∃ S ⊆ tail n i, emptyCut q Γ i S w)) : ℝ) ≤
      1 / (4 * (C : ℝ)) * #(draws n) := by
  refine (uniform_bound (tail n i).powerset (emptyCut q Γ i) ?_
    (fun S _ => emptyCut_bound hq Γ i S)).trans ?_
  · rintro w _ ⟨S, hs, he⟩
    exact ⟨S, mem_powerset.mpr hs, he⟩
  · rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h1 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (h.tail_bound i)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
      (dense_cost (Nat.zero_lt_of_lt i.isLt) (h.big i))

lemma dense_bound (h : Scales K n) (hc : 0 < C) (hq : 0 < q)
    (Γ : Fin C → Fin C → Prop) :
    (#(event (draws n) (fun w => ∃ i, ∃ S ⊆ tail n i, emptyCut q Γ i S w)) : ℝ) ≤
      #(draws n) / 4 := by
  refine (uniform_bound univ (fun i w => ∃ S ⊆ tail n i, emptyCut q Γ i S w)
    ?_ (fun i _ => dense_layer_bound h hq Γ i)).trans ?_
  · rintro w _ ⟨i, hi⟩
    exact ⟨i, mem_univ _, hi⟩
  · rw [card_univ, Fintype.card_fin]
    field_simp
    exact le_rfl


lemma pick_label {α : Type} (hq : 0 < q) (c : α → Fin q) (S : Finset α) :
    ∃ a, #S ≤ q * #(S.filter fun u => c u = a) := by
  let f := fun a => #(S.filter fun u => c u = a)
  obtain ⟨a, _, ha⟩ := exists_max_image univ f ⟨⟨0, hq⟩, mem_univ _⟩
  refine ⟨a, ?_⟩
  calc
    _ = ∑ b, f b := card_eq_sum_card_fiberwise (f := c) (fun u _ => mem_univ _)
    _ ≤ ∑ _b : Fin q, f a := sum_le_sum ha
    _ = _ := by simp [f]

def many (q : ℕ) (Γ : Fin C → Fin C → Prop) : Prop :=
  ∀ c : Fin C → Fin q, ∃ i, 6*q*q ≤
    #(univ.filter fun j => i < j ∧ Γ i j ∧ c j = c i)

lemma cut_of_paint {Γ : Fin C → Fin C → Prop} (hq : 0 < q) (hΓ : many q Γ)
    {w : Draw n} (hc : Paint (link Γ w) (Fin q)) :
    ∃ i, ∃ S ⊆ tail n i, emptyCut q Γ i S w := by
  obtain ⟨c, hc⟩ := hc
  choose a ha using fun i => pick_label hq c (layer n i)
  obtain ⟨i, hi⟩ := hΓ a
  let S := (tail n i).filter fun u => c u = a i
  have hj (j : Fin C) (hj : i ≤ j) (he : a j = a i) :
      n j ≤ q * #(layer n j ∩ S) := by
    rw [← card_layer n j]
    refine (ha j).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro u hu
    obtain ⟨hu, hcu⟩ := mem_filter.mp hu
    exact mem_inter.mpr ⟨hu, mem_filter.mpr ⟨mem_tail.mpr
      (hj.trans_eq (mem_layer.mp hu).symm), hcu.trans he⟩⟩
  refine ⟨i, S, filter_subset _ _, hj i le_rfl rfl, hi.trans (card_le_card ?_), ?_⟩
  · intro j hj'
    obtain ⟨-, hlt, heg, he⟩ := mem_filter.mp hj'
    exact mem_filter.mpr ⟨mem_univ _, hlt, heg, hj j hlt.le he⟩
  · intro u hu v hv huv
    exact hc u v huv ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

/-- With positive probability neither obstruction occurs. -/
lemma good_draw {Γ : Fin C → Fin C → Prop} (h : Scales K n) (hc : 0 < C)
    (hq : 0 < q) (hΓ : many q Γ) :
    ∃ w ∈ draws n, sparse K w ∧ ¬ Paint (link Γ w) (Fin q) := by
  obtain ⟨w, hw, hs, hd⟩ := avoid_two h.draws_ne (sparse_bound h hc)
    (dense_bound h hc hq Γ)
  exact ⟨w, hw, not_not.mp hs, fun hp => hd (cut_of_paint hq hΓ hp)⟩

end Girth
