module

public import Girth.Count

/-! Finite layers and the separated scales used to choose their sizes. -/

@[expose] public section

namespace Girth
open Finset

variable {C K : ℕ}

abbrev Vertex (n : Fin C → ℕ) := Σ i : Fin C, Fin (n i)
abbrev Slot (n : Fin C → ℕ) := Vertex n × Fin C
abbrev Draw (n : Fin C → ℕ) := Slot n → Vertex n

def layer (n : Fin C → ℕ) (i : Fin C) : Finset (Vertex n) :=
  univ.filter (fun u => u.1 = i)

@[simp] lemma mem_layer {n : Fin C → ℕ} {u : Vertex n} {i : Fin C} :
    u ∈ layer n i ↔ u.1 = i := by simp [layer]

@[simp] lemma card_layer (n : Fin C → ℕ) (i : Fin C) :
    #(layer n i) = n i := by
  have hh : layer n i = univ.image (fun v : Fin (n i) => Sigma.mk i v) := by
    ext ⟨j, v⟩
    simp only [mem_layer, mem_image, mem_univ, true_and]
    constructor
    · rintro rfl
      exact ⟨v, rfl⟩
    · rintro ⟨y, h⟩
      exact (congrArg Sigma.fst h).symm
  rw [hh, card_image_of_injective _ (by
    intro a b h
    cases h
    rfl), card_univ, Fintype.card_fin]

def tail (n : Fin C → ℕ) (i : Fin C) : Finset (Vertex n) :=
  univ.filter (fun u => i ≤ u.1)

@[simp] lemma mem_tail {n : Fin C → ℕ} {u : Vertex n} {i : Fin C} :
    u ∈ tail n i ↔ i ≤ u.1 := by simp [tail]

def choices (n : Fin C → ℕ) (s : Slot n) : Finset (Vertex n) := layer n s.2

noncomputable def draws (n : Fin C → ℕ) : Finset (Draw n) :=
  Fintype.piFinset (choices n)

structure Scales (K : ℕ) (n : Fin C → ℕ) : Prop where
  big : ∀ i, C ≤ n i
  sep : ∀ i j, i < j → C * n j ≤ n i
  room : ∀ i, ∃ P : ℕ, (∀ j, j < i → P ≤ n j) ∧ K * n i ≤ P ∧
    ((8*C+1) * 2^C * 3 * Fintype.card (Vertex n))^10 * (K * n i) ≤ P^11

variable {n : Fin C → ℕ}

lemma Scales.size_pos (h : Scales K n) (i : Fin C) : 0 < n i :=
  (Nat.zero_le i.val).trans_lt i.isLt |>.trans_le (h.big i)

lemma Scales.draws_ne (h : Scales K n) : (draws n).Nonempty := by
  have hh (s : Slot n) : (choices n s).Nonempty :=
    card_pos.mp (by simpa [choices] using h.size_pos s.2)
  choose w hw using hh
  exact ⟨w, Fintype.mem_piFinset.mpr hw⟩

lemma Scales.tail_bound (h : Scales K n) (i : Fin C) : #(tail n i) ≤ 2 * n i := by
  let Z := fun j => if i < j then layer n j else ∅
  have sub : tail n i ⊆ layer n i ∪ univ.biUnion Z := by
    intro u hu
    rcases (mem_tail.mp hu).eq_or_lt with he|hl
    · exact mem_union_left _ (mem_layer.mpr he.symm)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u.1, mem_univ _, by simp [Z, hl]⟩)
  have hsmall : #(univ.biUnion Z) ≤ n i := by
    apply card_biUnion_le.trans
    apply Nat.le_of_mul_le_mul_left _ (show 0 < C from Nat.zero_lt_of_lt i.isLt)
    rw [mul_sum]
    calc
      _ ≤ ∑ _j : Fin C, n i := by
        refine sum_le_sum fun j _ => ?_
        by_cases hij : i < j
        · simpa [Z, hij] using h.sep i j hij
        · simp [Z, hij]
      _ = _ := by simp
  calc
    _ ≤ #(layer n i) + #(univ.biUnion Z) := (card_le_card sub).trans (card_union_le _ _)
    _ ≤ 2 * n i := by rw [card_layer, two_mul]; exact Nat.add_le_add_left hsmall _


/-- Layer sizes decrease by at least a factor D at each step. Their exponents
are spaced so a tenth-power union bound can use the same total size throughout. -/
lemma scales_exist (C K : ℕ) (hK : 0 < K) : ∃ n : Fin C → ℕ, Scales K n := by
  let b := (8*C+1) * 2^C * 3
  let D := b * C * K + C + K + 2
  let L := 11^C
  let n := fun i : Fin C => D^(L - 11^i.val)
  have hD : 0 < D := by dsimp [D]; omega
  have hC : C ≤ D := by dsimp [D]; omega
  have hk : K ≤ D := by dsimp [D]; omega
  have he (i : Fin C) : 11^i.val < L :=
    Nat.pow_lt_pow_right (by decide : 1 < 11) i.isLt
  have hpos (j : ℕ) : 0 < 11^j := by positivity
  have hd (a z : ℕ) (h : a < z) (hz : z ≤ L) :
      D * D^(L-z) ≤ D^(L-a) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hD (by omega)
  refine ⟨n, ?_, ?_, ?_⟩
  · intro i
    exact hC.trans (by simpa using
      (Nat.pow_le_pow_right hD (show 1 ≤ L - 11^i.val by have := he i; omega)))
  · intro i j hij
    exact (Nat.mul_le_mul_right _ hC).trans
      (hd _ _ (Nat.pow_lt_pow_right (by decide : 1 < 11) hij) (he j).le)
  intro i
  let t := 11^i.val / 11
  have ht : t < 11^i.val := Nat.div_lt_self (hpos i.val) (by decide)
  have ht' : 11 * t ≤ 11^i.val := Nat.mul_div_le _ _
  have hi := he i
  refine ⟨D^(L-t), ?_, (Nat.mul_le_mul_right _ hk).trans (hd _ _ ht hi.le), ?_⟩
  · intro j hj
    have hji : 11^j.val ≤ t := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 11)).mpr
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hj
    exact Nat.pow_le_pow_right hD (Nat.sub_le_sub_left hji L)
  have hsize : Fintype.card (Vertex n) ≤ C * D^(L-1) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _j : Fin C, D^(L-1) := by
        refine sum_le_sum fun j _ => ?_
        rw [Fintype.card_fin]
        exact Nat.pow_le_pow_right hD (Nat.sub_le_sub_left (hpos j.val) L)
      _ = _ := by simp
  have htot : b * Fintype.card (Vertex n) * K ≤ D^L := by
    calc
      _ ≤ b * (C * D^(L-1)) * K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b hsize)
      _ = b * C * K * D^(L-1) := by ring
      _ ≤ D * D^(L-1) := Nat.mul_le_mul_right _ (by dsimp [D]; omega)
      _ = D^L := by rw [← pow_succ', Nat.sub_add_cancel (hpos C)]
  change (b * Fintype.card (Vertex n))^10 * (K * n i) ≤ _
  calc
    _ ≤ (b * Fintype.card (Vertex n))^10 * (K^10 * n i) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ (by simpa using
        (Nat.pow_le_pow_right hK (show 1 ≤ 10 by decide)))
    _ = (b * Fintype.card (Vertex n) * K)^10 * n i := by simp only [mul_pow, mul_assoc]
    _ ≤ (D^L)^10 * n i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left htot _)
    _ ≤ _ := by
      dsimp only [n]
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right hD (by omega)

end Girth
