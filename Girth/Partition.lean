module

public import Girth.Edges

/-! The degree argument in Nguyen and Walczak, Lemma 5.1.
The small part Z absorbs all error terms in the three incidence counts. -/

@[expose] public section

namespace Girth
open Finset
open scoped Classical

variable {α : Type} {Q R : α → α → Prop} {X Y Z U W : Finset α} {Δ : ℕ}

noncomputable def hits (Q : α → α → Prop) (X Y : Finset α) :=
  X.filter (fun x => ∃ y ∈ Y, Q x y)

@[simp] lemma mem_hits {x : α} :
    x ∈ hits Q X Y ↔ x ∈ X ∧ ∃ y ∈ Y, Q x y := mem_filter

lemma low_arithmetic {x y z w b u a : ℕ} (h0 : z ≤ a) (h1 : 10*a < u)
    (hu : u ≤ x+y+z) (hb : 10*b ≤ 11*x)
    (hy : 3*y ≤ x+a) (hw : 3*w ≤ b+w+a) (hx : 3*x ≤ 2*b+w+a) : False := by
  omega

lemma low_partition [Fintype α] (hs : Sym Q)
    (hsub : ∀ ⦃u v⦄, Q u v → either R u v)
    (hd : ∀ u, #(nbr Q u univ) ≤ Δ) (hΔ : 0 < Δ)
    (hu : U ⊆ X ∪ Y ∪ Z) (hx : X ⊆ U) (hy : Y ⊆ U)
    (hsp : 10 * #(edges R X X) ≤ 11 * #X)
    (hst : Stable Q Y) (hone : ∀ u ∈ X, #(nbr Q u Y) ≤ 1)
    (hw : Stable Q (hits Q X Y)) (hsz : 10 * (Δ * #Z) < #U) :
    ∃ u ∈ U, #(nbr Q u U) < 3 := by
  by_contra! h
  let W := hits Q X Y
  have hwx : W ⊆ X := filter_subset _ _
  have lo (S : Finset α) (hS : S ⊆ U) :
      3 * #S ≤ #(edges Q S X) + #(edges Q S Y) + #(edges Q S Z) :=
    (edges_lower fun u hu => h u (hS hu)).trans (edges_cut Q S hu)
  have small (S : Finset α) : #(edges Q S Z) ≤ Δ * #Z :=
    (edges_flip hs _ _).trans (edges_upper fun z _ =>
      (card_le_card (nbr_mono (subset_univ S))).trans (hd z))
  have hyy : #(edges Q Y Y) = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨ha, hb, he⟩ := mem_edges.mp hp
    exact hst _ ha _ hb he
  have hwy : #(edges Q W Y) ≤ #W := by
    simpa using edges_upper (S := W) (R := Q) (T := Y) (fun x hx => hone x (hwx hx))
  have hxy : #(edges Q X Y) ≤ #W := by
    refine le_trans (card_le_card ?_) hwy
    intro p hp
    obtain ⟨ha, hb, he⟩ := mem_edges.mp hp
    exact mem_edges.mpr ⟨mem_hits.mpr ⟨ha, _, hb, he⟩, hb, he⟩
  have hyx := (edges_flip hs Y X).trans (hxy.trans (card_le_card hwx))
  have hw1 := edges_once hsub hwx hw
  have hx1 := edges_twice hsub X
  have hut := (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  refine low_arithmetic (Nat.le_mul_of_pos_left #Z hΔ) hsz hut hsp ?_ (w := #W) ?_ ?_
  · have := lo Y hy
    have := small Y
    omega
  · have := lo W (hwx.trans hx)
    have := small W
    omega
  · have := lo X hx
    have := small X
    omega

lemma paint_three [Fintype α] (hs : Sym Q) (h0 : ∀ u, ¬Q u u)
    (h : ∀ U : Finset α, U.Nonempty → ∃ u ∈ U, #(nbr Q u U) < 3) :
    Paint Q (Fin 3) := by
  refine greedy h0 (fun _ => univ) fun S hS => ?_
  obtain ⟨u, hu, hlt⟩ := h S hS
  refine ⟨u, hu, fun _ _ hh => hs hh, ?_⟩
  rw [card_univ, Fintype.card_fin]
  refine lt_of_le_of_lt (card_le_card ?_) hlt
  intro v hv
  exact mem_nbr.mpr ⟨(mem_nbr.mp hv).1, (mem_nbr.mp hv).2.1⟩

end Girth
