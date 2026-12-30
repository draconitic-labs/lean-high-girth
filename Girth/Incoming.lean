module

public import Girth.Host

/-! In a subgraph of the shift graph orient each edge by the consecutive
arcs it represents. Many incoming arcs with the same large successor set
would give a complete bipartite subgraph. -/

@[expose] public section

namespace Girth
open Finset
open scoped Classical

variable {α : Type} {R : α → α → Prop} {C s t : ℕ}

def Avoid (R : α → α → Prop) (s t : ℕ) : Prop :=
  ∀ X Y : Finset α, s ≤ #X → t ≤ #Y → (∀ u ∈ X, ∀ v ∈ Y, R u v) → False

variable [Fintype α] {F : Arc R → Arc R → Prop}

def large (F : Arc R → Arc R → Prop) (t : ℕ) (p : Arc R) :=
  t ≤ #(nbr F p univ)

def flagged (F : Arc R → Arc R → Prop) (t : ℕ) (x y : α) : Prop :=
  ∃ h : R x y, large F t ⟨(x,y), h⟩

noncomputable def incoming (F : Arc R → Arc R → Prop) (t : ℕ) (v : α) : Finset (Arc R) :=
  univ.filter (fun p => p.val.2 = v ∧ large F t p)

noncomputable def starts (R : α → α → Prop) (v : α) : Finset (Arc R) :=
  univ.filter (fun p => p.val.1 = v)

lemma starts_bound (h : degreeCap R C) (v : α) : #(starts R v) ≤ C := by
  refine le_trans (card_le_card_of_injOn (fun p => p.val.2) ?_ ?_) (h v)
  · intro p hp
    have h1 : p.val.1 = v := (mem_filter.mp hp).2
    exact mem_nbr.mpr ⟨mem_univ _, h1 ▸ p.property⟩
  · intro p hp q hq he
    have h1 : p.val.1 = v := (mem_filter.mp hp).2
    have h2 : q.val.1 = v := (mem_filter.mp hq).2
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) he)

lemma incoming_bound (h : degreeCap R C) (hs : 0 < s)
    (hf : ∀ ⦃p q⦄, F p q → step p q) (ha : Avoid F s t) (v : α) :
    #(incoming F t v) ≤ s * 2^C := by
  let X := incoming F t v
  let S := starts R v
  let f := fun p => nbr F p univ
  have maps : (X : Set (Arc R)).MapsTo f S.powerset := by
    intro p hp
    have he : p.val.2 = v := (mem_filter.mp hp).2.1
    apply mem_powerset.mpr
    intro q hq
    have hs : p.val.2 = q.val.1 := hf (mem_nbr.mp hq).2
    exact mem_filter.mpr ⟨mem_univ _, hs.symm.trans he⟩
  have few (Y : Finset (Arc R)) : #(X.filter fun p => f p = Y) ≤ s := by
    let T := X.filter fun p => f p = Y
    by_contra! hlt
    obtain ⟨p, hp⟩ := card_pos.mp (hs.trans hlt)
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    have ht : t ≤ #(f p) := (mem_filter.mp hp).2.2
    rw [he] at ht
    refine ha T Y hlt.le ht ?_
    intro a ha b hb
    have he' : f a = Y := (mem_filter.mp ha).2
    rw [← he'] at hb
    exact (mem_nbr.mp hb).2
  calc
    _ = ∑ Y ∈ S.powerset, #(X.filter fun p => f p = Y) :=
      card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _Y ∈ S.powerset, s := sum_le_sum fun _ _ => few _
    _ = s * 2^#S := by simp [mul_comm s]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (starts_bound h v))

lemma flagged_cap (h : degreeCap R C) (hs : 0 < s)
    (hf : ∀ ⦃p q⦄, F p q → step p q) (ha : Avoid F s t) :
    degreeCap (either (flagged F t)) (C + s * 2^C) := by
  intro v
  let X := incoming F t v
  let A := X.image (fun p => p.val.1)
  have sub : nbr (either (flagged F t)) v univ ⊆ nbr R v univ ∪ A := by
    intro u hu
    rcases (mem_nbr.mp hu).2 with ⟨hR, -⟩|⟨hR, hl⟩
    · exact mem_union_left _ (mem_nbr.mpr ⟨mem_univ _, hR⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨⟨(u,v),hR⟩,
        mem_filter.mpr ⟨mem_univ _, rfl, hl⟩, rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add (h v) (card_image_le.trans (incoming_bound h hs hf ha v))))

end Girth
