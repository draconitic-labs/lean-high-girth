module

public import Girth.Shift
public import Girth.Partition

/-! Construction of the ordered host. Every subgraph of bounded maximum
degree has a vertex of degree at most two in every nonempty induced subgraph. -/

@[expose] public section

namespace Girth
open Finset
open scoped Classical

variable {C Δ : ℕ} {n : Fin C → ℕ} {Γ : Fin C → Fin C → Prop}
  {w : Draw n} {Q : Vertex n → Vertex n → Prop}

lemma separator (h : Scales (20*Δ) n) (hc : 0 < C) (hΔ : 0 < Δ)
    (U : Finset (Vertex n)) (hu : U.Nonempty) :
    ∃ i, #U ≤ 20*Δ * n i ∧ 10 * (Δ * #(U.filter (fun u => i < u.1))) < #U := by
  let I := univ.filter (fun i : Fin C => #U ≤ 10 * (Δ * #(tail n i)))
  have hi : I.Nonempty := by
    let z : Fin C := ⟨0, hc⟩
    have sub : U ⊆ tail n z := fun u _ => mem_tail.mpr (Nat.zero_le u.1.val)
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, (card_le_card sub).trans
      ((Nat.le_mul_of_pos_left _ hΔ).trans (Nat.le_mul_of_pos_left _ (by decide)))⟩⟩
  obtain ⟨i, hi, hm⟩ := exists_max_image I Fin.val hi
  refine ⟨i, ?_, ?_⟩
  · refine (mem_filter.mp hi).2.trans ?_
    calc
      _ ≤ 10 * (Δ * (2 * n i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h.tail_bound i))
      _ = _ := by ring
  · by_contra! he
    have hz : 0 < #(U.filter (fun u => i < u.1)) := by
      by_contra! hz'
      have := card_pos.mpr hu
      rw [Nat.eq_zero_of_le_zero hz', mul_zero, mul_zero] at he
      omega
    obtain ⟨v, hv⟩ := card_pos.mp hz
    let j : Fin C := ⟨i.val+1, Nat.lt_of_le_of_lt (mem_filter.mp hv).2 v.1.isLt⟩
    have sub : U.filter (fun u => i < u.1) ⊆ tail n j :=
      fun _ hx => mem_tail.mpr (mem_filter.mp hx).2
    have hj : j ∈ I := mem_filter.mpr ⟨mem_univ _,
      he.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card sub)))⟩
    exact (Nat.not_succ_le_self _) (hm j hj)

lemma link_out (Γ : Fin C → Fin C → Prop) (w : Draw n) (u : Vertex n) :
    #(nbr (link Γ w) u univ) ≤ C := by
  refine le_trans ?_ (show #(univ : Finset (Fin C)) ≤ C by simp)
  refine card_le_card_of_injOn Sigma.fst (fun _ _ => mem_univ _) ?_
  intro v hv z hz he
  have h1 := (mem_nbr.mp hv).2.2.2
  have h2 := (mem_nbr.mp hz).2.2.2
  rw [he] at h1
  exact h1.symm.trans h2

lemma prefix_bound {K : ℕ} (hs : sparse K w) (i : Fin C) (X : Finset (Vertex n))
    (hx : #X ≤ K * n i) (hb : ∀ u ∈ X, u.1 < i) :
    10 * #(edges (link Γ w) X X) ≤ 11 * #X := by
  let E := edges (link Γ w) X X
  let f := fun p : Vertex n × Vertex n => (p.1, p.2.1)
  have hinj : Set.InjOn f E := by
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    dsimp at ha hb
    subst c
    have h1 : w (a,b.1) = b := (mem_edges.mp hp).2.2.2.2
    have h2 : w (a,d.1) = d := (mem_edges.mp hq).2.2.2.2
    rw [hb] at h1
    rw [h1.symm.trans h2]
  rw [← (card_image_iff.mpr hinj)]
  refine hs i X hx _ ?_ ?_
  · intro s h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨(mem_edges.mp hp).1, mem_univ _⟩
  · intro s h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    obtain ⟨-, hv, -, -, hw⟩ := mem_edges.mp hp
    exact ⟨hb _ hv, hw.symm ▸ hv⟩

lemma host_low (h : Scales (20*Δ) n) (hc : 0 < C) (hΔ : 0 < Δ)
    (ht : TriFree Γ) (hsp : sparse (20*Δ) w) (hs : Sym Q)
    (hsub : ∀ ⦃u v⦄, Q u v → either (link Γ w) u v)
    (hd : ∀ u, #(nbr Q u univ) ≤ Δ)
    (U : Finset (Vertex n)) (hu : U.Nonempty) :
    ∃ u ∈ U, #(nbr Q u U) < 3 := by
  obtain ⟨i, hsize, hz⟩ := separator h hc hΔ U hu
  let X := U.filter (fun u => u.1 < i)
  let Y := U.filter (fun u => u.1 = i)
  let Z := U.filter (fun u => i < u.1)
  have hx : X ⊆ U := filter_subset _ _
  have hy : Y ⊆ U := filter_subset _ _
  have xy (u v : Vertex n) (hu : u ∈ X) (hv : v ∈ Y) (he : Q u v) :
      Γ u.1 i ∧ w (u,i) = v := by
    have h1 : u.1 < i := (mem_filter.mp hu).2
    have h2 : v.1 = i := (mem_filter.mp hv).2
    rcases hsub he with ⟨-, hΓ, hw⟩|⟨hl, -⟩
    · rw [← h2]; exact ⟨hΓ, hw⟩
    · exact False.elim ((h1.trans_eq h2.symm).not_ge hl.le)
  refine low_partition hs hsub hd hΔ (X := X) (Y := Y) (Z := Z) ?_ hx hy
    (prefix_bound hsp i X ((card_le_card hx).trans hsize) (fun _ h => (mem_filter.mp h).2))
    ?_ ?_ ?_ hz
  · intro u hu
    simp only [X, Y, Z, mem_union, mem_filter, hu, true_and]
    rcases lt_trichotomy u.1 i with he|he|he
    · exact .inl (.inl he)
    · exact .inl (.inr he)
    · exact .inr he
  · intro u hu v hv he
    have h1 : u.1 = i := (mem_filter.mp hu).2
    have h2 : v.1 = i := (mem_filter.mp hv).2
    rcases hsub he with ⟨hlt, -⟩|⟨hlt, -⟩ <;> simp [h1, h2] at hlt
  · intro u hu
    refine card_le_one.mpr ?_
    intro v hv z hz'
    obtain ⟨hv1, hv2⟩ := mem_nbr.mp hv
    obtain ⟨hz1, hz2⟩ := mem_nbr.mp hz'
    exact (xy u v hu hv1 hv2).2.symm.trans (xy u z hu hz1 hz2).2
  · intro u hu v hv he
    obtain ⟨hu, y, hy1, hy2⟩ := mem_hits.mp hu
    obtain ⟨hv, z, hz1, hz2⟩ := mem_hits.mp hv
    have ha := (xy u y hu hy1 hy2).1
    have hb := (xy v z hv hz1 hz2).1
    rcases hsub he with h1|h1
    · exact ht h1.2.1 hb ha
    · exact ht h1.2.1 ha hb


def degreeCap {α : Type} [Fintype α] (R : α → α → Prop) (Δ : ℕ) : Prop :=
  ∀ u, #(nbr R u univ) ≤ Δ

def tame {α : Type} [Fintype α] (R : α → α → Prop) (Δ : ℕ) : Prop :=
  ∀ Q : α → α → Prop, Sym Q → (∀ ⦃u v⦄, Q u v → either R u v) →
    degreeCap Q Δ → Paint Q (Fin 3)

/-- The size of the out-neighborhood can be bounded first. The host can
then accommodate any prescribed maximum degree depending on that bound. -/
theorem host (q : ℕ) (hq : 0 < q) (D : ℕ → ℕ) (hd : ∀ C, 0 < C → 0 < D C) :
    ∃ (α : Type) (_ : Fintype α) (R : α → α → Prop) (r : α → ℕ) (C : ℕ),
      Up R r ∧ degreeCap R C ∧ tame R (D C) ∧ ¬ Paint R (Fin q) := by
  obtain ⟨C, Γ, hc, ht, hΓ⟩ := template q hq
  have hΔ := hd C hc
  obtain ⟨n, hn⟩ := scales_exist C (20 * D C) (by positivity)
  obtain ⟨w, -, hs, hh⟩ := good_draw hn hc hq hΓ
  refine ⟨Vertex n, inferInstance, link Γ w, fun u => u.1.val, C,
    fun _ _ h => h.1, link_out Γ w, ?_, hh⟩
  intro Q hsym hsub hdeg
  apply paint_three hsym _ (host_low hn hc hΔ ht hs hsym hsub hdeg)
  intro u hu
  rcases hsub hu with e|e <;> exact lt_irrefl _ e.1

end Girth
