module

public import Girth.Color
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-! Transfer to arbitrary (including non-spanning) simple subgraphs in mathlib. -/

@[expose] public section

universe u

namespace Girth
open Finset SimpleGraph
open scoped Classical

variable {α : Type} {V : Type u} {G : SimpleGraph V} {s t : ℕ}

lemma avoid_pull (H : G.Subgraph) (e : α ↪ V) (hs : 0 < s) (ht : 0 < t)
    (ha : ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ H.coe) :
    Avoid (fun u v : α => H.Adj (e u) (e v)) s t := by
  intro X Y hx hy hxy
  obtain ⟨A, hA, hAs⟩ := exists_subset_card_eq hx
  obtain ⟨B, hB, hBt⟩ := exists_subset_card_eq hy
  obtain ⟨x, hx⟩ := card_pos.mp (hs.trans_le hx)
  obtain ⟨y, hy⟩ := card_pos.mp (ht.trans_le hy)
  let f : A ↪ H.verts := {
    toFun := fun a => ⟨e a.val, H.edge_vert (hxy _ (hA a.property) y hy)⟩
    inj' := fun a b he => Subtype.ext (e.injective (congrArg Subtype.val he)) }
  let g : B ↪ H.verts := {
    toFun := fun b => ⟨e b.val, H.edge_vert (hxy x hx _ (hB b.property)).symm⟩
    inj' := fun a b he => Subtype.ext (e.injective (congrArg Subtype.val he)) }
  apply ha
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨univ.map f, univ.map g, by simp [hAs], by simp [hBt], ?_⟩
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := mem_map.mp hb
  exact hxy _ (hA i.property) _ (hB j.property)

lemma no_triangle (G : SimpleGraph V)
    (ht : ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj x z → False) :
    G.CliqueFree 3 := by
  by_contra hcl
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 3).mp hcl
  have e (i j : Fin 3) (h : i ≠ j) : G.Adj (f i) (f j) :=
    f.toHom.map_adj (by simpa using h)
  exact ht (e 0 1 (by decide)) (e 1 2 (by decide)) (e 0 2 (by decide))

lemma square_contains_cycle (G : SimpleGraph V) :
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G → cycleGraph 4 ⊑ G := by
  rintro ⟨f⟩
  let a := f (.inl 0)
  let b := f (.inl 1)
  let c := f (.inr 0)
  let d := f (.inr 1)
  have hab : a ≠ b := f.injective.ne (by decide)
  have hcd : c ≠ d := f.injective.ne (by decide)
  have hac : G.Adj a c := f.toHom.map_adj (by simp)
  have hbc : G.Adj b c := f.toHom.map_adj (by simp)
  have had : G.Adj a d := f.toHom.map_adj (by simp)
  have hbd : G.Adj b d := f.toHom.map_adj (by simp)
  let p : G.Walk a a :=
    .cons hac (.cons hbc.symm (.cons hbd (.cons had.symm .nil)))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    simp [p, Walk.isPath_def, hab.symm, hcd, hac.ne.symm, hbc.ne.symm, had.ne.symm, hbd.ne]
  exact (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a, p, hp, rfl⟩

lemma no_square_ext (G : SimpleGraph V) (hg : 5 ≤ G.egirth) :
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G := by
  intro hc
  obtain ⟨u, p, hp, hl⟩ := (cycleGraph_isContained_iff (by decide : 2 < 4)).mp
    (square_contains_cycle G hc)
  have h4 : G.egirth ≤ 4 := by simpa [hl] using hp.egirth_le_length
  have : (5 : ℕ∞) ≤ 4 := hg.trans h4
  norm_num at this

lemma no_square (G : SimpleGraph V) (hg : 5 ≤ G.girth) :
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G :=
  no_square_ext G (le_trans (by exact_mod_cast hg) natCast_girth_le_egirth)

end Girth
