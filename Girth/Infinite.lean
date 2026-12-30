module

public import Girth.Transfer
public import Girth.Union

/-! A countable version with simultaneous bounds. The function d may
increase arbitrarily fast. Its value d(t) fixes the size of one part of
the complete bipartite graph forced by a subgraph needing over t+1 colors. -/

@[expose] public section

namespace Girth
open SimpleGraph

/-- The same graph works at every threshold t ≥ 2. -/
theorem thresholds (d : ℕ → ℕ) (hd : ∀ t, 0 < d t) :
    ∃ G : SimpleGraph ℕ, G.CliqueFree 3 ∧ G.chromaticNumber = ⊤ ∧
      ∀ t, 2 ≤ t → ∀ H : G.Subgraph,
        ¬ completeBipartiteGraph (Fin (d t)) (Fin t) ⊑ H.coe → H.coe.Colorable (t+1) := by
  obtain ⟨R, hs, ht, hh, hp⟩ := every_threshold d
  let G : SimpleGraph ℕ := {
    Adj := R
    symm := ⟨fun _ _ h => hs h⟩
    loopless := ⟨fun _ h => ht h h h⟩ }
  refine ⟨G, no_triangle G (fun _ _ _ h₁ h₂ h₃ => ht h₁ h₂ h₃), ?_, ?_⟩
  · by_contra h
    obtain ⟨n, ⟨c⟩⟩ := chromaticNumber_ne_top_iff_exists.mp h
    exact hh n ⟨c, fun _ _ he => c.valid he⟩
  · intro t ht H hf
    have hQ : Sym H.Adj := fun _ _ h => h.symm
    obtain ⟨c, hc⟩ := hp t ht H.Adj hQ (fun _ _ h => H.adj_sub h)
      (avoid_pull H (Function.Embedding.refl ℕ) (hd t) (by omega) hf)
    exact ⟨Coloring.mk (fun v => c v.val) fun {_ _} h => hc _ _ h⟩

/-- The infinite version of Erdős–Hajnal on a countable vertex set.
Extended girth counts a forest as having infinite girth. -/
theorem infinite_three :
    ∃ G : SimpleGraph ℕ, G.CliqueFree 3 ∧ G.chromaticNumber = ⊤ ∧
      ∀ H : G.Subgraph, 5 ≤ H.coe.egirth → H.coe.Colorable 3 := by
  obtain ⟨G, ht, hh, hp⟩ := thresholds (fun _ => 2) (fun _ => by decide)
  exact ⟨G, ht, hh, fun H hg => hp 2 le_rfl H (no_square_ext _ hg)⟩

end Girth
