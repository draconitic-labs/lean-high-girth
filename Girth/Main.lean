/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Girth.Transfer

/-!
# High-girth subgraphs and Erdős problem 108

We formalize the finite construction of Tung Nguyen and Bartosz Walczak,
*On the solution to the Erdős–Hajnal problem on high-girth high-chromatic
subgraphs*, arXiv:2609.40192, Theorems 1.3 and 1.5. These strengthen the
negative answer of Kohlmeyer and Kruer. The proofs below allow deletion
of arbitrary edges as well as vertices.
-/

@[expose] public section

universe u

namespace Girth

open SimpleGraph
open scoped Classical

/-- For positive s and t ≥ 2, arbitrarily high chromatic number is compatible
with (t+1)-colorability of every subgraph avoiding K_{s,t}. -/
theorem bipartite_bound (k s t : ℕ) (hs : 0 < s) (ht : 2 ≤ t) :
    ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      G.CliqueFree 3 ∧ k < G.chromaticNumber ∧
        ∀ H : G.Subgraph, ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ H.coe →
          H.coe.Colorable (t+1) := by
  obtain ⟨α, inst, R, hsR, htR, high, paint⟩ := shift_exists k s hs
  have hne : Nonempty α := by
    by_contra he
    have : IsEmpty α := not_nonempty_iff.mp he
    exact high ⟨isEmptyElim, fun u => isEmptyElim u⟩
  let G : SimpleGraph (ULift.{u} α) := {
    Adj := fun x y => R x.down y.down
    symm := ⟨fun _ _ hh => hsR hh⟩
    loopless := ⟨fun _ hh => htR hh hh hh⟩ }
  refine ⟨ULift.{u} α, inferInstance, inferInstance, G, ?_, ?_, ?_⟩
  · exact no_triangle G (fun _ _ _ h₁ h₂ h₃ => htR h₁ h₂ h₃)
  · apply lt_of_not_ge
    intro hc
    obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hc
    exact high ⟨fun u => c (.up u), fun u v h => c.valid h⟩
  · intro H ha
    let Q := fun a b : α => H.Adj (.up a) (.up b)
    have hQ : Sym Q := fun _ _ hh => H.symm.symm _ _ hh
    obtain ⟨c, hc⟩ := paint t ht Q hQ (fun _ _ hh => H.adj_sub hh)
      (avoid_pull H ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩ hs (by omega) ha)
    exact ⟨Coloring.mk (fun x => c x.val.down) fun {_ _} h => hc _ _ h⟩

/-- Nguyen–Walczak's three-color bound for subgraphs with no 4-cycle.
The exclusion is ordinary subgraph containment. -/
theorem square_free_bound (k : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      G.CliqueFree 3 ∧ k < G.chromaticNumber ∧
        ∀ H : G.Subgraph, ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ H.coe →
          H.coe.Colorable 3 :=
  bipartite_bound k 2 2 (by decide) (by decide)

/-- The same theorem with the forbidden subgraph written as a cycle. -/
theorem four_cycle_bound (k : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      G.CliqueFree 3 ∧ k < G.chromaticNumber ∧
        ∀ H : G.Subgraph, ¬ cycleGraph 4 ⊑ H.coe → H.coe.Colorable 3 := by
  obtain ⟨V, inst, hne, G, hcl, high, bound⟩ := square_free_bound.{u} k
  exact ⟨V, inst, hne, G, hcl, high, fun H h => bound H (fun hc =>
    h (square_contains_cycle _ hc))⟩

theorem girth_bound (k : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      G.CliqueFree 3 ∧ k < G.chromaticNumber ∧
        ∀ H : G.Subgraph, 5 ≤ H.coe.girth → H.coe.chromaticNumber ≤ 3 := by
  obtain ⟨V, inst, hne, G, hcl, high, bound⟩ := square_free_bound.{u} k
  refine ⟨V, inst, hne, G, hcl, high, fun H hg => ?_⟩
  exact (bound H (no_square _ hg)).chromaticNumber_le

end Girth

/- The statement below follows the Formal Conjectures Authors' file
FormalConjectures/ErdosProblems/108.lean (copyright 2025, Apache-2.0).
The proof and supporting development are new. -/
namespace Erdos108

/-- The statement from Formal Conjectures, Erdős problem 108. -/
theorem erdos_108 :
    ¬ ∀ r ≥ 4, ∀ k ≥ (2 : ℕ), ∃ (f : ℕ),
    ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V)
      (_hchro : f ≤ SimpleGraph.chromaticNumber G),
    ∃ (H : G.Subgraph), (SimpleGraph.girth H.coe ≥ r) ∧
    (SimpleGraph.chromaticNumber H.coe ≥ k) := by
  intro h
  obtain ⟨f, hf⟩ := h 5 (by decide) 4 (by decide)
  obtain ⟨V, _, hne, G, -, high, hsmall⟩ := Girth.girth_bound.{u} f
  obtain ⟨H, hg, h4⟩ := hf V G hne high.le
  have : (4 : ℕ∞) ≤ 3 := h4.trans (hsmall H hg)
  norm_num at this

end Erdos108
