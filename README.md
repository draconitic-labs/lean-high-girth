# Four-cycle-free subgraphs of graphs with high chromatic number

For every natural number $k$ there is a **finite triangle-free graph** requiring more than $k$ colors in which every subgraph with no four-cycle is 3-colorable. The subgraph may omit any vertices and edges. This answers [Erdős problem 108](https://www.erdosproblems.com/108) in the negative. Taking girth at least five and asking for four colors already fails.

This Lean 4 development follows [Tung Nguyen and Bartosz Walczak, Theorems 1.3 and 1.5](https://arxiv.org/abs/2609.40192v2). Their three-color bound strengthens the [original six-color counterexample by Kohlmeyer and Kruer](https://jenwin.io/papers/erdos108-arc-graphs.pdf). The formalization uses a finite counting argument and gives a simultaneous version on the natural numbers.

## Theorems

| Declaration | Content |
| --- | --- |
| [`Erdos108.erdos_108`](Girth/Main.lean#L102) | The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/108.lean) in every universe |
| [`Girth.four_cycle_bound`](Girth/Main.lean#L78) | The finite result using Mathlib's `cycleGraph 4` |
| [`Girth.bipartite_bound`](Girth/Main.lean#L41) | For $s>0$ and $t≥2$, every $K_{s,t}$-free subgraph of the example is $(t+1)$-colorable |
| [`Girth.infinite_three`](Girth/Infinite.lean#L37) | One triangle-free graph on $ℕ$ with infinite chromatic number, all of whose subgraphs of extended girth at least five are 3-colorable |
| [`Girth.thresholds`](Girth/Infinite.lean#L16) | For any positive function $d$, one triangle-free graph of infinite chromatic number on $ℕ$ forces $K_{d(t),t}$ in every subgraph requiring more than $t+1$ colors, simultaneously for all $t≥2$ |

The three-color girth conclusion follows by taking $d(2)=2$. Extended girth assigns infinity to acyclic graphs. The [finite problem statement](Girth/Main.lean#L102) uses Mathlib's natural-valued girth, which assigns zero to acyclic graphs.

## How the construction works

1. [Shift](Girth/Shift.lean) gives a finite triangle-free template. If its vertices carry $q$ labels, some vertex has at least $6q^2$ later neighbors of its own label. Otherwise a second coordinate, chosen greedily in reverse order, would color the template with too few colors.
2. [Layers](Girth/Layers.lean) replaces template vertex $i$ by a set of size $D^{11^C - 11^i}$, where $C$ is the number of layers. From each vertex choose one target in each later neighboring layer. [Sparse](Girth/Sparse.lean) and [Dense](Girth/Dense.lean) count the choices that fail either of two requirements. Each exceptional set occupies at most a quarter of the product space. Thus one host resists a $q$-coloring while keeping all sufficiently small sets in the earlier layers sparse.
3. [Partition](Girth/Partition.lean) and [Host](Girth/Host.lean) show that every subgraph of the host of suitably bounded maximum degree is 2-degenerate. The crucial saving is that earlier vertices touching the middle layer form an independent set. Each edge incident to this set is counted just once.
4. Pass to the graph of consecutive arcs. In a subgraph avoiding $K_{s,t}$, [mark each arc](Girth/Incoming.lean) having at least $t$ successors. Too many marked arcs ending at the same vertex would share a successor set, giving a forbidden complete bipartite graph. Thus the marked edges of the host can be 3-colored. [Color](Girth/Color.lean) assigns each marked arc the color at its endpoint and leaves $t$ choices for each unmarked arc.
5. For the countable version, [trim](Girth/Trim.lean) component $k$ until its chromatic number is exactly $k+1$. Choose its forbidden part size greater than every $d(t)$ with $t<k$. Larger thresholds already hold by the color bound on the whole component. A [disjoint union](Girth/Union.lean) now works at all thresholds.

## Reproduce the proof

The toolchain and Mathlib are pinned to v4.36.0. With [Elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --fresh -v Girth
```

[`Audit.lean`](Audit.lean) prints the axiom dependencies of all 81 lemmas and theorems. Only `propext`, `Classical.choice` and `Quot.sound` occur. The last command replays the library and its imports in a fresh kernel environment.

The statement of `Erdos108.erdos_108` is adapted from the Formal Conjectures Authors' Apache-2.0 source. The proof and auxiliary modules are independent work. See [LICENSE](LICENSE).
