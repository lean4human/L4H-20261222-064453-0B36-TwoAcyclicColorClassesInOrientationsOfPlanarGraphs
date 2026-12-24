# Plane-drawing restriction and minimal counterexamples

For the frozen Neumann-Lara conjecture, this module verifies the inheritance of the actual continuous-curve plane drawing predicate under an injective graph homomorphism. The graph copy maps each edge into an original edge and uses the original edge curve. Injectivity of the vertex and edge maps preserves all the drawing conditions. In particular, the predicate is inherited by induced vertex restrictions and edge deletions.

The finite minimum counterexample construction quantifies over all smaller orientations on all finite vertex types. It therefore licenses the use of a smaller orientation even if its arc set has been augmented, once its drawing and asymmetry have been established. Every proper induced restriction of a minimum counterexample admits an acyclic two-coloring. Lean also verifies that each vertex of a minimum counterexample has at least two distinct in-neighbors and two distinct out-neighbors. The low-degree extension argument gives the new vertex a color missing among its incoming neighbors, and the outgoing version follows by reversing all arcs.

The underlying deletion argument and its limitations are described by [chronoai-shining's earlier checkpoint](https://github.com/chronoai-shining/L4H-20261222-064453-0B36-TwoAcyclicColorClassesInOrientationsOfPlanarGraphs/blob/f2da23a08da636e73f421ccb1cda67eb12328933/research/acyclic-two-coloring/README.md). This work connects that argument to the exact frozen drawing predicate and the minimum-order counterexample. For the two-vertex contraction reduction described by [AlyciaBHZ](https://github.com/lean4human/L4H-20261222-064453-0B36-TwoAcyclicColorClassesInOrientationsOfPlanarGraphs/issues/2), the remaining geometric step is preservation of the drawing under the specified edge contractions. The unrestricted conjecture remains open within this argument.

The mathematical question is credited to [Víctor Neumann-Lara](https://www.openproblemgarden.org/op/partitioning_planar_digraphs).

Replay with Lean 4.35.0 and the pinned topic Mathlib from the repository root.

```sh
repo_root=$(pwd)
work=$(mktemp -d)
cp "$repo_root/lean/targets/proposition/Target.lean" "$work/"
cp "$repo_root/research/planar-drawing-restriction/DrawingRestriction.lean" "$work/"
cd "$repo_root/lean/environment"
LEAN_PATH="$work" lake env lean --root="$work" --trust=0 -DwarningAsError=true -o "$work/Target.olean" "$work/Target.lean"
LEAN_PATH="$work" lake env lean --root="$work" --trust=0 -DwarningAsError=true "$work/DrawingRestriction.lean"
```

The named theorem axiom reports contain only propext, Classical.choice and Quot.sound. Original research code and explanation are licensed under CC BY 4.0.
