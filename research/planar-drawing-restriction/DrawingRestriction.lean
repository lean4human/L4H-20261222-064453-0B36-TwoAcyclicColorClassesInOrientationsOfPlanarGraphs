import Target
import Mathlib.Combinatorics.SimpleGraph.Copy

/-- The exact plane-drawing predicate in the admitted target is hereditary
under injective graph homomorphisms. -/
theorem hasPlaneDrawing_of_copy {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H.Copy G) (h : HasPlaneDrawing G) : HasPlaneDrawing H := by
  obtain ⟨p, a, hp, ha, hend, hv, he⟩ := h
  refine ⟨p ∘ f, fun e => a (f.mapEdgeSet e), hp.comp f.injective, ?_, ?_, ?_, ?_⟩
  · intro e
    exact ha (f.mapEdgeSet e)
  · intro e
    have h := hend (f.mapEdgeSet e)
    change Sym2.map p (Sym2.map f e.val) = _ at h
    rw [Sym2.map_map] at h
    exact h
  · intro e t ht hu v
    exact hv (f.mapEdgeSet e) t ht hu (f v)
  · intro e e' hne t u ht ht' hu hu'
    exact he (f.mapEdgeSet e) (f.mapEdgeSet e') (fun h => hne (f.mapEdgeSet.injective h))
      t u ht ht' hu hu'

/-- Restriction to a subset preserves the plane drawing used by the frozen target. -/
theorem hasPlaneDrawing_induce {V : Type} (G : SimpleGraph V) (S : Set V)
    (h : HasPlaneDrawing G) : HasPlaneDrawing (G.induce S) := by
  let f : (G.induce S).Copy G :=
    ⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩
  exact hasPlaneDrawing_of_copy f h

/-- Edge deletion also preserves that exact drawing predicate. -/
theorem hasPlaneDrawing_of_le {V : Type} {G H : SimpleGraph V}
    (hGH : H ≤ G) (hG : HasPlaneDrawing G) : HasPlaneDrawing H := by
  let f : H.Copy G := ⟨⟨id, fun h => hGH h⟩, Function.injective_id⟩
  exact hasPlaneDrawing_of_copy f hG

#print axioms hasPlaneDrawing_of_copy
#print axioms hasPlaneDrawing_induce
#print axioms hasPlaneDrawing_of_le

/-- The restriction of the original digraph to a given vertex subset. -/
def restrictDigraph {V : Type} (D : Digraph V) (S : Set V) : Digraph S :=
  ⟨fun x y => D.Adj x.val y.val⟩

theorem fromRel_restrictDigraph {V : Type} (D : Digraph V) (S : Set V) :
    SimpleGraph.fromRel (restrictDigraph D S).Adj =
      (SimpleGraph.fromRel D.Adj).induce S := by
  ext x y
  simp only [SimpleGraph.fromRel_adj, SimpleGraph.induce_adj, restrictDigraph,
    Ne]
  rw [Subtype.ext_iff]

theorem planar_restriction {V : Type} {D : Digraph V} (S : Set V)
    (h : HasPlaneDrawing (SimpleGraph.fromRel D.Adj)) :
    HasPlaneDrawing (SimpleGraph.fromRel (restrictDigraph D S).Adj) := by
  rw [fromRel_restrictDigraph]
  exact hasPlaneDrawing_induce _ S h

def HasAcyclicTwoColoring {V : Type} (D : Digraph V) : Prop :=
  ∃ c : V → Fin 2, ∀ i, AcyclicClass D {x | c x = i}

def IsBadPlanarOrientation {V : Type} (D : Digraph V) : Prop :=
  (∀ x y, D.Adj x y → ¬ D.Adj y x) ∧
    HasPlaneDrawing (SimpleGraph.fromRel D.Adj) ∧ ¬ HasAcyclicTwoColoring D

private def BadOrder (n : ℕ) : Prop :=
  ∃ (V : Type) (inst : Fintype V) (D : Digraph V),
    @Fintype.card V inst = n ∧ IsBadPlanarOrientation D

/-- Failure of the frozen target implies a minimum finite counterexample.
The minimum is taken over all planar orientations, allowing different
vertex types and arc sets. -/
theorem minimal_bad_planar_orientation (h : ¬ wishpool_target_prop) :
    ∃ (V : Type) (inst : Fintype V) (D : Digraph V),
      IsBadPlanarOrientation D ∧
      ∀ (W : Type) [instW : Fintype W] (E : Digraph W),
        @Fintype.card W instW < @Fintype.card V inst →
        (∀ x y, E.Adj x y → ¬ E.Adj y x) →
        HasPlaneDrawing (SimpleGraph.fromRel E.Adj) → HasAcyclicTwoColoring E := by
  classical
  have hex : ∃ n, BadOrder n := by
    unfold wishpool_target_prop at h
    push Not at h
    obtain ⟨V, inst, D, asym, plane, fails⟩ := h
    refine ⟨@Fintype.card V inst, V, inst, D, rfl, asym, plane, ?_⟩
    rintro ⟨c, hc⟩
    obtain ⟨i, hi⟩ := fails c
    exact hi (hc i)
  obtain ⟨V, inst, D, hcard, hbad⟩ := Nat.find_spec hex
  refine ⟨V, inst, D, hbad, ?_⟩
  intro W instW E hlt hasym hplane
  by_contra noColor
  have hSmall : BadOrder (@Fintype.card W instW) :=
    ⟨W, instW, E, rfl, hasym, hplane, noColor⟩
  have : Nat.find hex ≤ @Fintype.card W instW := Nat.find_min' hex hSmall
  omega

/-- Every proper induced vertex subset of a minimum-order counterexample
can be acyclically two-colored. The drawing restriction is checked using
the exact continuous-curve definition in the target. -/
theorem color_proper_restriction {V : Type} [Fintype V] {D : Digraph V}
    (hbad : IsBadPlanarOrientation D)
    (hmin : ∀ (W : Type) [Fintype W] (E : Digraph W),
      Fintype.card W < Fintype.card V →
      (∀ x y, E.Adj x y → ¬ E.Adj y x) →
      HasPlaneDrawing (SimpleGraph.fromRel E.Adj) → HasAcyclicTwoColoring E)
    (S : Set V) (hv : ∃ v, v ∉ S) : HasAcyclicTwoColoring (restrictDigraph D S) := by
  classical
  obtain ⟨v, hv⟩ := hv
  exact hmin S (restrictDigraph D S) (Fintype.card_subtype_lt hv)
    (fun x y h => hbad.1 x.val y.val h) (planar_restriction S hbad.2.1)

#print axioms minimal_bad_planar_orientation
#print axioms color_proper_restriction

private theorem lift_path_avoiding {X : Type} (r : X → X → Prop) (v : X)
    (noIn : ∀ x, ¬ r x v) {x y : X} (hx : x ≠ v)
    (path : Relation.TransGen r x y) :
    ∃ hy : y ≠ v, Relation.TransGen (fun a b : {z // z ≠ v} => r a.val b.val)
      ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction path with
  | @single b step =>
    have hy : b ≠ v := fun h => noIn x (h ▸ step)
    exact ⟨hy, .single step⟩
  | @tail b c _ step ih =>
    obtain ⟨hb, path⟩ := ih
    have hc : c ≠ v := fun h => noIn b (h ▸ step)
    exact ⟨hc, path.tail step⟩

private theorem transGen_noIn {X : Type} (r : X → X → Prop) (v : X)
    (noIn : ∀ x, ¬ r x v) (x : X) : ¬ Relation.TransGen r x v := by
  intro h
  obtain ⟨y, _, hy⟩ := Relation.TransGen.tail'_iff.mp h
  exact noIn y hy

/-- A color class remains acyclic after adding a vertex with no incoming arc
in that class, provided the restriction to the other vertices is acyclic. -/
theorem acyclicClass_of_restrict_noIn {V : Type} (D : Digraph V) (S : Set V) (v : V)
    (noIn : v ∈ S → ∀ x ∈ S, ¬ D.Adj x v)
    (h : AcyclicClass (restrictDigraph D {x | x ≠ v}) {x | x.val ∈ S}) :
    AcyclicClass D S := by
  intro x cycle
  by_cases hv : v ∈ S
  · let y : S := ⟨v,hv⟩
    by_cases hxy : x = y
    · subst x
      exact transGen_noIn _ y (fun z => noIn hv z.val z.prop) y cycle
    · obtain ⟨_, chain⟩ := lift_path_avoiding _ y (fun z => noIn hv z.val z.prop) hxy cycle
      let f : {z : S // z ≠ y} → {z : {z : V // z ≠ v} // z.val ∈ S} :=
        fun z => ⟨⟨z.val.val, fun he => z.prop (Subtype.ext he)⟩, z.val.prop⟩
      exact h (f ⟨x,hxy⟩) (Relation.TransGen.lift f (fun _ _ step => step) _ _ chain)
  · let f : S → {z : {z : V // z ≠ v} // z.val ∈ S} :=
      fun z => ⟨⟨z.val, fun he => hv (he ▸ z.prop)⟩, z.prop⟩
    exact h (f x) (Relation.TransGen.lift f (fun _ _ step => step) _ _ cycle)

private theorem extends_of_atMostOneIn {V : Type} (D : Digraph V) (v : V)
    (hloop : ¬ D.Adj v v) (hsmall : {u | D.Adj u v}.Subsingleton)
    (hcol : HasAcyclicTwoColoring (restrictDigraph D {x | x ≠ v})) :
    HasAcyclicTwoColoring D := by
  classical
  obtain ⟨c, hc⟩ := hcol
  let chosen : Fin 2 :=
    if h : ∃ x : {x : V // x ≠ v}, D.Adj x.val v then
      if c (Classical.choose h) = 0 then 1 else 0
    else 0
  let full : V → Fin 2 := fun x => if hx : x ≠ v then c ⟨x,hx⟩ else chosen
  have hfull (x : {x : V // x ≠ v}) : full x.val = c x := by
    simp [full,x.prop]
  have hv : full v = chosen := by simp [full]
  have hmiss (x : V) (hx : D.Adj x v) : full x ≠ chosen := by
    have hneq : x ≠ v := fun h => hloop (h ▸ hx)
    let y : {x : V // x ≠ v} := ⟨x,hneq⟩
    have hex : ∃ x : {x : V // x ≠ v}, D.Adj x.val v := ⟨y,hx⟩
    have hy : y = Classical.choose hex := Subtype.ext (hsmall hx (Classical.choose_spec hex))
    rw [show full x = c y from hfull y, hy]
    simp only [chosen, dite_eq_left hex]
    split_ifs with hz
    · simp [hz]
    · exact hz
  refine ⟨full, fun i => acyclicClass_of_restrict_noIn D _ v ?_ ?_⟩
  · intro hvi x hxi edge
    change full v = i at hvi
    change full x = i at hxi
    exact hmiss x edge (hxi.trans (hvi.symm.trans hv))
  · simp only [Set.mem_ofPred_eq, hfull]
    exact hc i

/-- Every vertex of a minimum counterexample has two distinct in-neighbors. -/
theorem two_inNeighbors_of_minimal_bad {V : Type} [Fintype V] {D : Digraph V}
    (hbad : IsBadPlanarOrientation D)
    (hmin : ∀ (W : Type) [Fintype W] (E : Digraph W),
      Fintype.card W < Fintype.card V →
      (∀ x y, E.Adj x y → ¬ E.Adj y x) →
      HasPlaneDrawing (SimpleGraph.fromRel E.Adj) → HasAcyclicTwoColoring E)
    (v : V) : ∃ x y, D.Adj x v ∧ D.Adj y v ∧ x ≠ y := by
  classical
  by_contra h
  apply hbad.2.2
  apply extends_of_atMostOneIn D v (fun edge => hbad.1 v v edge edge)
  · intro x hx y hy
    by_contra hne
    exact h ⟨x,y,hx,hy,hne⟩
  · exact color_proper_restriction hbad hmin _ ⟨v, fun h => h rfl⟩

#print axioms two_inNeighbors_of_minimal_bad

def reverseDigraph {V : Type} (D : Digraph V) : Digraph V := ⟨fun x y => D.Adj y x⟩

private theorem fromRel_reverseDigraph {V : Type} (D : Digraph V) :
    SimpleGraph.fromRel (reverseDigraph D).Adj = SimpleGraph.fromRel D.Adj := by
  ext x y
  simp only [SimpleGraph.fromRel_adj, reverseDigraph, or_comm (b := D.Adj x y)]

private theorem acyclicClass_reverse_iff {V : Type} (D : Digraph V) (S : Set V) :
    AcyclicClass (reverseDigraph D) S ↔ AcyclicClass D S := by
  unfold AcyclicClass reverseDigraph
  have h (x : S) :
      Relation.TransGen (fun u v : S => D.Adj v.val u.val) x x ↔
      Relation.TransGen (fun u v : S => D.Adj u.val v.val) x x :=
    Relation.transGen_swap
  simp only [h]

/-- Every vertex of a minimum counterexample also has two distinct out-neighbors. -/
theorem two_outNeighbors_of_minimal_bad {V : Type} [Fintype V] {D : Digraph V}
    (hbad : IsBadPlanarOrientation D)
    (hmin : ∀ (W : Type) [Fintype W] (E : Digraph W),
      Fintype.card W < Fintype.card V →
      (∀ x y, E.Adj x y → ¬ E.Adj y x) →
      HasPlaneDrawing (SimpleGraph.fromRel E.Adj) → HasAcyclicTwoColoring E)
    (v : V) : ∃ x y, D.Adj v x ∧ D.Adj v y ∧ x ≠ y := by
  have hrev : IsBadPlanarOrientation (reverseDigraph D) := by
    refine ⟨fun x y => hbad.1 y x, ?_, ?_⟩
    · rw [fromRel_reverseDigraph]; exact hbad.2.1
    · rintro ⟨c,hc⟩
      exact hbad.2.2 ⟨c, fun i => (acyclicClass_reverse_iff _ _).mp (hc i)⟩
  exact two_inNeighbors_of_minimal_bad hrev hmin v

#print axioms two_outNeighbors_of_minimal_bad
