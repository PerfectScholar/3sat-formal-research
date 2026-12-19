import ResidualHornSharedProductFactoredTransversalTriangleParityRepairPureNative
import ResidualAffineBoundarySyndromeGuardPathChoiceColourHardness

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open AffineClauseVolume (Query Satisfiable)
open ColourApexFold (Colourable)
open ColourApexFold.SquareParityPadding (Loopless Scoped)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
  (Color key key_eq scope scope_mem scope_disjoint in_scope exterior forbid outside_data outside_used)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (lit rows raw raw_exact)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching
  (demand demands needsZero oneParity)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods (linear)

set_option maxRecDepth 18000
set_option maxHeartbeats 3100000

abbrev ColourGraph := ColourApexFold.Graph
abbrev colourRow := CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.row

private theorem map_fix {α : Type} {f : α → α} {xs : List α} (keep : ∀ x ∈ xs,f x = x) :
    xs.map f = xs := (List.map_congr_left (g := id) keep).trans (by simp)

def invertRow (r : Clause Nat) : Clause Nat := r.map (fun l => (l.1,!l.2))

def colourEquation (v : Nat) : Eqn := ⟨scope v,false⟩

def colourQuery (g : ColourGraph) : Query := (g.1.dedup.map colourEquation,(exterior g).map invertRow)

def Incident (g : ColourGraph) : Prop := ∀ v ∈ g.1, ∃ e ∈ g.2,e.1 = v ∨ e.2 = v

theorem edge_cases {g : ColourGraph} {r : Clause Nat} (hr : r ∈ (colourQuery g).2) :
    ∃ e ∈ g.2, ∃ c : Color, r = [(key e.1 c,true),(key e.2 c,true)] := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨e,he,c,rfl⟩ := outside_data hs
  exact ⟨e,he,c,rfl⟩

theorem colour_edges_positive {g : ColourGraph} {r : Clause Nat} (hr : r ∈ (colourQuery g).2) :
    r.length = 2 ∧ ∀ l ∈ r,l.2 = true := by
  obtain ⟨e,_,c,rfl⟩ := edge_cases hr
  simp

private theorem all_edges_positive {g : ColourGraph} {l : Literal Nat} (hl : l ∈ (colourQuery g).2.flatten) :
    l.2 = true := by
  obtain ⟨r,hr,used⟩ := List.mem_flatten.mp hl
  exact (colour_edges_positive hr).2 l used

private theorem all_reference_true (g : ColourGraph) (v : Nat) : referenceBit (colourQuery g).2 v = true := by
  unfold referenceBit
  cases found : (colourQuery g).2.flatten.find? (fun l => l.1 == v) with
  | none => rfl
  | some l => exact all_edges_positive (List.mem_of_find?_eq_some found)

theorem colour_ready (g : ColourGraph) : repairReady (colourQuery g) = true := by
  have separate : ((colourQuery g).1.flatMap AffineEquation.vars).Nodup := by
    change ((g.1.dedup.map colourEquation).flatMap AffineEquation.vars).Nodup
    rw [List.flatMap_map]
    apply List.nodup_flatMap.mpr
    refine ⟨fun v _ => ?_, (List.nodup_dedup _).imp ?_⟩
    · change [3*v+0,3*v+1,3*v+2].Nodup
      simp
    · intro u v different
      exact List.disjoint_left.mpr (fun _ left right => different (scope_disjoint left right))
  have signs : repairSigns (colourQuery g).2 = true := by
    apply List.all_eq_true.mpr
    intro l hl
    rw [all_reference_true,all_edges_positive hl]
    rfl
  simp [repairReady,separate,signs]

private theorem colour_reflection (g : ColourGraph) : reflectedBoard (colourQuery g) = (colourQuery g).1 := by
  apply map_fix
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  simp [reflectParityRow,colourEquation,linear,all_reference_true,scope,List.finRange_succ,
    Bool.add_eq_xor,Bool.zero_eq_false]

private theorem colour_defects (g : ColourGraph) :
    ((reflectedBoard (colourQuery g)).filter needsZero) = (colourQuery g).1 := by
  rw [colour_reflection]
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  simp [needsZero,oneParity,colourEquation,scope]

private theorem colour_menus (g : ColourGraph) :
    defectMenus (reflectedBoard (colourQuery g)) = g.1.dedup.map scope := by
  rw [defectMenus,colour_defects]
  exact List.map_map ..

private theorem key_in_menus {g : ColourGraph} {v : Nat} (hv : v ∈ g.1) (c : Color) :
    key v c ∈ (defectMenus (reflectedBoard (colourQuery g))).flatten := by
  rw [colour_menus]
  exact List.mem_flatten.mpr ⟨scope v,List.mem_map_of_mem (List.mem_dedup.mpr hv),in_scope v c⟩

private theorem shared_has_pair {r : Clause Nat} {s : List Nat} (hit : sharedRepairRow r s = true) :
    ∃ a ∈ r, ∃ b ∈ r, a.1 ≠ b.1 ∧ a.1 ∈ s ∧ b.1 ∈ s := by
  obtain ⟨a,ha,test⟩ := List.any_eq_true.mp hit
  have parts : a.1 ∈ s ∧ (r.any fun t => a.1 != t.1 && s.contains t.1) = true := by simpa using test
  obtain ⟨b,hb,test⟩ := List.any_eq_true.mp parts.2
  have more : a.1 ≠ b.1 ∧ b.1 ∈ s := by simpa using test
  exact ⟨a,ha,b,hb,more.1,parts.1,more.2⟩

theorem colour_pruning_fixed {g : ColourGraph} (covered : Scoped g) (free : Loopless g) :
    repairCore (colourQuery g) = (colourQuery g).2 := by
  apply List.filter_eq_self.mpr
  intro r hr
  obtain ⟨e,he,c,rfl⟩ := edge_cases hr
  have ends := covered e he
  cases paid : paidByRepair (defectMenus (reflectedBoard (colourQuery g)))
    [(key e.1 c,true),(key e.2 c,true)] with
  | false => rfl
  | true =>
    rw [paidByRepair,Bool.or_eq_true] at paid
    rcases paid with outside | sameRow
    · obtain ⟨l,hl,away⟩ := List.any_eq_true.mp outside
      have notSeen : l.1 ∉ (defectMenus (reflectedBoard (colourQuery g))).flatten := by simpa using away
      apply (notSeen ?_).elim
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact key_in_menus ends.1 c
      · exact key_in_menus ends.2 c
    · obtain ⟨s,listed,hit⟩ := List.any_eq_true.mp sameRow
      rw [colour_menus] at listed
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp listed
      obtain ⟨a,ha,b,hb,apart,as,bs⟩ := shared_has_pair hit
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      have distinct := free e he
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (apart rfl).elim
      · exact (distinct ((scope_disjoint (in_scope e.1 c) as).trans
          (scope_disjoint (in_scope e.2 c) bs).symm)).elim
      · exact (distinct ((scope_disjoint (in_scope e.1 c) bs).trans
          (scope_disjoint (in_scope e.2 c) as).symm)).elim
      · exact (apart rfl).elim

private theorem negative_row (v : Nat) : demand (colourEquation v) = invertRow (colourRow v) := rfl

theorem colour_frame_view {g : ColourGraph} (covered : Scoped g) (free : Loopless g) :
    repairFrame (colourQuery g) = (rows g).map invertRow ++ (exterior g).map invertRow := by
  rw [repairFrame,demands,colour_defects,colour_pruning_fixed covered free]
  have same : ((colourQuery g).2.map positiveRepairRow) = (colourQuery g).2 := by
    apply map_fix
    intro r hr
    apply map_fix
    intro l hl
    rcases l with ⟨name,bit⟩
    have bitTrue := (colour_edges_positive hr).2 _ hl
    change bit = true at bitTrue
    subst bit
    rfl
  rw [same]
  simp [colourQuery,rows,List.map_map,Function.comp_def,negative_row]

private theorem invert_eval (r : Clause Nat) (a : Nat → Bool) :
    (invertRow r).eval a = r.eval (fun v => !a v) := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨v,b⟩
    change ((a v == (!b)) || (invertRow ls).eval a) =
      (((!a v) == b) || (show Clause Nat from ls).eval (fun w => !a w))
    rw [ih]
    cases a v <;> cases b <;> rfl

private theorem invert_formula_eval (f : CNF Nat) (a : Nat → Bool) :
    (show CNF Nat from f.map invertRow).eval a = f.eval (fun v => !a v) := by
  induction f with
  | nil => rfl
  | cons r f ih => simp only [List.map_cons,CNF.eval_cons,invert_eval,ih]

theorem colour_query_exact {g : ColourGraph} (covered : Scoped g) (free : Loopless g) :
    Satisfiable (colourQuery g) ↔ Colourable g 3 := by
  have swapped : (repairFrame (colourQuery g)).Satisfiable ↔ (raw g).Satisfiable := by
    rw [colour_frame_view covered free]
    simp only [CNF.Satisfiable,raw,CNF.eval_append,Bool.and_eq_true,invert_formula_eval]
    constructor
    · rintro ⟨a,hrow,hedge⟩
      exact ⟨_,hedge,hrow⟩
    · rintro ⟨a,hedge,hrow⟩
      exact ⟨fun v => !a v,by simpa using hrow,by simpa using hedge⟩
  exact (repair_frame_exact (colour_ready g)).symm.trans (swapped.trans (raw_exact free))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
