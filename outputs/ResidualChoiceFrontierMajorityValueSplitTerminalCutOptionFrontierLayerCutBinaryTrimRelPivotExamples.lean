import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivot
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimWireSeed

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot

open SignedSharing (Source rowHolds)
open Pivot (setBit incident)
open Cslib.Logic.PL

set_option maxHeartbeats 1500000
set_option maxRecDepth 2000

def stars (locked : Bool) : Query :=
  ([(2,3,4),(2,5,6),if locked then (3,5,5) else (5,3,5)],0,1)

theorem stars_same_scopes :
    (stars true).1.map (fun t => (Pivot.rowNames t).toFinset) =
      (stars false).1.map (fun t => (Pivot.rowNames t).toFinset) := by decide

theorem plain_refuses_both (locked : Bool) :
    Pivot.accepts (incident (stars locked).1 2) 2 = false := by
  cases locked <;> decide

private theorem focused_incident (locked : Bool) : incident (stars locked).1 2 = [(2,3,4),(2,5,6)] := by
  cases locked <;> decide

theorem equality_exterior_allows : eligible (stars true) 2 = true := by
  apply (eligible_exact _ _).mpr
  refine ⟨by decide,by decide,fun a frame => ?_⟩
  have row : (3,5,5) ∈ (exterior (stars true) 2).1 := by decide
  obtain ⟨f,narrow⟩ := WireSeed.equality_row_narrow ((stars true).2) (3,5)
  have relation := (seed_reads frame).2.2 _ row f narrow
  have same : a 3 = a 5 := relation.elim id id
  refine ⟨a 3,?_⟩
  rw [focused_incident]
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact .inl (by simp [setBit])
  · exact .inl (by simp [setBit,same])

private def blockingExterior (x : Nat) : Bool := x == 0 || x == 3 || x == 4

theorem tautology_exterior_refuses : eligible (stars false) 2 = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have frame : (seed (exterior (stars false) 2)).eval blockingExterior = true := by decide
  obtain ⟨b,work⟩ := ((eligible_exact ..).mp yes).2.2 blockingExterior frame
  rw [focused_incident] at work
  cases b
  · have wrong := work (2,3,4) (by simp)
    change false = true ∨ false = true at wrong
    exact wrong.elim Bool.noConfusion Bool.noConfusion
  · have wrong := work (2,5,6) (by simp)
    change true = false ∨ true = false at wrong
    exact wrong.elim Bool.noConfusion Bool.noConfusion

def circular : Query := ([(2,0,0),(2,1,1)],0,1)

theorem circular_unsatisfiable : ¬ Pinned circular := by
  rintro ⟨a,source,hi,lo⟩
  have loEq := source (2,0,0) (by decide)
  have hiEq := source (2,1,1) (by decide)
  have first : a 2 = true := (loEq.elim id id : a 2 = a 0).trans hi
  have second : a 2 = false := (hiEq.elim id id : a 2 = a 1).trans lo
  exact Bool.noConfusion (first.symm.trans second)

theorem full_seed_would_allow_circular : allowed (seed circular) 2 (incident circular.1 2) = true := by
  apply (allowed_exact (seed_width circular) ..).mpr
  intro a frame
  obtain ⟨hi,lo,context⟩ := seed_reads frame
  obtain ⟨f,first⟩ := WireSeed.equality_row_narrow circular.2 (2,0)
  obtain ⟨g,second⟩ := WireSeed.equality_row_narrow circular.2 (2,1)
  have firstEq := context (2,0,0) (by decide) f first
  have secondEq := context (2,1,1) (by decide) g second
  exact (circular_unsatisfiable ⟨a,fun r seen => by
    simp only [circular,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · exact firstEq
    · exact secondEq,hi,lo⟩).elim

theorem exterior_rejects_circular : eligible circular 2 = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  have safe : Pinned (exterior circular 2) := by
    refine ⟨fun x => x == 0,?_,rfl,rfl⟩
    intro r found
    exact (List.not_mem_nil found).elim
  exact circular_unsatisfiable ((exterior_pinned good).mp safe)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
