import ResidualColourPairPhaseComponentDecision

/-! Remove permanently selected vertices before recovering signed components. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced

open Cslib.Logic.PL
open Erase (Pattern erase inspect)
open TwoPortProjection.Discovery (component mem_component)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build precedes)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

abbrev Prepared := Pattern × Oracle

def prepare (p : Pattern) : Prepared := (p,build (frame p))

def remaining (s : Prepared) : List Nat :=
  (erase s.1).1.filter fun v => !forced s.2 v true

def reduced (s : Prepared) : Graph := induce (joint s.1) (remaining s)

def piece (s : Prepared) (v : Nat) : List Nat := component (reduced s,v)

def pieces (s : Prepared) : List (List Nat) := ((remaining s).map (piece s)).dedup

def ProjectedModel (q : Region) (z d : Nat → Bool) : Prop :=
  (frame q.1).eval z = true ∧ (Feedback.system q.1 (localOff q.2 z)).Holds d

def ProjectedFeasible (q : Region) : Prop := ∃ z d, ProjectedModel q z d

theorem removed_is_selected {p : Pattern} {v : Nat} {z : Nat → Bool} (live : v ∈ (erase p).1)
    (deleted : v ∉ remaining (prepare p)) (model : (frame p).eval z = true) : z v = true := by
  have marked : forced (build (frame p)) v true = true := by
    cases test : forced (build (frame p)) v true
    · exact (deleted (List.mem_filter.mpr ⟨live,by simp [prepare,test]⟩)).elim
    · rfl
  exact forced_exact.mp marked z model

theorem part_exists {s : Prepared} {v : Nat} (live : v ∈ remaining s) : piece s v ∈ pieces s :=
  List.mem_dedup.mpr (List.mem_map_of_mem live)

theorem in_own_piece {s : Prepared} {v : Nat} (live : v ∈ remaining s) : v ∈ piece s v :=
  mem_component.mpr ⟨live,.refl⟩

theorem pieces_agree {s : Prepared} {a b : Nat} (used : (a,b) ∈ (joint s.1).2)
    (left : a ∈ remaining s) (right : b ∈ remaining s) : piece s a = piece s b := by
  have edge : (a,b) ∈ (reduced s).2 := by simp [reduced,induce,used,left,right]
  exact TerminalCut.Ports.flood_same (Relation.ReflTransGen.single (.inl edge))

private theorem off_mem {ns : List Nat} {z : Nat → Bool} {v : Nat} :
    v ∈ localOff ns z ↔ v ∈ ns ∧ z v = false := by simp [localOff]

theorem restrict_model {p : Pattern} {z d : Nat → Bool} (fit : (frame p).eval z = true)
    (signs : ResidualSigns p z d) (ns : List Nat) : ProjectedModel (p,ns) z d :=
  ⟨fit,(Feedback.system_exact ..).mpr
    ⟨fun e h a b => signs.1 e h (off_mem.mp a).2 (off_mem.mp b).2,
      fun e h a b => signs.2 e h (off_mem.mp a).2 (off_mem.mp b).2⟩⟩

theorem glue {p : Pattern} (sat : (frame p).Satisfiable)
    (each : ∀ ns ∈ pieces (prepare p), ProjectedFeasible (p,ns)) :
    ∃ z d : Nat → Bool, (frame p).eval z = true ∧ ResidualSigns p z d := by
  classical
  let s := prepare p
  have witnesses (ns : List Nat) (h : ns ∈ pieces s) :
      ∃ m : (Nat → Bool) × (Nat → Bool), ProjectedModel (p,ns) m.1 m.2 := by
    obtain ⟨z,d,fit⟩ := each ns h
    exact ⟨(z,d),fit⟩
  let models (ns : List Nat) : (Nat → Bool) × (Nat → Bool) :=
    if h : ns ∈ pieces s then Classical.choose (witnesses ns h) else (fun _ => false,fun _ => false)
  have good {v : Nat} (h : v ∈ remaining s) :
      ProjectedModel (p,piece s v) (models (piece s v)).1 (models (piece s v)).2 := by
    have used := part_exists h
    simpa [models,used] using Classical.choose_spec (witnesses (piece s v) used)
  let z (v : Nat) := if v ∈ remaining s then (models (piece s v)).1 v else true
  let d (v : Nat) := (models (piece s v)).2 v
  have agrees {a b : Nat} (left : a ∈ remaining s) (right : b ∈ (erase p).1)
      (same : b ∈ remaining s → piece s a = piece s b) :
      z b = (models (piece s a)).1 b := by
    by_cases kept : b ∈ remaining s
    · simp only [z,ite_eq_left kept,same kept]
    · have on := removed_is_selected right kept (good left).1
      simp only [z,ite_eq_right kept,on]
  have pairModel {e : Edge} (originalLeft : e.1 ∈ (erase p).1) (originalRight : e.2 ∈ (erase p).1)
      (edge : e ∈ (joint p).2) :
      ∃ x, (frame p).eval x = true ∧ z e.1 = x e.1 ∧ z e.2 = x e.2 := by
    by_cases left : e.1 ∈ remaining s
    · exact ⟨_,(good left).1,agrees left originalLeft (fun _ => rfl),
        agrees left originalRight (pieces_agree edge left)⟩
    · by_cases right : e.2 ∈ remaining s
      · exact ⟨_,(good right).1,agrees right originalLeft (fun h => (pieces_agree edge h right).symm),
          agrees right originalRight (fun _ => rfl)⟩
      · obtain ⟨x,fit⟩ := sat
        exact ⟨x,fit,by simp only [z,ite_eq_right left,removed_is_selected originalLeft left fit],
          by simp only [z,ite_eq_right right,removed_is_selected originalRight right fit]⟩
  have locals {e : Edge} (edge : e ∈ (joint p).2) (left : z e.1 = false) (right : z e.2 = false) :
      let r := piece s e.1
      e.1 ∈ localOff r (models r).1 ∧ e.2 ∈ localOff r (models r).1 ∧
      (Feedback.system p (localOff r (models r).1)).Holds (models r).2 ∧
      d e.1 = (models r).2 e.1 ∧ d e.2 = (models r).2 e.2 := by
    have live {v : Nat} (pin : z v = false) : v ∈ remaining s := by
      by_contra missing
      simp only [z,ite_eq_right missing,Bool.true_eq_false] at pin
    have a := live left
    have b := live right
    have same := pieces_agree edge a b
    have aVal : (models (piece s e.1)).1 e.1 = false := by simpa only [z,ite_eq_left a] using left
    have bVal : (models (piece s e.1)).1 e.2 = false := by simpa only [z,ite_eq_left b,same] using right
    exact ⟨off_mem.mpr ⟨in_own_piece a,aVal⟩,off_mem.mpr ⟨same.symm ▸ in_own_piece b,bVal⟩,
      (good a).2,rfl,by simp only [d,same]⟩
  refine ⟨z,d,(frame_exact p z).mpr ⟨?_,?_⟩,?_,?_⟩
  · intro e used
    obtain ⟨a,b⟩ := exterior_edge_names used
    obtain ⟨x,fit,u,v⟩ := pairModel a b (List.mem_append_left _ used)
    rw [u,v]
    exact ((frame_exact p x).mp fit).1 e used
  · intro e used
    obtain ⟨a,b⟩ := table_names (List.mem_filter.mp used).1
    obtain ⟨x,fit,u,v⟩ := pairModel a b (List.mem_append_right _ (List.mem_filter.mp used).1)
    rw [u,v]
    exact ((frame_exact p x).mp fit).2 e used
  · intro e used a b
    obtain ⟨u,v,fit,du,dv⟩ := locals (List.mem_append_left _ used) a b
    rw [du,dv]
    exact ((Feedback.system_exact ..).mp fit).1 e used u v
  · intro e used a b
    obtain ⟨u,v,fit,du,dv⟩ := locals (List.mem_append_right _ used) a b
    rw [du,dv]
    exact ((Feedback.system_exact ..).mp fit).2 e used u v

theorem pieces_exact (p : Pattern) :
    (frame p).Satisfiable ∧ (∀ ns ∈ pieces (prepare p), ProjectedFeasible (p,ns)) ↔
      ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  exact ⟨fun ⟨sat,each⟩ => glue sat each,fun ⟨z,d,fit,signs⟩ =>
    ⟨⟨z,fit⟩,fun ns _ => ⟨z,d,restrict_model fit signs ns⟩⟩⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced
