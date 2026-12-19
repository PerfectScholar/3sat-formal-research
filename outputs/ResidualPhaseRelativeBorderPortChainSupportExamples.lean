import ResidualPhaseRelativeBorderPortChainSupport
import ResidualPhaseRelativeBorderPortChainBranchComponentExamples

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Support

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Branch (selected within)
open Branch.Components (parts part zones zone_closed singleton_parts)

private def equality (names : List Nat) : Constraint Table Nat :=
  ⟨⟨3,[[false,false,false],[true,true,true]]⟩,names⟩

private def connector (names : List Nat) : Constraint Table Nat := ⟨⟨2,bitWords 2⟩,names⟩

private def acceptEmpty : Constraint Table Nat := ⟨⟨0,[[],[],[],[]]⟩,[]⟩

def connectedTables : Tables :=
  [equality [0,1,2],equality [3,4,5],equality [6,7,8],connector [2,3],connector [5,6]]

def before : Tables := ParityLift.lift connectedTables

def after : Tables := ParityLift.lift (normalize connectedTables)

private def oneValue (names : List Nat) : Constraint Table Nat :=
  ⟨⟨2,[[false,false],[false,true]]⟩,names⟩

theorem remove_dummy_from_nonconstant :
    (reduce (oneValue [40,41])).scope=[40] ∧
      (reduce (oneValue [40,41])).rel.rows=[[false],[false]] := by decide

private theorem normalized :
    normalize connectedTables=
      [equality [0,1,2],equality [3,4,5],equality [6,7,8],acceptEmpty,acceptEmpty] := by
  decide

private theorem before_length : before.length=5 := by rfl

private def row (i : Fin 5) : Constraint Table Nat :=
  before[i.val]'(by rw [before_length]; exact i.isLt)

private theorem row_mem (i : Fin 5) : row i∈before := List.getElem_mem _

private theorem row_nonempty (i : Fin 5) : (row i).scope≠[] := by
  fin_cases i <;> decide

private theorem populated : ∀ c∈before, c.scope≠[] := by
  intro c used
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
  let j : Fin 5 := ⟨i,by simpa only [before_length] using hi⟩
  exact row_nonempty j

theorem before_has_over_budget_part :
    ∃ g∈parts before, within (g,selected g)=false := by
  have start : 0∈(row 0).scope := by decide
  have live : 0∈before.varCNF.distinctVars := by
    apply CNF.mem_distinctVars.mpr
    rw [CSP.vars_varCNF]
    exact List.mem_flatMap.mpr ⟨row 0,row_mem 0,start⟩
  let z := Component.zone before.varCNF (Component.links before.varCNF) 0
  have listed : z∈zones before := Component.zone_in_zones live
  have enter (i : Fin 5) (v : Nat) (hv : v∈(row i).scope) (seen : v∈z) :
      ∀ w∈(row i).scope, w∈z := fun _ hw => zone_closed listed (row_mem i) hv hw seen
  have a := enter 0 0 start (Component.zone_seed live)
  have linkA := enter 3 4 (by decide) (a 4 (by decide))
  have b := enter 1 6 (by decide) (linkA 6 (by decide))
  have linkB := enter 4 10 (by decide) (b 10 (by decide))
  have d := enter 2 12 (by decide) (linkB 12 (by decide))
  have every (i : Fin 5) (v : Nat) (used : v∈(row i).scope) : v∈z := by
    fin_cases i
    · exact a v used
    · exact b v used
    · exact d v used
    · exact linkA v used
    · exact linkB v used
  have whole : part before z=before := by
    apply List.filter_eq_self.mpr
    intro c used
    have name := Branch.Components.seed_mem c (populated c used)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
    let j : Fin 5 := ⟨i,by simpa only [before_length] using hi⟩
    exact List.contains_iff_mem.mpr (every j _ name)
  refine ⟨before,List.mem_map.mpr ⟨z,listed,whole⟩,?_⟩
  decide

private def eqFour (names : List Nat) : Constraint Table Nat :=
  ⟨⟨4,[[false,false,false,false],[true,true,true,true]]⟩,names⟩

private def flagOnly (i : Nat) : Constraint Table Nat :=
  ⟨⟨1,[[false],[false],[false],[false]]⟩,[i]⟩

private theorem after_explicit :
    after=[eqFour [0,2,4,1],eqFour [6,8,10,3],eqFour [12,14,16,5],flagOnly 7,flagOnly 9] := by
  rw [after,normalized]
  rfl

private theorem after_nonempty : ∀ c∈after, c.scope≠[] := by
  rw [after_explicit]
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem after_separate :
    ∀ c∈after, ∀ d∈after, c≠d → ∀ v∈c.scope,v∉d.scope := by
  rw [after_explicit]
  intro c hc d hd different v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc hd
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [eqFour,flagOnly] <;> omega

theorem after_each_part_fits (g : Tables) (used : g∈parts after) :
    within (g,selected g)=true := by
  have different : after.Nodup := by rw [after_explicit]; decide
  obtain ⟨c,hc,rfl⟩ := singleton_parts after_nonempty different after_separate g used
  rw [after_explicit] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem after_returns : ∃ b, Branch.Components.runParts after=some b :=
  Branch.Components.runParts_complete after after_each_part_fits

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Support
