import ResidualAffineDenialOrbitCNFIncidenceNative
import ResidualAffineDenialOrbitCNFIncidenceHardness
import ResidualAffineDenialOrbitControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.CNFIncidence.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineCoverSlackHull.Closure.Padding (query)
open ScopePadding (logAutarkyReduce logAutarkyReduce_correct)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def cycle : CNF Nat :=
  (List.range 12).map fun i => [(i,true),((i+1)%12,true),((i+2)%12,true)]

def openCycle : CNF Nat := cycle.drop 1

theorem cycle_models : cycle.Satisfiable ∧ openCycle.Satisfiable := by
  have h : cycle.Satisfiable := by
    refine ⟨fun _ => true,?_⟩
    simp [cycle,CNF.eval_eq_true_iff,Clause.eval_cons]
  obtain ⟨a,ha⟩ := h
  have fewer : openCycle ⊆ cycle := (List.drop_sublist ..).subset
  exact ⟨⟨a,ha⟩,⟨a,(CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp ha c (fewer hc)⟩⟩

def yes : CNF Nat := [[(0,true)]]
def no : CNF Nat := [[(0,true)],[(0,false)]]

theorem padded_answers :
    (logAutarkyReduce yes).Satisfiable ∧ ¬ (logAutarkyReduce no).Satisfiable := by
  rw [logAutarkyReduce_correct,logAutarkyReduce_correct]
  constructor
  · refine ⟨?_,⟨fun _ => true,?_⟩⟩
    · intro c hc
      have same : c = [(0,true)] := by simpa [yes] using hc
      simp [same]
    · simp [yes,CNF.eval_cons,Clause.eval_cons]
  · rintro ⟨_,a,model⟩
    cases bit : a 0 <;> simp [no,CNF.eval_cons,Clause.eval_cons,bit] at model

theorem padded_both_resist :
    Resists (max 2 (logAutarkyReduce yes).length.log2) (start (query (logAutarkyReduce yes))).2 ∧
    Resists (max 2 (logAutarkyReduce no).length.log2) (start (query (logAutarkyReduce no))).2 :=
  ⟨(reduction_fixed yes).2,(reduction_fixed no).2⟩

/-- info: (true, false, false) -/
#guard_msgs in
#eval (check (2,cycle),check (3,cycle), check (2,openCycle))

/-- info: ((12, 36, 12, 36), 11, 33, 0, 0) -/
#guard_msgs in
#eval (AffineDenialOrbit.Controls.counts (query cycle),AffineDenialOrbit.Controls.counts (query openCycle))

/-- info: (none, some true) -/
#guard_msgs in
#eval (runCNF cycle,runCNF openCycle)

#guard check (2,cycle)
#guard !(check (3,cycle))
#guard !(check (2,openCycle))
#guard runCNF cycle == none
#guard runCNF openCycle == some true

#print axioms cycle_models
#print axioms padded_answers
#print axioms padded_both_resist

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.CNFIncidence.Controls
