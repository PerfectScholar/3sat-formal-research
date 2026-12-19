import ResidualMonotoneSynthesisModel
import Std.Tactic.BVDecide.LRAT.Checker

/-! The DIMACS numbering and the LRAT checker's CNF preserve table models. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis

open Cslib.Logic.PL

private theorem side_mem_append {k : Nat} {side : Bool} {r : Row} (there : r ∈ rows k side) :
    r ∈ rows k false ++ rows k true := by
  cases side
  · exact List.mem_append_left _ there
  · exact List.mem_append_right _ there

private theorem offered_in_atoms {k i q : Nat} {side : Bool} (inSide : i ∈ positions side)
    (inPhase : q ∈ phases k) : Atom.offered i q ∈ atoms k := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  have both : i ∈ positions false ++ positions true := by
    cases side
    · exact List.mem_append_left _ inSide
    · exact List.mem_append_right _ inSide
  exact ⟨i,both,List.mem_map_of_mem inPhase⟩

private theorem witness_in_atoms {k i j q : Nat} (inLeft : i ∈ positions false)
    (inRight : j ∈ positions true) (inPhase : q ∈ phases k) : Atom.witness i j q ∈ atoms k := by
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i,inLeft,List.mem_flatMap.mpr ⟨j,inRight,List.mem_map_of_mem inPhase⟩⟩

private theorem candidate_in_atoms {k : Nat} {side : Bool} {r : Row} (there : r ∈ rows k side) :
    Atom.take r ∈ atoms k := by
  apply List.mem_append_right
  exact List.mem_map_of_mem (List.mem_eraseDups.mpr (side_mem_append there))

theorem literal_numbered {k : Nat} {r : Clause Atom} {l : Literal Atom}
    (rowUsed : r ∈ formula k) (litUsed : l ∈ r) : l.1 ∈ atoms k := by
  simp only [formula,List.mem_append] at rowUsed
  rcases rowUsed with ((((covered | pinned) | capped) | gated) | rejected)
  · obtain ⟨i,inLeft,first⟩ := List.mem_flatMap.mp covered
    obtain ⟨j,inRight,last⟩ := List.mem_flatMap.mp first
    rcases List.mem_append.mp last with implication | cell
    · obtain ⟨q,inPhase,fromPair⟩ := List.mem_flatMap.mp implication
      simp only [List.mem_cons,List.not_mem_nil,or_false] at fromPair
      rcases fromPair with rfl | rfl
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at litUsed
        rcases litUsed with rfl | rfl
        · exact witness_in_atoms inLeft inRight inPhase
        · exact offered_in_atoms inLeft inPhase
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at litUsed
        rcases litUsed with rfl | rfl
        · exact witness_in_atoms inLeft inRight inPhase
        · exact offered_in_atoms inRight inPhase
    · have same := List.mem_singleton.mp cell
      subst r
      obtain ⟨q,inPhase,rfl⟩ := List.mem_map.mp litUsed
      exact witness_in_atoms inLeft inRight inPhase
  · simp only [pinnedClauses,List.mem_cons,List.not_mem_nil,or_false] at pinned
    have zero : 0 ∈ phases k := List.mem_range.mpr (Nat.two_pow_pos k)
    rcases pinned with rfl | rfl
    · have same := List.mem_singleton.mp litUsed
      subst l
      exact offered_in_atoms (side := false) (by decide) zero
    · have same := List.mem_singleton.mp litUsed
      subst l
      exact offered_in_atoms (side := true) (by decide) zero
  · obtain ⟨side,_,inSide⟩ := List.mem_flatMap.mp capped
    obtain ⟨q,inPhase,inQ⟩ := List.mem_flatMap.mp inSide
    obtain ⟨p,chosen,rfl⟩ := List.mem_map.mp inQ
    obtain ⟨i,inP,rfl⟩ := List.mem_map.mp litUsed
    have sub := (List.mem_sublistsLen.mp (List.mem_reverse.mp chosen)).1
    exact offered_in_atoms (sub.subset inP) inPhase
  · obtain ⟨side,_,inSide⟩ := List.mem_flatMap.mp gated
    obtain ⟨c,inRows,inC⟩ := List.mem_flatMap.mp inSide
    obtain ⟨q,phaseUsed,inQ⟩ := List.mem_flatMap.mp inC
    obtain ⟨i,chosen,rfl⟩ := List.mem_map.mp inQ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at litUsed
    rcases litUsed with rfl | rfl
    · exact candidate_in_atoms inRows
    · exact offered_in_atoms (List.mem_filter.mp chosen).1 (List.mem_filter.mp phaseUsed).1
  · obtain ⟨side,_,inSide⟩ := List.mem_flatMap.mp rejected
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp inSide
    obtain ⟨c,active,rfl⟩ := List.mem_map.mp litUsed
    exact candidate_in_atoms (List.mem_filter.mp active).1

theorem numbered_sat_of_formula {k : Nat} (yes : (formula k).Satisfiable) :
    (numbered k).Satisfiable := by
  obtain ⟨a,model⟩ := yes
  let b (i : Nat) := a (((atoms k)[i]?).getD (.offered 0 0))
  refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c used
  obtain ⟨r,inFormula,rfl⟩ := List.mem_map.mp used
  obtain ⟨l,inRow,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r inFormula)
  have inDomain := literal_numbered inFormula inRow
  have index := List.idxOf_lt_length_of_mem inDomain
  have agrees : b ((atoms k).idxOf l.1) = a l.1 := by
    simp [b,List.getElem?_eq_getElem index,List.getElem_idxOf index]
  refine (Clause.eval_eq_true_iff ..).mpr ⟨((atoms k).idxOf l.1,l.2),?_,agrees.trans on⟩
  exact List.mem_map_of_mem inRow

def checkerFormula (k : Nat) : Std.Sat.CNF Nat :=
  ⟨((numbered k).map Std.Sat.CNF.Clause.ofLiterals).toArray⟩

theorem checker_eval (k : Nat) (a : Nat → Bool) :
    (checkerFormula k).eval a = (numbered k).eval a := by
  have clause (c : Clause Nat) : (Std.Sat.CNF.Clause.ofLiterals c).eval a = Clause.eval a c := by
    rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff]
    simp [Std.Sat.CNF.Clause.eval,List.any_eq_true]
  unfold checkerFormula Std.Sat.CNF.eval
  rw [← Array.all_toList]
  simp [CNF.eval,List.all_map,Function.comp_def,clause]

theorem checker_sat_of_table {k : Nat} {offer : Nat → Nat → Bool} {take : Row → Bool}
    (yes : ValidTable k offer take) : ∃ a : Nat → Bool, (checkerFormula k).eval a = true := by
  obtain ⟨a,model⟩ := numbered_sat_of_formula (formula_sat_of_table yes)
  exact ⟨a,(checker_eval k a).trans model⟩

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.checker_sat_of_table
