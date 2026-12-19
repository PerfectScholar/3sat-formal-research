import ResidualHornSharedProductFactoredTransversalTriangleParityRepairShape
import ResidualSplitPathSubsumption

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable)
open CanonicalResidual.SemanticSupport.SplitPath.Subsumption (clean clean_eval)

set_option maxRecDepth 15000
set_option maxHeartbeats 2300000

def repairSigns (f : CNF Nat) : Bool := f.flatten.all (fun l => referenceBit f l.1 == l.2)

def sharedRepairRow (r : Clause Nat) (row : List Nat) : Bool :=
  r.any (fun l => row.contains l.1 && r.any (fun t => l.1 != t.1 && row.contains t.1))

def paidByRepair (rows : VariableMenus) (r : Clause Nat) : Bool :=
  r.any (fun l => !rows.flatten.contains l.1) || rows.any (sharedRepairRow r)

def repairCore (q : Query) : CNF Nat :=
  q.2.filter (fun r => !paidByRepair (defectMenus (reflectedBoard q)) r)

def trimmedParityQuery (q : Query) : Query := (q.1,clean (repairCore q))

def repairReady (q : Query) : Bool :=
  decide (q.1.flatMap AffineEquation.vars).Nodup && repairSigns q.2

def solveSharedParity (q : Query) : Option Bool :=
  if repairReady q then solveParityDefects (trimmedParityQuery q) else none

theorem paid_by_repair_has_true_literal {q : Query} {a : Assignment} {r : Clause Nat}
    (shape : ParityRepairShape (reflectedBoard q) a)
    (paid : paidByRepair (defectMenus (reflectedBoard q)) r = true) : ∃ l ∈ r, a l.1 = true := by
  rw [paidByRepair,Bool.or_eq_true] at paid
  rcases paid with outside | twinned
  · obtain ⟨l,hl,absent⟩ := List.any_eq_true.mp outside
    exact ⟨l,hl,shape.1 l.1 (by simpa using absent)⟩
  · obtain ⟨row,listed,hit⟩ := List.any_eq_true.mp twinned
    obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp hit
    have parts : l.1 ∈ row ∧ (r.any fun t => l.1 != t.1 && row.contains t.1) = true := by
      simpa using hit
    obtain ⟨t,ht,hit⟩ := List.any_eq_true.mp parts.2
    have other : l.1 ≠ t.1 ∧ t.1 ∈ row := by simpa using hit
    cases lx : a l.1
    · cases tx : a t.1
      · exact (other.1 (shape.2 row listed l.1 parts.1 t.1 other.2 lx tx)).elim
      · exact ⟨t,ht,tx⟩
    · exact ⟨l,hl,lx⟩

theorem repair_literal {f : CNF Nat} (signs : repairSigns f = true) {r : Clause Nat}
    (hr : r ∈ f) {l : Literal Nat} (hl : l ∈ r) (a : Assignment) :
    reflectAssignment f a l.1 = l.2 ↔ a l.1 = true := by
  have reads : referenceBit f l.1 = l.2 := beq_iff_eq.mp
    (List.all_eq_true.mp signs l (List.mem_flatten.mpr ⟨r,hr,hl⟩))
  unfold reflectAssignment
  rw [reads]
  cases a l.1 <;> cases l.2 <;> decide

theorem parity_repair_pruning_exact {q : Query} (separate : (q.1.flatMap AffineEquation.vars).Nodup)
    (signs : repairSigns q.2 = true) : Satisfiable (q.1,repairCore q) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,board,core⟩
    let b := reflectAssignment q.2 a
    have undo : reflectAssignment q.2 b = a := by
      funext v
      dsimp [b,reflectAssignment]
      cases a v <;> cases referenceBit q.2 v <;> rfl
    have affine : (reflectedBoard q).Holds b := (reflected_board_exact q b).mpr (undo.symm ▸ board)
    have separated : ((reflectedBoard q).flatMap AffineEquation.vars).Nodup := by
      simpa [reflectedBoard,List.flatMap_map,reflectParityRow] using separate
    obtain ⟨z,zFit,up,shape⟩ := canonical_parity_repair separated affine
    refine ⟨_,(reflected_board_exact q z).mp zFit,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    apply (Clause.eval_eq_true_iff ..).mpr
    cases paid : paidByRepair (defectMenus (reflectedBoard q)) r with
    | true =>
      obtain ⟨l,hl,value⟩ := paid_by_repair_has_true_literal shape paid
      exact ⟨l,hl,(repair_literal signs hr hl z).mpr value⟩
    | false =>
      have kept : r ∈ repairCore q := List.mem_filter.mpr ⟨hr,by simp [paid]⟩
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp core r kept)
      have previous : b l.1 = true := (repair_literal signs hr hl b).mp (undo.symm ▸ value)
      exact ⟨l,hl,(repair_literal signs hr hl z).mpr (up _ previous)⟩
  · rintro ⟨a,board,fit⟩
    refine ⟨a,board,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r kept
    exact (CNF.eval_eq_true_iff ..).mp fit r (List.mem_filter.mp kept).1

theorem trimmed_parity_query_exact {q : Query} (ready : repairReady q = true) :
    Satisfiable (trimmedParityQuery q) ↔ Satisfiable q := by
  have parts : (q.1.flatMap AffineEquation.vars).Nodup ∧ repairSigns q.2 = true := by
    simpa [repairReady] using ready
  have cleanView : Satisfiable (trimmedParityQuery q) ↔ Satisfiable (q.1,repairCore q) := by
    simp only [Satisfiable,trimmedParityQuery,clean_eval]
  exact cleanView.trans (parity_repair_pruning_exact parts.1 parts.2)

theorem solve_shared_parity_exact {q : Query} {out : Bool} (hit : solveSharedParity q = some out) :
    out = true ↔ Satisfiable q := by
  by_cases ready : repairReady q = true
  · have localHit : solveParityDefects (trimmedParityQuery q) = some out := by
      simpa [solveSharedParity,ready] using hit
    exact (solve_parity_defects_exact localHit).trans (trimmed_parity_query_exact ready)
  · simp [solveSharedParity,ready] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
