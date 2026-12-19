import ResidualWidePairReificationUnitIndex
import ResidualWidePairConditionalFeedback
import ResidualWidePairFeedbackGuardedRelay

/-! A shared singleton batch can settle the whole formula by a satisfiable
cofactor, or return verified units to the capacity entry. -/
namespace CanonicalResidual.WidePairSupport.IndexedProbing

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (denial denial_exact)
open TwoWideBinaryClosure.Cached (Lit)
open Reification.Conditioning (inspectBranch inspectBranch_exact)
open Reification.Conditioning.UnitIndex (Cache cache inspectWith inspectWith_exact inspectBatch inspectBatch_exact)
open ConditionalCapacity

set_option maxHeartbeats 1750000
set_option maxRecDepth 17000

abbrev Report := Clause Nat × Option Bool
abbrev Reports := List Report

def catalogue (f : CNF Nat) : CNF Nat := (GuardImplicationTable.vertices f).map fun l => [l]

def reportFromCache (p : Cache × CNF Nat) : Reports :=
  (catalogue p.2).map fun q => (q,inspectWith p.1 (p.2,q))

def report (f : CNF Nat) : Reports := reportFromCache (cache f,f)

def hasModel (rs : Reports) : Bool := rs.any fun r => r.2 == some true

def units (rs : Reports) : CNF Nat := (rs.filter fun r => r.2 == some false).map Prod.fst

def afterReport (f : CNF Nat) (rs : Reports) : Option Bool :=
  if hasModel rs then some true
  else let marks := units rs
       if marks.isEmpty then none else Capacity.inspect (unitPrep (f ++ marks))

def tryBatch (f : CNF Nat) : Option Bool := afterReport f (report f)

def later (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (Feedback.tryClosed k cap f).orElse fun _ => Feedback.older k cap f

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (Capacity.inspect f).orElse fun _ => (tryBatch f).orElse fun _ => later k cap f

theorem catalogue_size (f : CNF Nat) : (catalogue f).length = 2 * f.numVars := by
  rw [catalogue,List.length_map,GuardImplicationTable.vertices_size,Nat.two_mul]

private theorem catalogue_singleton {f : CNF Nat} {q : Clause Nat} (offered : q ∈ catalogue f) :
    ∃ l : Lit, q = [l] := by
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp offered
  exact ⟨l,rfl⟩

theorem report_from_batch (f : CNF Nat) : report f = (catalogue f).zip (inspectBatch f (catalogue f)) := by
  simp only [report,reportFromCache,inspectWith_exact,inspectBatch_exact]
  simpa only [List.map_id,id_eq] using (List.zip_map' (l := catalogue f) (f := id)
    (g := fun q => inspectBranch (f,q))).symm

theorem report_exact {f : CNF Nat} {r : Report} :
    r ∈ report f ↔ r.1 ∈ catalogue f ∧ inspectBranch (f,r.1) = r.2 := by
  simp only [report,reportFromCache,inspectWith_exact]
  constructor
  · intro used
    obtain ⟨q,offered,rfl⟩ := List.mem_map.mp used
    exact ⟨offered,rfl⟩
  · rintro ⟨offered,same⟩
    exact List.mem_map.mpr ⟨r.1,offered,Prod.ext rfl same⟩

theorem positive_sound {f : CNF Nat} (hit : hasModel (report f) = true) : f.Satisfiable := by
  obtain ⟨r,used,positive⟩ := List.any_eq_true.mp hit
  have result : inspectBranch (f,r.1) = some true := (report_exact.mp used).2.trans (beq_iff_eq.mp positive)
  obtain ⟨a,model⟩ := (inspectBranch_exact result).mp rfl
  rw [CNF.eval_restrictList] at model
  exact ⟨_,model⟩

theorem unit_sound {f : CNF Nat} {q : Clause Nat} (learned : q ∈ units (report f))
    {a : Nat → Bool} (model : f.eval a = true) : q.eval a = true := by
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp learned
  have ⟨entry,negative⟩ := List.mem_filter.mp used
  have ⟨offered,reports⟩ := report_exact.mp entry
  have result : inspectBranch (f,r.1) = some false := reports.trans (beq_iff_eq.mp negative)
  obtain ⟨l,shape⟩ := catalogue_singleton offered
  apply Bool.eq_true_of_not_eq_false
  intro no
  have value : a l.negate.1 = l.negate.2 := (denial_exact a r.1).mpr no l.negate (by simp [shape,denial])
  have sat : (f.restrictList (denial r.1)).Satisfiable := by
    refine ⟨a,?_⟩
    rw [shape]
    change (f.restrict l.negate.1 l.negate.2).eval a = true
    exact (CNF.eval_restrict_of_eq value).trans model
  exact Bool.false_ne_true ((inspectBranch_exact result).mpr sat)

theorem learned_units (f : CNF Nat) : ∀ q ∈ units (report f), q.length = 1 := by
  intro q learned
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp learned
  obtain ⟨l,same⟩ := catalogue_singleton (report_exact.mp (List.mem_filter.mp used).1).1
  rw [same]
  rfl

theorem with_units_eval (f : CNF Nat) (a : Nat → Bool) : (f ++ units (report f)).eval a = f.eval a := by
  rw [CNF.eval_append,Bool.eq_iff_iff,Bool.and_eq_true_iff]
  exact ⟨And.left,fun model => ⟨model,(CNF.eval_eq_true_iff ..).mpr fun _ used => unit_sound used model⟩⟩

theorem tryBatch_exact {f : CNF Nat} {b : Bool} (hit : tryBatch f = some b) : b = true ↔ f.Satisfiable := by
  cases pos : hasModel (report f) with
  | true =>
    have bTrue : b = true := by simpa [tryBatch,afterReport,pos,eq_comm] using hit
    exact ⟨fun _ => positive_sound pos,fun _ => bTrue⟩
  | false =>
    cases empty : (units (report f)).isEmpty with
    | true => simp [tryBatch,afterReport,pos,empty] at hit
    | false =>
      have after : Capacity.inspect (unitPrep (f ++ units (report f))) = some b := by
        simpa [tryBatch,afterReport,pos,empty] using hit
      exact (Capacity.inspect_exact after).trans ((unitPrep_exact _).trans
        (by simp only [CNF.Satisfiable,with_units_eval]))

theorem tryBatch_accepts {f : CNF Nat} {q : Clause Nat} (offered : q ∈ catalogue f)
    (solved : inspectBranch (f,q) = some true) : tryBatch f = some true := by
  have found : (q,some true) ∈ report f := report_exact.mpr ⟨offered,solved⟩
  have hit : hasModel (report f) = true := List.any_eq_true.mpr ⟨_,found,rfl⟩
  simp [tryBatch,afterReport,hit]

theorem tryBatch_rejects_of_opposite_units {f : CNF Nat} {l : Lit} (named : l.1 ∈ f.vars)
    (left : inspectBranch (f,[l]) = some false) (right : inspectBranch (f,[l.negate]) = some false) :
    tryBatch f = some false := by
  have unit (m : Lit) (scope : m.1 ∈ f.vars) (answer : inspectBranch (f,[m]) = some false) :
      [m] ∈ units (report f) := by
    have offered : [m] ∈ catalogue f := List.mem_map_of_mem ((GuardImplicationTable.vertices_mem f m).mpr scope)
    have hit : ([m],some false) ∈ report f := report_exact.mpr ⟨offered,answer⟩
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hit,rfl⟩,rfl⟩
  have noModel : ¬ (base (f ++ units (report f))).Satisfiable := by
    rintro ⟨a,model⟩
    have held (m : Lit) (used : [m] ∈ units (report f)) : a m.1 = m.2 := by
      have row : [m] ∈ base (f ++ units (report f)) := List.mem_filter.mpr ⟨List.mem_append_right _ used,rfl⟩
      have clause := (CNF.eval_eq_true_iff ..).mp model [m] row
      simpa [Clause.eval_cons,Literal.eval_eq_true_iff] using clause
    have yes := held l (unit l named left)
    have no := held l.negate (unit l.negate named right)
    rcases l with ⟨v,b⟩
    cases b <;> simp_all [Std.Sat.Literal.negate]
  have pos : hasModel (report f) = false := Bool.eq_false_iff.mpr fun hit => by
    obtain ⟨a,model⟩ := positive_sound hit
    apply noModel
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun q used => ?_⟩
    exact (CNF.eval_eq_true_iff ..).mp ((with_units_eval f a).trans model) q (List.mem_filter.mp used).1
  have marks : (units (report f)).isEmpty = false := Bool.eq_false_iff.mpr fun empty => by
    have seen := unit l named left
    rw [List.isEmpty_iff.mp empty] at seen
    exact List.not_mem_nil seen
  have unsat : Capacity.inspect (unitPrep (f ++ units (report f))) = some false := beq_iff_eq.mp
    (Feedback.BinaryChains.GuardedRelay.unit_step_keeps_binary_refutation noModel)
  simp [tryBatch,afterReport,pos,marks,unsat]

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases direct : Capacity.inspect f with
  | some v =>
    have eq : v = b := by simpa [decideCNF,direct] using hit
    exact Capacity.inspect_exact (eq ▸ direct)
  | none =>
    cases batch : tryBatch f with
    | some v =>
      have eq : v = b := by simpa [decideCNF,direct,batch] using hit
      exact tryBatch_exact (eq ▸ batch)
    | none => exact Feedback.decideCNF_exact (by simpa [Feedback.decideCNF,decideCNF,direct,batch,later] using hit)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (prior : Feedback.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases direct : Capacity.inspect f with
  | some v => simpa [Feedback.decideCNF,decideCNF,direct] using prior
  | none =>
    cases batch : tryBatch f with
    | none => simpa [Feedback.decideCNF,decideCNF,direct,batch,later] using prior
    | some v =>
      have eq : v = b := Bool.eq_iff_iff.mpr ((tryBatch_exact batch).trans (Feedback.decideCNF_exact prior).symm)
      simp [decideCNF,direct,batch,eq]

end CanonicalResidual.WidePairSupport.IndexedProbing
