import ResidualTwoPinChoiceNative
import ResidualOppositeBinaryBalanceFeedbackNative

/-! Recover the common source of the three numbered copies before forming a
feedback catalogue. Recompilation checks the complete activation formula. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.OppositeBinaryBalance.Feedback

set_option maxRecDepth 8500
set_option maxHeartbeats 2300000

def negativeMark (offset index : Nat) : Literal Nat := (slotName 0 offset index,false)

def findMark (p : (CNF Nat × Nat)) (offset : Nat) : Option (Clause Nat) :=
  p.1.find? fun r => r.contains (negativeMark offset p.2)

def readOrigin (l : Literal Nat) : Literal Nat := (l.1 / 9,l.2)

def origin0 (l : Literal Nat) : Bool := l.1 % 9 == 6

def readBlock (p : Clause Nat × Clause Nat) : Clause Nat :=
  ((p.1 ++ p.2).filter origin0).map readOrigin

def readAt (p : CNF Nat × Nat) : CNF Nat :=
  match findMark p 3, findMark p 4 with
  | some mid, some last => [readBlock (mid,last)]
  | _, _ => []

def recover (f : CNF Nat) : CNF Nat :=
  (List.range f.length).flatMap fun i => readAt (f,i)

def sameLiterals (p : Clause Nat × Clause Nat) : Bool :=
  p.1.all p.2.contains && p.2.all p.1.contains

theorem sameLiterals_exact (r s : Clause Nat) :
    sameLiterals (r,s) = true ↔ ∀ l : Literal Nat, l ∈ r ↔ l ∈ s := by
  simp only [sameLiterals,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨toS,toR⟩ l
    exact ⟨toS l,toR l⟩
  · intro same
    exact ⟨fun l => (same l).mp,fun l => (same l).mpr⟩

def representedBy (p : CNF Nat × CNF Nat) : Bool :=
  p.1.all fun r => p.2.any fun s => sameLiterals (r,s)

def sameClauses (p : CNF Nat × CNF Nat) : Bool :=
  representedBy p && representedBy (p.2,p.1)

theorem representedBy_exact (f g : CNF Nat) :
    representedBy (f,g) = true ↔ ∀ r ∈ f, ∃ s ∈ g, ∀ l : Literal Nat, l ∈ r ↔ l ∈ s := by
  simp only [representedBy,List.all_eq_true,List.any_eq_true,sameLiterals_exact]

private theorem clause_eval_eq {r s : Clause Nat} (same : ∀ l : Literal Nat, l ∈ r ↔ l ∈ s)
    (a : Assignment) : r.eval a = true ↔ s.eval a = true := by
  simp only [Clause.eval_eq_true_iff]
  constructor <;> rintro ⟨l,inRow,hit⟩
  · exact ⟨l,(same l).mp inRow,hit⟩
  · exact ⟨l,(same l).mpr inRow,hit⟩

theorem sameClauses_eval {f g : CNF Nat} (checked : sameClauses (f,g) = true) (a : Assignment) :
    f.eval a = true ↔ g.eval a = true := by
  have ⟨left,right⟩ := Bool.and_eq_true_iff.mp checked
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro fit s inG
    obtain ⟨r,inF,same⟩ := (representedBy_exact g f).mp right s inG
    exact (clause_eval_eq same a).mpr (fit r inF)
  · intro fit r inF
    obtain ⟨s,inG,same⟩ := (representedBy_exact f g).mp left r inF
    exact (clause_eval_eq same a).mpr (fit s inG)

theorem sameClauses_of_same_rows {f g : CNF Nat} (same : ∀ r : Clause Nat, r ∈ f ↔ r ∈ g) :
    sameClauses (f,g) = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨(representedBy_exact f g).mpr (fun r h => ⟨r,(same r).mp h,fun _ => Iff.rfl⟩),
    (representedBy_exact g f).mpr (fun r h => ⟨r,(same r).mpr h,fun _ => Iff.rfl⟩)⟩

def validates (p : CNF Nat × CNF Nat) : Bool :=
  EUThreeSAT.syntaxCheck p.2 && sameClauses (p.1,assemble p.2)

def unwrap (f : CNF Nat) : Option (CNF Nat) :=
  let g := recover f
  if validates (f,g) then some g else none

theorem unwrap_exact {f g : CNF Nat} (hit : unwrap f = some g) :
    g.IsExactThreeDistinct ∧ (f.Satisfiable ↔ g.Satisfiable) := by
  change (if validates (f,recover f) then some (recover f) else none) = some g at hit
  split at hit
  · rename_i ready
    obtain rfl := Option.some.inj hit
    have ⟨shape,signs⟩ := Bool.and_eq_true_iff.mp ready
    have narrow := (EUThreeSAT.syntaxCheck_iff _).mp shape
    refine ⟨narrow,(exists_congr (sameClauses_eval signs)).trans ?_⟩
    rw [assemble_eq]
    exact encoded_sat narrow
  · contradiction

def decideRecovered (f : CNF Nat) : Option Bool :=
  (unwrap f).bind fun g => CanonicalResidual.OppositeBinaryBalance.Feedback.decide ([],g)

theorem decideRecovered_exact {f : CNF Nat} {b : Bool} (hit : decideRecovered f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold decideRecovered at hit
  cases h : unwrap f with
  | none => simp [h] at hit
  | some g =>
      rw [h,Option.bind_some] at hit
      have solve := CanonicalResidual.OppositeBinaryBalance.Feedback.decide_exact hit
      have raw : CanonicalResidual.PhaseJoin.AffineClauseVolume.Satisfiable ([],g) ↔ g.Satisfiable := by
        constructor
        · rintro ⟨a,_,ok⟩
          exact ⟨a,ok⟩
        · rintro ⟨a,ok⟩
          exact ⟨a,fun _ h => (List.not_mem_nil h).elim,ok⟩
      exact solve.trans (raw.trans (unwrap_exact h).2.symm)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
