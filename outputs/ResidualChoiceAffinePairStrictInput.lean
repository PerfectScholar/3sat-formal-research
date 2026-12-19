import ResidualChoiceAffinePairSeparationCertificate

namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.Strict

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SemanticSupport

def input : CNF Nat := [
  [(4,true),(2,true),(5,true)],
  [(4,true),(2,true),(5,false)],
  [(4,false),(2,true),(5,false)],
  [(1,true),(4,false),(5,true)],
  [(6,true),(2,false),(7,true)],
  [(6,true),(2,false),(7,false)],
  [(6,false),(2,false),(7,false)],
  [(1,false),(6,false),(7,true)],
  [(8,true),(3,true),(9,true)],
  [(9,false),(3,true),(9,false)],
  [(2,true),(8,false),(9,true)],
  [(10,true),(3,false),(11,true)],
  [(11,false),(3,false),(11,false)],
  [(2,false),(10,false),(11,true)],
  [(12,true),(3,true),(13,true)],
  [(9,true),(3,true),(13,false)],
  [(1,true),(12,false),(13,true)],
  [(14,true),(3,false),(15,true)],
  [(11,true),(3,false),(15,false)],
  [(1,false),(14,false),(15,true)]
]

def proposedDenials : CNF Nat := [
  [(1,false),(4,true)],
  [(1,false),(5,false)],
  [(1,true),(6,true)],
  [(1,true),(7,false)],
  [(1,false),(8,true)],
  [(1,true),(10,true)],
  [(1,false),(13,false)],
  [(1,true),(15,false)],
  [(2,true),(4,true)],
  [(2,true),(5,false)],
  [(2,false),(6,true)],
  [(2,false),(7,false)],
  [(2,false),(8,true)],
  [(2,true),(10,true)],
  [(2,false),(13,false)],
  [(2,true),(15,false)],
  [(3,false),(4,true)],
  [(3,false),(5,false)],
  [(3,true),(6,true)],
  [(3,true),(7,false)],
  [(3,true),(8,true)],
  [(3,true),(9,false)],
  [(3,false),(10,true)],
  [(3,false),(11,false)],
  [(3,true),(12,true)],
  [(3,true),(13,false)],
  [(3,false),(14,true)],
  [(3,false),(15,false)],
  [(4,true),(6,true)],
  [(4,true),(7,false)],
  [(4,true),(9,false)],
  [(5,false),(6,true)],
  [(5,false),(7,false)],
  [(5,false),(9,false)],
  [(6,true),(11,false)],
  [(7,false),(11,false)],
  [(8,true),(10,true)],
  [(8,true),(11,false)],
  [(8,true),(14,true)],
  [(8,true),(15,false)],
  [(9,false),(10,true)],
  [(9,false),(11,false)],
  [(9,false),(14,true)],
  [(9,false),(15,false)],
  [(10,true),(12,true)],
  [(10,true),(13,false)],
  [(11,false),(12,true)],
  [(11,false),(13,false)],
  [(12,true),(15,false)],
  [(13,false),(14,true)],
  [(13,false),(15,false)]
]

def expectedAt (l : Literal Nat) : CNF Nat :=
  ((BinaryAffine.boundary input).filter
    (fun m => proposedDenials.contains (AffinePairClosure.denial l m))).map
      (AffinePairClosure.denial l)

def firstFacts : CNF Nat := (BinaryAffine.boundary input).flatMap expectedAt

def first : CNF Nat := input ++ firstFacts

def supports : List (List Nat) := [[1,2,4,6,8,12],[3,4,6,10,14],[1,3,4,7,8,9,10,12,14],[2,5,6,8,10,12,14],[3,4,6,8,9,10,13,14],[2,6,8,10,11,12],[4,6,8,10,12],[1,3,4,8,10,14]]

theorem signs_separate : Certificate.separates first supports = true := by decide +kernel

theorem first_edges_nil : BinaryQuotient.edges first = [] := Certificate.separates_edges signs_separate

theorem input_nodup : input.dedup = input := by decide +kernel

theorem input_width_three : ∀ r ∈ input, r.length = 3 := by
  have h : input.all (fun r => r.length == 3) = true := by decide +kernel
  exact fun _ hr => beq_iff_eq.mp (List.all_eq_true.mp h _ hr)

theorem first_facts_fresh : firstFacts.dedup.filter (fun r => !(input.contains r)) = firstFacts := by
  decide +kernel

theorem first_binary_live : AffinePairClosure.binaryReject first = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  apply (AffinePairClosure.binaryReject_exact _).mp hit
  exact ⟨Certificate.value (supports.headD []),by decide +kernel⟩

def prepared : CNF Nat := (HornPair.clean (HornPair.quotientWith first [])).dedup

theorem prepare_first : BinaryQuotient.prepare first = prepared := by
  simp [prepared,BinaryQuotient.prepare,BinaryQuotient.contract,first_edges_nil]

theorem prepare_no_drop : first.numVars ≤ (BinaryQuotient.prepare first).numVars := by
  rw [prepare_first]
  decide +kernel

set_option maxHeartbeats 1550000 in
theorem input_unsatisfiable : ¬ input.Satisfiable := by
  rintro ⟨a,model⟩
  have each := (CNF.eval_eq_true_iff ..).mp model
  have opposite : a 1 ≠ a 2 := by
    have h1 := each [(4,true),(2,true),(5,true)] (by decide +kernel)
    have h2 := each [(4,true),(2,true),(5,false)] (by decide +kernel)
    have h3 := each [(4,false),(2,true),(5,false)] (by decide +kernel)
    have h4 := each [(1,true),(4,false),(5,true)] (by decide +kernel)
    have h5 := each [(6,true),(2,false),(7,true)] (by decide +kernel)
    have h6 := each [(6,true),(2,false),(7,false)] (by decide +kernel)
    have h7 := each [(6,false),(2,false),(7,false)] (by decide +kernel)
    have h8 := each [(1,false),(6,false),(7,true)] (by decide +kernel)
    cases x : a 1 <;> cases y : a 2 <;>
      cases p : a 4 <;> cases q : a 5 <;> cases r : a 6 <;> cases s : a 7 <;>
      simp_all [Clause.eval_cons,Literal.eval]
  have equal : a 1 = a 2 := by
    have h9 := each [(8,true),(3,true),(9,true)] (by decide +kernel)
    have h10 := each [(9,false),(3,true),(9,false)] (by decide +kernel)
    have h11 := each [(2,true),(8,false),(9,true)] (by decide +kernel)
    have h12 := each [(10,true),(3,false),(11,true)] (by decide +kernel)
    have h13 := each [(11,false),(3,false),(11,false)] (by decide +kernel)
    have h14 := each [(2,false),(10,false),(11,true)] (by decide +kernel)
    have h15 := each [(12,true),(3,true),(13,true)] (by decide +kernel)
    have h16 := each [(9,true),(3,true),(13,false)] (by decide +kernel)
    have h17 := each [(1,true),(12,false),(13,true)] (by decide +kernel)
    have h18 := each [(14,true),(3,false),(15,true)] (by decide +kernel)
    have h19 := each [(11,true),(3,false),(15,false)] (by decide +kernel)
    have h20 := each [(1,false),(14,false),(15,true)] (by decide +kernel)
    cases z : a 3
    · have vz : a 9 = false := by simpa [Clause.eval_cons,Literal.eval,z] using h10
      have port : a 8 = true := by simpa [Clause.eval_cons,Literal.eval,z,vz] using h9
      have right : a 2 = true := by simpa [Clause.eval_cons,Literal.eval,port,vz] using h11
      have endp : a 13 = false := by simpa [Clause.eval_cons,Literal.eval,z,vz] using h16
      have head : a 12 = true := by simpa [Clause.eval_cons,Literal.eval,z,endp] using h15
      have left : a 1 = true := by simpa [Clause.eval_cons,Literal.eval,head,endp] using h17
      exact left.trans right.symm
    · have vz : a 11 = false := by simpa [Clause.eval_cons,Literal.eval,z] using h13
      have port : a 10 = true := by simpa [Clause.eval_cons,Literal.eval,z,vz] using h12
      have right : a 2 = false := by simpa [Clause.eval_cons,Literal.eval,port,vz] using h14
      have endp : a 15 = false := by simpa [Clause.eval_cons,Literal.eval,z,vz] using h19
      have head : a 14 = true := by simpa [Clause.eval_cons,Literal.eval,z,endp] using h18
      have left : a 1 = false := by simpa [Clause.eval_cons,Literal.eval,head,endp] using h20
      exact left.trans right.symm
  exact opposite equal

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.Strict
