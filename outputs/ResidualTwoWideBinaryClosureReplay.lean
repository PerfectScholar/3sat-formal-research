import ResidualTwoWideBinaryClosure
import ResidualImplicationSyndromeScaffoldModNineSignedTriplesReplay

namespace CanonicalResidual.TwoWideBinaryClosure.Replay

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows candidates full)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Barrier (render)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.SignedTriples.Replay
  (withoutBridge)

set_option maxHeartbeats 1850000
set_option maxRecDepth 15000

def stripped : CNF Nat := render withoutBridge

private def positive (x y z : Nat) : Clause Nat := [(x,true),(y,true),(z,true)]
private def edge (x y : Nat) : Clause Nat := [(x,false),(y,false)]

private theorem edge_forces {a : Nat → Bool} {x y : Nat}
    (h : (edge x y).eval a = true) (active : a x = true) : a y = false := by
  cases hy : a y <;> simp [edge,Clause.eval,Literal.eval,active,hy] at h ⊢

private theorem edge_forces_left {a : Nat → Bool} {x y : Nat}
    (h : (edge x y).eval a = true) (active : a y = true) : a x = false := by
  cases hx : a x <;> simp [edge,Clause.eval,Literal.eval,active,hx] at h ⊢

private theorem unit {a : Nat → Bool} {v : Nat} (h : Clause.eval a [(v,false)] = true) : a v = false := by
  simpa [Clause.eval,Literal.eval] using h

private theorem derives {q r s : Clause Nat} (offered : q ∈ candidates stripped)
    (hr : r ∈ wideRows stripped) (hs : s ∈ wideRows stripped)
    (localProof : ∀ a, (base stripped).eval a = true → r.eval a = true → s.eval a = true → q.eval a = true)
    {a : Nat → Bool} (model : (frame (prepare stripped) (close (prepare stripped))).eval a = true) :
    q.eval a = true := by
  apply close_locallyClosed stripped q offered r hr s hs ?_ a model
  intro b holds
  have parts : (frame (prepare stripped) (close (prepare stripped))).eval b = true ∧
      r.eval b = true ∧ s.eval b = true := by
    simpa [full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_eq_true] using holds
  exact localProof b (Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans parts.1)).1 parts.2.1 parts.2.2

theorem stripped_units {a : Nat → Bool}
    (model : (frame (prepare stripped) (close (prepare stripped))).eval a = true) :
    a 0 = false ∧ a 6 = false ∧ a 8 = false := by
  have x0 : a 0 = false := by
    apply unit
    apply derives (r := positive 2 4 6) (s := positive 2 4 6) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_ model
    intro b w r _
    have get {x y : Nat} (h : edge x y ∈ base stripped) := (CNF.eval_eq_true_iff ..).mp w _ h
    cases h0 : b 0
    · simp [Clause.eval,Literal.eval,h0]
    · have h2 := edge_forces (get (x := 0) (y := 2) (by decide +kernel)) h0
      have h4 := edge_forces (get (x := 0) (y := 4) (by decide +kernel)) h0
      have h6 := edge_forces (get (x := 0) (y := 6) (by decide +kernel)) h0
      simp [positive,Clause.eval,Literal.eval,h2,h4,h6] at r
  have x6 : a 6 = false := by
    apply unit
    apply derives (r := positive 0 4 9) (s := positive 5 8 12) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_ model
    intro b w r s
    have get {x y : Nat} (h : edge x y ∈ base stripped) := (CNF.eval_eq_true_iff ..).mp w _ h
    cases h6 : b 6
    · simp [Clause.eval,Literal.eval,h6]
    · have h0 := edge_forces_left (get (x := 0) (y := 6) (by decide +kernel)) h6
      have h4 := edge_forces_left (get (x := 4) (y := 6) (by decide +kernel)) h6
      have h8 := edge_forces (get (x := 6) (y := 8) (by decide +kernel)) h6
      have h12 := edge_forces (get (x := 6) (y := 12) (by decide +kernel)) h6
      have h9 : b 9 = true := by simpa [positive,Clause.eval,Literal.eval,h0,h4] using r
      have h5 : b 5 = true := by simpa [positive,Clause.eval,Literal.eval,h8,h12] using s
      have denied := edge_forces (get (x := 5) (y := 9) (by decide +kernel)) h5
      simp [h9] at denied
  have x8 : a 8 = false := by
    apply unit
    apply derives (r := positive 1 6 12) (s := positive 1 6 12) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_ model
    intro b w r _
    have get {x y : Nat} (h : edge x y ∈ base stripped) := (CNF.eval_eq_true_iff ..).mp w _ h
    cases h8 : b 8
    · simp [Clause.eval,Literal.eval,h8]
    · have h1 := edge_forces_left (get (x := 1) (y := 8) (by decide +kernel)) h8
      have h6 := edge_forces_left (get (x := 6) (y := 8) (by decide +kernel)) h8
      have h12 := edge_forces (get (x := 8) (y := 12) (by decide +kernel)) h8
      simp [positive,Clause.eval,Literal.eval,h1,h6,h12] at r
  exact ⟨x0,x6,x8⟩

theorem stripped_frame_unsat : ¬ (frame (prepare stripped) (close (prepare stripped))).Satisfiable := by
  rintro ⟨a,model⟩
  have reject : Clause.eval a ([] : Clause Nat) = true := by
    apply close_locallyClosed stripped [] (by decide +kernel) (positive 0 6 8) (by decide +kernel)
      (positive 0 6 8) (by decide +kernel) ?_ a model
    intro b h
    have parts : (frame (prepare stripped) (close (prepare stripped))).eval b = true ∧
        (positive 0 6 8).eval b = true := by
      simpa [full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_eq_true] using h
    obtain ⟨x0,x6,x8⟩ := stripped_units parts.1
    simp [positive,Clause.eval,Literal.eval,x0,x6,x8] at parts
  simp [Clause.eval_nil] at reject

theorem stripped_decision (k cap : Nat) : tryClosed k cap stripped = some false := by
  have dead := (GuardImplicationTable.conflict_exact (binary_frame (close_sublist (prepare stripped)))).mpr
    stripped_frame_unsat
  change (GuardImplicationTable.build (frame (prepare stripped) (close (prepare stripped)))).1 = true at dead
  have verdict : certify (prepare stripped) (close (prepare stripped)) = some false := by
    simp [certify,dead]
  simp [tryClosed,finish,verdict]

def gate (x : Nat) : CNF Nat :=
  [[(x,false),(3,true),(x+4,true)],[(x,false),(3,true),(x+4,false)]]

def gateExample (polarity : Bool) : CNF Nat :=
  ([[(3,false)]] ++ ([0,1,2] : List Nat).flatMap gate) ++ [[(0,polarity),(1,true),(2,true)]]

theorem negative_case_unsat : ¬ (gateExample true).Satisfiable := by
  rintro ⟨a,model⟩
  have source := (CNF.eval_eq_true_iff ..).mp model
  have off3 := unit (source [(3,false)] (by decide +kernel))
  have forced (x : Nat) (hx : x ∈ ([0,1,2] : List Nat)) : a x = false := by
    have rows : gate x ⊆ gateExample true := by
      intro r used
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,used⟩))
    have high := source _ (rows (show [(x,false),(3,true),(x+4,true)] ∈ gate x by simp [gate]))
    have low := source _ (rows (show [(x,false),(3,true),(x+4,false)] ∈ gate x by simp [gate]))
    cases h : a (x+4) <;> simp [Clause.eval,Literal.eval,off3,h] at high low ⊢ <;> assumption
  have top := source (positive 0 1 2) (by decide +kernel)
  simp [positive,Clause.eval,Literal.eval,forced 0 (by simp),forced 1 (by simp),forced 2 (by simp)] at top

theorem positive_case_sat : (gateExample false).Satisfiable := by
  refine ⟨fun _ => false,?_⟩
  decide +kernel

def verify : IO Unit := do
  let selected : CNF Nat := [[],[(0,false)],[(1,false)],[(2,false)]]
  let negative : Problem := (base (gateExample true),wideRows (gateExample true),selected)
  let positive : Problem := (base (gateExample false),wideRows (gateExample false),selected)
  let first := atRound negative 1
  let second := step negative first
  let reference := atRound positive 1
  let before := certify negative first
  let after := certify negative second
  let accepted := certify positive (close positive)
  let units := ([(0,false),(1,false),(2,false)] : Clause Nat).all fun l => first.contains [l]
  if !units || before != none || after != some false || accepted != some true || !(second.contains []) then
    throw (IO.userError s!"two-wide controls failed: {repr (units,before,after,accepted,second.contains [])}")
  IO.println s!"Four selected slots, UNSAT control: three negative units in round 1, first/second verdict {repr (before,after)}, empty clause in round 2"
  IO.println s!"SAT control: first/final verdict {repr (certify positive reference,accepted)}"

#eval verify

end CanonicalResidual.TwoWideBinaryClosure.Replay
