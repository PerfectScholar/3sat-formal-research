import ResidualChoiceFrontierMajorityValueSplitSignedProjection

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedBarrier

open Cslib.Logic.PL

def signedNAE : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

private def one (i : Nat) (x : Nat) : Bool := x == i

theorem signedNAE_majority_failure : ¬ BoundaryStates.MajorityClosed (fun b => signedNAE.eval b = true) := by
  intro rule
  have no : signedNAE.eval (fun x => BoundaryStates.majority (one 0 x) (one 1 x) (one 2 x)) = false := by
    decide
  have yes := rule (one 0) (one 1) (one 2) (by decide) (by decide) (by decide)
  change signedNAE.eval (fun x => BoundaryStates.majority (one 0 x) (one 1 x) (one 2 x)) = true at yes
  rw [no] at yes
  contradiction

theorem signedNAE_no_complementary_projection {ts : Network} {op : Operations} {pos neg : Nat → Nat}
    (closed : ∀ t ∈ ts,TableClosedBy op t)
    (opposite : ∀ x ∈ [0,1,2],ComplementAt (Holds ts) (pos x) (neg x)) :
    ¬ ∀ b,Projected (Holds ts) pos [0,1,2] b ↔ signedNAE.eval b = true :=
  projection_obstruction (holds_closed_by closed) opposite signedNAE_majority_failure

private def controlRows : List Ties.Point := [(escape,before),(before,escape)]

def complementControl : Table := ([0,1],controlRows.map Ties.word)

private theorem control_eval (a : Assignment) :
    eval complementControl a = true ↔ (a 0,a 1) ∈ controlRows := Ties.pair_eval ..

private theorem control_closed : TableClosedBy phaseRule complementControl := by
  have rows : Ties.checked (Ties.pointVote (escape,escape)) controlRows = true := by decide
  intro a b c ha hb hc
  exact (control_eval _).mpr ((Ties.checked_iff ..).mp rows _ ((control_eval a).mp ha)
    _ ((control_eval b).mp hb) _ ((control_eval c).mp hc))

private theorem control_complement : ComplementAt (Holds [complementControl]) 0 1 := by
  intro a valid
  have pt := (control_eval a).mp (valid _ List.mem_cons_self)
  simp only [controlRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pt
  rcases pt with ⟨p,n⟩ | ⟨p,n⟩ <;> rw [p,n] <;> decide

theorem complement_control_compiles : ∃ g,compileChecked [complementControl] [(0,1)] = some g := by
  apply (compileChecked_total ..).mpr
  refine ⟨⟨phaseRule,fun t h => ?_⟩,fun p h => ?_⟩
  · rw [List.mem_singleton.mp h]
    exact control_closed
  · rw [List.mem_singleton.mp h]
    exact control_complement

theorem control_both_values_survive (b : Nat → Bool) :
    Projected (Holds [complementControl]) id [0] b := by
  let a (x : Nat) : Value :=
    if x = 0 then (if b 0 then escape else before) else (if b 0 then before else escape)
  refine ⟨a,fun t used => ?_,fun x used => ?_⟩
  · rw [List.mem_singleton.mp used]
    apply (control_eval _).mpr
    cases h : b 0 <;> simp [controlRows,a,h]
  · rw [List.mem_singleton.mp used]
    cases h : b 0 <;> simp [a,h]

/- The same NAE relation with one port per variable and a different singleton polarity. -/
private def singleRows : List Word :=
  [[before,before,before],[before,escape,before],[after,before,escape],
    [escape,before,escape],[escape,escape,after],[escape,escape,escape]]

def singlePortNAE : Table := ([0,1,2],singleRows)

def singlePortRule : Operations := Ties.rule fun x => if x = 1 then before else escape

def signRead (a : Assignment) (x : Nat) : Bool := if x = 0 then decode (a x) else !decode (a x)

private def joinedRow (a b c : Word) : Word := [
  singlePortRule.apply 0 (a.getD 0 before) (b.getD 0 before) (c.getD 0 before),
  singlePortRule.apply 1 (a.getD 1 before) (b.getD 1 before) (c.getD 1 before),
  singlePortRule.apply 2 (a.getD 2 before) (b.getD 2 before) (c.getD 2 before)]

theorem singlePortNAE_closed : TableClosedBy singlePortRule singlePortNAE := by
  have check : (singleRows.all fun a => singleRows.all fun b => singleRows.all fun c =>
    singleRows.contains (joinedRow a b c)) = true := by decide +kernel
  intro a b c ha hb hc
  change singleRows.contains [a 0,a 1,a 2] = true at ha
  change singleRows.contains [b 0,b 1,b 2] = true at hb
  change singleRows.contains [c 0,c 1,c 2] = true at hc
  have rowA := List.all_eq_true.mp check _ (List.contains_iff_mem.mp ha)
  have rowB := List.all_eq_true.mp rowA _ (List.contains_iff_mem.mp hb)
  exact List.all_eq_true.mp rowB _ (List.contains_iff_mem.mp hc)

private def matchesTriple (u v w : Bool) (r : Word) : Bool :=
  (decode (r.getD 0 before) == u) && ((!decode (r.getD 1 before)) == v) && ((!decode (r.getD 2 before)) == w)

private theorem reads_test (u v w : Bool) : singleRows.any (matchesTriple u v w) =
    ((u || v || w) && (!u || !v || !w)) := by
  cases u <;> cases v <;> cases w <;> decide

private theorem nae_test (b : Nat → Bool) : signedNAE.eval b =
    ((b 0 || b 1 || b 2) && (!b 0 || !b 1 || !b 2)) := by
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    simp [signedNAE,CNF.eval,Clause.eval,Literal.eval,h0,h1,h2]

private theorem listed_width (r : Word) (used : r ∈ singleRows) : r.length = 3 := by
  simp only [singleRows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem singlePortNAE_projects (b : Nat → Bool) : signedNAE.eval b = true ↔
    ∃ a,eval singlePortNAE a = true ∧ ∀ x ∈ [0,1,2],signRead a x = b x := by
  rw [nae_test,← reads_test]
  constructor
  · intro tests
    obtain ⟨r,used,read⟩ := List.any_eq_true.mp tests
    let a (x : Nat) : Value := r.getD x before
    have row : [a 0,a 1,a 2] = r := by
      have len := listed_width r used
      rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨last,rest⟩⟩⟩⟩ <;> simp_all [a]
    refine ⟨a,?_,fun x live => ?_⟩
    · change singleRows.contains [a 0,a 1,a 2] = true
      rw [row]
      exact List.contains_iff_mem.mpr used
    · have bits : (signRead a 0 = b 0 ∧ signRead a 1 = b 1) ∧ signRead a 2 = b 2 := by
        simpa [matchesTriple,signRead,a,Bool.and_eq_true,beq_iff_eq] using read
      simp only [List.mem_cons,List.not_mem_nil,or_false] at live
      rcases live with rfl | rfl | rfl
      · exact bits.1.1
      · exact bits.1.2
      · exact bits.2
  · rintro ⟨a,model,read⟩
    have used := List.contains_iff_mem.mp (show singleRows.contains [a 0,a 1,a 2] = true from model)
    refine List.any_eq_true.mpr ⟨[a 0,a 1,a 2],used,?_⟩
    have a0 : decode (a 0) = b 0 := read 0 (by simp)
    have a1 : (!decode (a 1)) = b 1 := read 1 (by simp)
    have a2 : (!decode (a 2)) = b 2 := read 2 (by simp)
    change (decode (a 0) == b 0) && ((!decode (a 1)) == b 1) && ((!decode (a 2)) == b 2) = true
    simp [a0,a1,a2]

theorem singlePortNAE_binary :
    (∀ t ∈ pairs singlePortNAE,t.1.length ≤ 2 ∧ TableClosedBy singlePortRule t) ∧
    ∀ b,signedNAE.eval b = true ↔
      ∃ a,Holds (pairs singlePortNAE) a ∧ ∀ x ∈ [0,1,2],signRead a x = b x := by
  refine ⟨fun t used => ⟨(pair_properties used).2.1,pairs_closed_by singlePortNAE_closed used⟩,fun b => ?_⟩
  exact (singlePortNAE_projects b).trans (exists_congr (fun a =>
    and_congr (pairs_exact_by singlePortNAE_closed a).symm Iff.rfl))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedBarrier
