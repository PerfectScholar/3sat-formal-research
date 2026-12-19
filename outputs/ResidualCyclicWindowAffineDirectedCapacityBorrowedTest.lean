import ResidualCyclicWindowAffineDirectedCapacityBorrowedNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins (Binary)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

def pinned (f : CNF Nat) (l : Lit) : CNF Nat := [l] :: f

def inspect (f ms : CNF Nat) (l : Lit) : Bool :=
  (project (pinned f l) ms).elim false fun r => (GuardImplicationTable.build r).1

theorem inspect_sound {f ms : CNF Nat} {l : Lit} (thin : Binary f) (hit : inspect f ms l = true) :
    ¬ ∃ a,f.eval a = true ∧ ms.eval a = true ∧ l.eval a = true := by
  rintro ⟨a,body,rows,on⟩
  have narrow : Binary (pinned f l) := by
    intro r used
    rcases List.mem_cons.mp used with rfl | remains
    · change 1 ≤ 2
      decide
    · exact thin r remains
  have frame : (pinned f l).eval a = true := by
    simp only [pinned,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,on,body,Bool.and_self]
  cases reduced : project (pinned f l) ms with
  | none => simp [inspect,reduced] at hit
  | some out =>
    have binary := project_width narrow reduced
    have model := project_sound narrow reduced frame rows
    have blocked : (GuardImplicationTable.build out).1 = true := by
      simpa only [inspect,reduced,Option.elim_some] using hit
    exact ((GuardImplicationTable.conflict_exact binary).mp blocked) model

def reports (s : State) (ms : CNF Nat) : Clause Nat :=
  ms.flatten.dedup.filter (inspect s.2 ms)

def refutes (s : State) : Bool :=
  let ms := Signed.recover s
  let dead := reports s ms
  ms.any fun r => r.all (dead.contains ·)

theorem refutes_of_exhausted {s : State} {r : Clause Nat}
    (used : r ∈ Signed.recover s) (all : ∀ l ∈ r, inspect s.2 (Signed.recover s) l = true) :
    refutes s = true := by
  apply List.any_eq_true.mpr
  refine ⟨r,used,List.all_eq_true.mpr fun l hl => ?_⟩
  apply List.contains_iff_mem.mpr
  exact List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,used,hl⟩),all l hl⟩

theorem refutes_sound {s : State} (thin : Binary s.2) (hit : refutes s = true) : ¬ Satisfiable s := by
  rintro ⟨a,board,body⟩
  let ms := Signed.recover s
  have yes : ms.eval a = true := (Signed.signed_models thin body).mp (Signed.recover_sound board)
  obtain ⟨r,used,dead⟩ := List.any_eq_true.mp hit
  obtain ⟨l,present,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r used)
  have found := List.contains_iff_mem.mp (List.all_eq_true.mp dead l present)
  exact inspect_sound thin (List.mem_filter.mp found).2 ⟨a,body,yes,(Literal.eval_eq_true_iff ..).mpr on⟩

def decideOn (s : State) : Option Bool :=
  if (s.2.all AffineBinaryAbsorption.binary && refutes s) = true then some false else none

theorem decide_on_exact {s : State} {b : Bool} (hit : decideOn s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases flag : (s.2.all AffineBinaryAbsorption.binary && refutes s) = true
  · obtain ⟨thin,answer⟩ := Bool.and_eq_true_iff.mp flag
    have eq : b = false := (Option.some.inj (by simpa [decideOn,flag] using hit)).symm
    subst b
    exact iff_of_false Bool.false_ne_true
      (refutes_sound (fun r hr => of_decide_eq_true (List.all_eq_true.mp thin r hr)) answer)
  · simp [decideOn,flag] at hit

def decideDenied (s : State) (r : Clause Nat) : Option Bool := decideOn (CapacityBranch.condition s r)

theorem decide_denied_exact {s : State} {r : Clause Nat} {b : Bool} (hit : decideDenied s r = some b) :
    b = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false :=
  (decide_on_exact hit).trans (CapacityBranch.condition_exact s r)

attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev S := encPair XORSAT.encoding F
private abbrev J := encPair F F
private abbrev Out := encOption B
private abbrev O := GuardImplicationTable.encOracle

private theorem pinned_poly : ComputableInPolyTime (fun p : CNF Nat × Lit => pinned p.1 p.2) (encPair F L) F :=
  cons' (cons' (snd F L) (const [])) (fst F L)

attribute [local irreducible] pinned project GuardImplicationTable.build in
theorem inspect_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Lit => inspect p.1.1 p.1.2 p.2)
    (encPair J L) B := by
  let p := fst J L
  let l := snd J L
  let query := project_poly.comp ((pinned_poly.comp (p.fst'.prod l)).prod p.snd')
  let g := GuardImplicationTable.build_poly.comp (snd (encPair J L) F)
  exact optionElimWithInput (body := fun (_ : (CNF Nat × CNF Nat) × Lit) r => (GuardImplicationTable.build r).1)
    query (const false) g.fst'

attribute [local irreducible] inspect in
private theorem reports_poly : ComputableInPolyTime (fun p : State × CNF Nat => reports p.1 p.2) (encPair S F) R := by
  let p := fst (encPair S F) L
  let l := snd (encPair S F) L
  let catalogue := ((AutarkyProfile.dedup_poly L).comp (flatten L)).comp (snd S F)
  exact filterWithInput (test := fun (p : State × CNF Nat) l => inspect p.1.2 p.2 l)
    catalogue (inspect_poly.comp ((p.fst'.snd'.prod p.snd').prod l))

attribute [local irreducible] Signed.recover reports in
theorem refutes_poly : ComputableInPolyTime refutes S B := by
  let K := encPair F R
  let p := fst (encPair K R) L
  let l := snd (encPair K R) L
  let row := allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) l => p.1.2.contains l)
    (snd K R) (contains p.fst'.snd' l)
  let scan := anyWithInput (test := fun (p : CNF Nat × Clause Nat) r => r.all (p.2.contains ·))
    (fst F R) row
  let prep := (snd S F).prod reports_poly
  exact (scan.comp prep).comp (id'.prod Signed.recover_poly)

attribute [local irreducible] refutes in
theorem decide_on_poly : ComputableInPolyTime decideOn S Out :=
  (bool_and' ((computableInPolyTime_all_length_le 2).comp (snd XORSAT.encoding F)) refutes_poly).ite
    (const (some false)) (const none)

attribute [local irreducible] decideOn CapacityBranch.condition in
theorem decide_denied_poly : ComputableInPolyTime (fun p : State × Clause Nat => decideDenied p.1 p.2)
    (encPair S R) Out := decide_on_poly.comp CapacityBranch.condition_poly

#print axioms inspect_sound
#print axioms refutes_of_exhausted
#print axioms refutes_sound
#print axioms decide_denied_exact
#print axioms inspect_poly
#print axioms decide_denied_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed
