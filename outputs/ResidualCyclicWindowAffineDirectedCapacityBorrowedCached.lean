import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedOracle

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins (Binary)
open GuardImplicationTable (Oracle)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

abbrev Position := PinOracle × (CNF Nat × CNF Nat)

def stable (o : PinOracle) (ds : CNF Nat) (r : Clause Nat) (d : Lit) (m : Move) : Bool :=
  pinCompatible o m.2 m.2 && ds.all fun s =>
    s == r || s.all fun z => !pinCompatible o d z || (!pinCompatible o m.1 z || pinCompatible o m.2 z)

def read (p : Position) (r : Clause Nat) (d x : Lit) : Option Lit :=
  (remaining r d).find? fun y => stable p.1 p.2.1 r d (x,y)

def readWitness (p : Position) (r : Clause Nat) (d : Lit) (w : Clause Nat) : Option Plan :=
  if w.length == 2 then
    let x := w.getD 0 (0,false)
    let y := w.getD 1 (0,false)
    (read p r d x).bind fun u => (read p r d y).map fun v => ((r,d),((x,u),(y,v)))
  else none

def propose (p : Position) (r : Clause Nat) : Option Plan :=
  r.findSome? fun d =>
    if (remaining r d).length ≤ 2 then p.2.2.findSome? (readWitness p r d) else none

def together (o : PinOracle) (p q : Plan) : Bool :=
  p == q || (!pinCompatible o (dropped p) (dropped q) ||
    [p.2.1,p.2.2].all fun x => [q.2.1,q.2.2].all fun y => pinCompatible o x.2 y.2)

def trim (o : PinOracle) (r : Clause Nat) : Clause Nat := r.filter fun l => pinCompatible o l l

def prepare (o : PinOracle) (ms : CNF Nat) : Position :=
  let live := ms.map (trim o)
  (o,(live.filter fun r => 2 < r.length,live.filter fun r => r.length == 2))

def plans (p : Position) : List Plan := p.2.1.filterMap (propose p)

def projectRows (o : PinOracle) (ms : CNF Nat) : Option (CNF Nat) :=
  let p := prepare o ms
  let ps := plans p
  if ps.all (fun q => ps.all (together p.1 q)) then some (Borrowed.clauses ps) else none


private def oldOracle (f : CNF Nat) (p : Lit) : Oracle :=
  GuardImplicationTable.build (Borrowed.pinned f p)

private def newOracle (f : CNF Nat) (p : Lit) : PinOracle :=
  (GuardImplicationTable.build f,p)

private theorem stable_agrees {f : CNF Nat} (thin : Binary f) (p : Lit)
    (ds : CNF Nat) (r : Clause Nat) (d : Lit) (m : Move) :
    stable (newOracle f p) ds r d m = Borrowed.stable (oldOracle f p) ds r d m := by
  simp only [stable,Borrowed.stable,newOracle,oldOracle,pin_compatible_exact thin]

private theorem read_agrees {f : CNF Nat} (thin : Binary f) (p : Lit)
    (rows : CNF Nat × CNF Nat) (r : Clause Nat) (d x : Lit) :
    read (newOracle f p,rows) r d x = Borrowed.read (oldOracle f p,rows) r d x := by
  simp only [read,Borrowed.read,stable_agrees thin]

private theorem read_witness_agrees {f : CNF Nat} (thin : Binary f) (p : Lit)
    (rows : CNF Nat × CNF Nat) (r : Clause Nat) (d : Lit) (w : Clause Nat) :
    readWitness (newOracle f p,rows) r d w = Borrowed.readWitness (oldOracle f p,rows) r d w := by
  simp only [readWitness,Borrowed.readWitness,read_agrees thin]

private theorem propose_agrees {f : CNF Nat} (thin : Binary f) (p : Lit)
    (rows : CNF Nat × CNF Nat) (r : Clause Nat) :
    propose (newOracle f p,rows) r = Borrowed.propose (oldOracle f p,rows) r := by
  have same (d : Lit) : readWitness (newOracle f p,rows) r d =
      Borrowed.readWitness (oldOracle f p,rows) r d :=
    funext (read_witness_agrees thin p rows r d)
  simp only [propose,Borrowed.propose,same]

private theorem plans_agree {f : CNF Nat} (thin : Binary f) (p : Lit)
    (rows : CNF Nat × CNF Nat) :
    plans (newOracle f p,rows) = Borrowed.plans (oldOracle f p,rows) := by
  simp only [plans,Borrowed.plans,propose_agrees thin]

private theorem together_agrees {f : CNF Nat} (thin : Binary f) (p : Lit) (a b : Plan) :
    together (newOracle f p) a b = Borrowed.together (oldOracle f p) a b := by
  simp only [together,Borrowed.together,newOracle,oldOracle,pin_compatible_exact thin]

private theorem prepare_agrees {f : CNF Nat} (thin : Binary f) (p : Lit) (ms : CNF Nat) :
    Borrowed.prepare (Borrowed.pinned f p) ms =
      (oldOracle f p,(prepare (newOracle f p) ms).2) := by
  have trims : trim (newOracle f p) = Borrowed.trim (oldOracle f p) := by
    funext r
    simp only [trim,Borrowed.trim,newOracle,oldOracle,pin_compatible_exact thin]
  simp only [Borrowed.prepare,prepare,trims,oldOracle]

theorem project_rows_agree {f : CNF Nat} (thin : Binary f) (p : Lit) (ms : CNF Nat) :
    (projectRows (GuardImplicationTable.build f,p) ms).map
      (fun extra => Borrowed.pinned f p ++ extra) = Borrowed.project (Borrowed.pinned f p) ms := by
  change (projectRows (newOracle f p) ms).map _ = _
  let ds := (prepare (newOracle f p) ms).2
  have pos : prepare (newOracle f p) ms = (newOracle f p,ds) := rfl
  have oldPos : Borrowed.prepare (Borrowed.pinned f p) ms = (oldOracle f p,ds) :=
    prepare_agrees thin p ms
  have joined (a : Plan) : Borrowed.together (oldOracle f p) a = together (newOracle f p) a :=
    funext (fun b => (together_agrees thin p a b).symm)
  have group := (plans_agree thin p ds).symm
  unfold projectRows Borrowed.project
  simp only [pos,oldPos,group,joined]
  by_cases checked : (plans (newOracle f p,ds)).all
      (fun q => (plans (newOracle f p,ds)).all (together (newOracle f p) q)) = true
  · simp only [checked,ite_true,Option.map_some]
  · rw [ite_eq_right checked,ite_eq_right checked,Option.map_none]

def inspect (o : Oracle) (ms : CNF Nat) (p : Lit) : Bool :=
  (projectRows (o,p) ms).elim false fun extra => detectsConflict o ([p] :: extra)

private theorem append_pin_satisfiable (f extra : CNF Nat) (p : Lit) :
    (f ++ [p] :: extra).Satisfiable ↔ (Borrowed.pinned f p ++ extra).Satisfiable := by
  change (∃ a,(f ++ [p] :: extra).eval a = true) ↔
    (∃ a,(Borrowed.pinned f p ++ extra).eval a = true)
  simp only [Borrowed.pinned,List.cons_append,CNF.eval_append,CNF.eval_cons,Bool.and_eq_true]
  constructor
  · rintro ⟨a,hf,hp,he⟩
    exact ⟨a,hp,hf,he⟩
  · rintro ⟨a,hp,hf,he⟩
    exact ⟨a,hf,hp,he⟩

theorem inspect_agrees {f : CNF Nat} (thin : Binary f) (ms : CNF Nat) (p : Lit) :
    inspect (GuardImplicationTable.build f) ms p = Borrowed.inspect f ms p := by
  have encoded := project_rows_agree thin p ms
  cases made : projectRows (GuardImplicationTable.build f,p) ms with
  | none =>
    have none : Borrowed.project (Borrowed.pinned f p) ms = none := by
      simpa only [made,Option.map_none] using encoded.symm
    simp only [inspect,Borrowed.inspect,made,none,Option.elim_none]
  | some extra =>
    have old : Borrowed.project (Borrowed.pinned f p) ms = some (Borrowed.pinned f p ++ extra) := by
      simpa only [made,Option.map_some] using encoded.symm
    have prior : Binary (Borrowed.pinned f p) := by
      intro r used
      rcases List.mem_cons.mp used with rfl | past
      · change 1 ≤ 2
        decide
      · exact thin _ past
    have output := Borrowed.project_width prior old
    have added : Binary ([p] :: extra) := by
      intro r used
      rcases List.mem_cons.mp used with rfl | past
      · change 1 ≤ 2
        decide
      · exact output _ (List.mem_append_right _ past)
    simp only [inspect,Borrowed.inspect,made,old,Option.elim_some]
    apply Bool.eq_iff_iff.mpr
    rw [detects_conflict_exact thin added]
    have oracle : (GuardImplicationTable.build (Borrowed.pinned f p ++ extra)).1 = true ↔
        ¬ (Borrowed.pinned f p ++ extra).Satisfiable :=
      GuardImplicationTable.conflict_exact output
    exact (not_congr (append_pin_satisfiable f extra p)).trans oracle.symm

def reports (o : Oracle) (ms : CNF Nat) : Clause Nat :=
  ms.flatten.dedup.filter (inspect o ms)

def refutes (s : State) : Bool :=
  let ms := Signed.recover s
  let o := GuardImplicationTable.build s.2
  let dead := reports o ms
  ms.any fun r => r.all (dead.contains ·)

theorem refutes_agrees {s : State} (thin : Binary s.2) :
    refutes s = Borrowed.refutes s := by
  have same : inspect (GuardImplicationTable.build s.2) (Signed.recover s) =
      Borrowed.inspect s.2 (Signed.recover s) := funext (inspect_agrees thin _)
  simp only [refutes,Borrowed.refutes,reports,Borrowed.reports,same]

def decideOn (s : State) : Option Bool :=
  if (s.2.all AffineBinaryAbsorption.binary && refutes s) = true then some false else none

theorem decide_on_agrees (s : State) : decideOn s = Borrowed.decideOn s := by
  cases test : s.2.all AffineBinaryAbsorption.binary with
  | false => simp only [decideOn,Borrowed.decideOn,test,Bool.false_and,Bool.false_eq_true,ite_false]
  | true =>
    have thin : Binary s.2 := fun r used => of_decide_eq_true (List.all_eq_true.mp test r used)
    simp only [decideOn,Borrowed.decideOn,refutes_agrees thin]

def decideDenied (s : State) (r : Clause Nat) : Option Bool :=
  decideOn (CapacityBranch.condition s r)

theorem decide_denied_agrees (s : State) (r : Clause Nat) :
    decideDenied s r = Borrowed.decideDenied s r :=
  decide_on_agrees _

theorem decide_denied_exact {s : State} {r : Clause Nat} {b : Bool} (hit : decideDenied s r = some b) :
    b = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false :=
  Borrowed.decide_denied_exact ((decide_denied_agrees s r).symm.trans hit)

#print axioms project_rows_agree
#print axioms inspect_agrees
#print axioms decide_on_agrees
#print axioms decide_denied_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached
