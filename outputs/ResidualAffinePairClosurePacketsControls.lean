import ResidualAffinePairClosurePacketsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffinePairClosurePackets.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardComponents (Block)
open PrivatePivotBinaryInterface (raw blocks)
open BinaryComponentInterface (inside)
open GuardedCoreProjection (Projects)
open AffineConditionedPackets (System Source conditioned conditioned_exact branch branches)
open AffineCoordinatePackets (Data packetData allPairs privateNames)
open AffinePairPackets (Ends)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull
  (namesFor)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (close)

set_option maxHeartbeats 9500000
set_option maxRecDepth 22000

def ports : List Nat := List.range 12

def wire (i : Nat) : AffineCertificate.Gate := (2*i,2*i+1,20+i,false)

def gates : CNF Nat := (List.range 6).flatMap fun i => AffineCertificate.rows (wire i)

def leftName (j : Nat) : Nat := 20+2*j

def rightName (j : Nat) : Nat := 20+2*j+1

def guard (j : Nat) (b : Bool) : Clause Nat := [(leftName j,b),(rightName j,b),(30,true)]

def guards : CNF Nat := (List.range 3).flatMap fun j => [guard j true,guard j false]

def ties : CNF Nat := [[(30,false),(31,true)],[(30,true),(31,false)],[(31,false)]]

def packet : CNF Nat := gates ++ (guards ++ ties)

def localBlock : Block := (blocks (packet,ports)).headD []

private abbrev d : Data := packetData localBlock
private abbrev source : Source := (d.1.1,d.1.2)

private theorem raw_members (r : Clause Nat) : r ∈ raw localBlock ↔ r ∈ packet := by
  have forward : (raw localBlock).all (packet.contains) = true := by decide +kernel
  have backward : packet.all ((raw localBlock).contains) = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp forward r h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp backward r h)⟩

private theorem guard_in {j : Nat} (hj : j < 3) (b : Bool) : guard j b ∈ guards := by
  apply List.mem_flatMap.mpr
  exact ⟨j,List.mem_range.mpr hj,by cases b <;> simp⟩

private theorem in_raw {r : Clause Nat} (hr : r ∈ packet) : r ∈ d.1.2 := by
  exact (raw_members r).mpr hr

private theorem guard_in_raw {j : Nat} (hj : j < 3) (b : Bool) : guard j b ∈ d.1.2 :=
  in_raw (List.mem_append_right _
    (List.mem_append_left _ (guard_in hj b)))

private theorem wire_holds (i : Nat) (a : Assignment) :
    (AffineCertificate.equation (wire i)).Holds a ↔ a (2*i) + a (2*i+1) = a (20+i) := by
  cases l : a (2*i) <;> cases r : a (2*i+1) <;> cases w : a (20+i) <;>
    simp [wire,AffineCertificate.equation,AffineEquation.Holds,l,r,w,Bool.add_eq_xor,Bool.xor]

private theorem gates_exact (a : Assignment) :
    gates.eval a = true ↔ ∀ i < 6,a (2*i) + a (2*i+1) = a (20+i) := by
  constructor
  · intro yes i hi
    apply (wire_holds ..).mp
    apply (AffineCertificate.rows_equation ..).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp yes r
      (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hr⟩)
  · intro h
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,hi,row⟩ := List.mem_flatMap.mp hr
    have gate := (AffineCertificate.rows_equation a (wire i)).mpr ((wire_holds i a).mpr
      (h i (List.mem_range.mp hi)))
    exact (CNF.eval_eq_true_iff ..).mp gate r row

private theorem wires_board {i : Nat} (hi : i < 6) :
    AffineCertificate.equation (wire i) ∈ d.1.1 := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply AffineCertificate.offered_of_rows
  intro r hr
  exact in_raw (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hr⟩))

private theorem gates_from_board {a : Assignment} (on : d.1.1.Holds a) : gates.eval a = true :=
  (gates_exact a).mpr fun i hi => (wire_holds i a).mp (on _ (wires_board hi))

private theorem ties_exact (a : Assignment) :
    ties.eval a = true ↔ a 30 = false ∧ a 31 = false := by
  cases first : a 30 <;> cases second : a 31 <;>
    simp [ties,CNF.eval,Clause.eval,Literal.eval,first,second]

private theorem ties_from_board {a : Assignment} (on : d.1.1.Holds a) :
    a 30 = false ∧ a 31 = false := by
  have left : (⟨[30],false⟩ : AffineEquation Nat) ∈ d.1.1 := by decide +kernel
  have right : (⟨[31],false⟩ : AffineEquation Nat) ∈ d.1.1 := by decide +kernel
  exact ⟨by simpa [AffineEquation.Holds] using on _ left,by simpa [AffineEquation.Holds] using on _ right⟩

def relation (j : Nat) : AffineEquation Nat := ⟨[leftName j,rightName j],true⟩

private theorem guard_pair (j : Nat) (b : Bool) (a : Assignment) (low : a 30 = false) :
    (relation j).Holds a ↔ (guard j b).eval a = true ∧ (guard j (!b)).eval a = true := by
  cases l : a (leftName j) <;> cases r : a (rightName j) <;> cases b <;>
    simp [guard,relation,AffineEquation.Holds,Clause.eval,Literal.eval,l,r,low,Bool.add_eq_xor,Bool.xor]

private theorem pair_scope {j : Nat} (hj : j < 3) : (relation j).vars ⊆ namesFor source := by
  intro v hv
  apply List.mem_append_right
  apply CNF.mem_distinctVars.mpr
  have seen := guard_in_raw hj true
  simp only [relation,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact CNF.mem_vars.mpr ⟨_,seen,true,List.mem_cons_self⟩
  · exact CNF.mem_vars.mpr ⟨_,seen,true,List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem from_board (r : Clause Nat) (hr : r ∈ d.1.2)
    (baseOnly : ∀ a : Assignment,d.1.1.Holds a → r.eval a = true) : HasAffineMate source r := by
  refine ⟨r,hr,[],by simp,?_⟩
  intro a base
  simp [AffineSystem.Holds,baseOnly a base]

theorem covered_in_pairs (r : Clause Nat) (hr : r ∈ source.2) : HasAffineMate source r := by
  have inPacket : r ∈ packet := by
    change r ∈ raw localBlock at hr
    exact (raw_members r).mp hr
  simp only [packet,List.mem_append] at inPacket
  rcases inPacket with inGates | inGuards | inTies
  · exact from_board r hr (fun a on => (CNF.eval_eq_true_iff ..).mp (gates_from_board on) r inGates)
  · obtain ⟨j,hj,isGuard⟩ := List.mem_flatMap.mp inGuards
    have bound := List.mem_range.mp hj
    have sign : ∃ b,r = guard j b := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at isGuard
      exact isGuard.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    obtain ⟨b,rfl⟩ := sign
    refine ⟨guard j (!b),guard_in_raw bound (!b),[relation j],?_,?_⟩
    · intro e he
      have eq := List.mem_singleton.mp he
      exact eq ▸ pair_scope bound
    · intro a on
      simpa only [AffineSystem.Holds,List.forall_mem_singleton] using guard_pair j b a (ties_from_board on).1
  · exact from_board r hr (fun a on => (CNF.eval_eq_true_iff ..).mp
      ((ties_exact a).mpr (ties_from_board on)) r inTies)

theorem closure_learns_each_pair {j : Nat} (bound : j < 3) {a : Assignment}
    (on : (close source).Holds a) : (relation j).Holds a :=
  close_forces_pair (guard_in_raw bound true) (guard_in_raw bound false) (pair_scope bound)
    (fun x base left right => (guard_pair j true x (ties_from_board base).1).mpr ⟨left,right⟩) on

theorem succeeds_before_any_split : (affine localBlock).isSome = true := by
  obtain ⟨F,built⟩ := Option.isSome_iff_exists.mp (joint_pairs_suffice source covered_in_pairs)
  change ((certify source).map _).isSome = true
  simp [built]

private def lift (a : Assignment) (v : Nat) : Bool :=
  if v < 12 then if v % 2 = 0 then a (20+v/2) else false
  else if v = 30 ∨ v = 31 then false else a v

private theorem lift_last (a : Assignment) {v : Nat} (ge : 12 ≤ v) (ne : v ≠ 30) (other : v ≠ 31) :
    lift a v = a v := by simp [lift,show ¬v < 12 by omega,ne,other]

private theorem lift_low (a : Assignment) : lift a 30 = false := by simp [lift]
private theorem lift_low' (a : Assignment) : lift a 31 = false := by simp [lift]

private theorem lift_gates (a : Assignment) : gates.eval (lift a) = true := by
  apply (gates_exact _).mpr
  intro i hi
  have left : lift a (2*i) = a (20+i) := by
    have mod : (2*i)%2 = 0 := by omega
    have div : (2*i)/2 = i := by omega
    simp [lift,show 2*i < 12 by omega,mod,div]
  have right : lift a (2*i+1) = false := by
    have mod : (2*i+1)%2 = 1 := by omega
    simp [lift,show 2*i+1 < 12 by omega,mod]
  rw [left,right,lift_last a (by omega) (by omega) (by omega)]
  cases a (20+i) <;> rfl

private def seedRows : CNF Nat := (raw localBlock).filter fun r => !guards.contains r

private theorem unchanged_seed : d.1.1 = AffineCoordinatePackets.board seedRows := by decide +kernel

private theorem lift_board (a : Assignment) : d.1.1.Holds (lift a) := by
  rw [unchanged_seed]
  apply AffineCoordinatePackets.board_sound
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨fromRaw,outside⟩ := List.mem_filter.mp hr
  have inPacket := (raw_members r).mp fromRaw
  simp only [packet,List.mem_append] at inPacket
  rcases inPacket with inGates | inGuards | inTies
  · exact (CNF.eval_eq_true_iff ..).mp (lift_gates a) r inGates
  · simp [inGuards] at outside
  · exact (CNF.eval_eq_true_iff ..).mp ((ties_exact _).mpr ⟨lift_low a,lift_low' a⟩) r inTies

theorem seed_needs_pair_closure : check source = false := by
  apply Bool.eq_false_of_not_eq_true
  intro good
  have all := (check_exact source).mp good _ (lift_board (fun _ => false))
  have row := (CNF.eval_eq_true_iff ..).mp all (guard 0 true) (guard_in_raw (by decide) true)
  have no : (guard 0 true).eval (lift (fun _ => false)) = false := by decide +kernel
  exact Bool.noConfusion (no.symm.trans row)

private theorem hidden_large {v : Nat} (hv : v ∈ privateNames d.1.2 d.2) : 12 ≤ v := by
  have check : (privateNames d.1.2 d.2).all (fun v => decide (12 ≤ v)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check v hv)

private theorem avoided_group (p : Ends) :
    ∃ j,j < 3 ∧ p.1 ≠ leftName j ∧ p.1 ≠ rightName j ∧ p.2 ≠ leftName j ∧ p.2 ≠ rightName j := by
  by_contra no
  have first : ¬ (p.1 ≠ leftName 0 ∧ p.1 ≠ rightName 0 ∧ p.2 ≠ leftName 0 ∧ p.2 ≠ rightName 0) :=
    fun h => no ⟨0,by decide,h⟩
  have second : ¬ (p.1 ≠ leftName 1 ∧ p.1 ≠ rightName 1 ∧ p.2 ≠ leftName 1 ∧ p.2 ≠ rightName 1) :=
    fun h => no ⟨1,by decide,h⟩
  have third : ¬ (p.1 ≠ leftName 2 ∧ p.1 ≠ rightName 2 ∧ p.2 ≠ leftName 2 ∧ p.2 ≠ rightName 2) :=
    fun h => no ⟨2,by decide,h⟩
  simp only [leftName,rightName] at first second third
  omega

private def lBit (j v : Nat) : Bool := v == leftName j
private def rBit (j v : Nat) : Bool := v == rightName j
private def lrBit (j v : Nat) : Bool := lBit j v || rBit j v

private theorem guard_witnesses {j : Nat} (bound : j < 3) :
    (guard j true).eval (lift (lBit j)) = true ∧
    (guard j true).eval (lift (rBit j)) = true ∧
    (guard j true).eval (lift (lrBit j)) = true ∧
    (guard j true).eval (fun v => lift (lBit j) v + lift (rBit j) v + lift (lrBit j) v) = false := by
  have index : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases index with rfl | rfl | rfl <;> decide +kernel

private theorem pins_off {j v : Nat} (large : 12 ≤ v) (l : v ≠ leftName j) (r : v ≠ rightName j) :
    lift (lBit j) v = false ∧ lift (rBit j) v = false ∧ lift (lrBit j) v = false := by
  simp [lift,show ¬v < 12 by omega,lBit,rBit,lrBit,l,r]

theorem pair_still_has_nonaffine_row {p : Ends} (seen : p ∈ allPairs d) :
    ∃ r ∈ d.1.2,¬ AffineConditionedPackets.RowAffine (conditioned d.1.1 p (false,false)) r := by
  obtain ⟨x,hx,seen⟩ := List.mem_flatMap.mp seen
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp seen
  obtain ⟨j,bound,lx,rx,ly,ry⟩ := avoided_group (x,y)
  have ⟨xL,xR,xBoth⟩ := pins_off (hidden_large hx) lx rx
  have ⟨yL,yR,yBoth⟩ := pins_off (hidden_large hy) ly ry
  obtain ⟨lSat,rSat,bSat,bad⟩ := guard_witnesses bound
  refine ⟨guard j true,guard_in_raw bound true,?_⟩
  rintro ⟨F,formula⟩
  have onL := (conditioned_exact d.1.1 (x,y) (false,false) _).mpr ⟨xL,yL,lift_board (lBit j)⟩
  have onR := (conditioned_exact d.1.1 (x,y) (false,false) _).mpr ⟨xR,yR,lift_board (rBit j)⟩
  have onBoth := (conditioned_exact d.1.1 (x,y) (false,false) _).mpr ⟨xBoth,yBoth,lift_board (lrBit j)⟩
  have mixed := AffineWidthTwo.mix3 ((formula _ onL).mpr lSat) ((formula _ onR).mpr rSat)
    ((formula _ onBoth).mpr bSat)
  exact Bool.noConfusion (bad.symm.trans ((formula _ (AffineWidthTwo.mix3 onL onR onBoth)).mp mixed))

theorem prior_conditioned_affine_declines : AffineConditionedPackets.affine localBlock = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro p hp
  obtain ⟨r,hr,off⟩ := pair_still_has_nonaffine_row hp
  let s : Source := (conditioned d.1.1 p (false,false),d.1.2)
  have missing : AffineConditionedPackets.compile s = none := by
    cases h : AffineConditionedPackets.compile s with
    | none => rfl
    | some F =>
      have heard : (AffineConditionedPackets.compile s).isSome = true := by simp [h]
      exact (off ((AffineConditionedPackets.compile_recognizes s).mp heard r hr)).elim
  have noBranch : branch d p (false,false) = none := by
    change (AffineConditionedPackets.compile s).map _ = none
    simp [missing]
  have unavailable : ¬ (branches d p).all Option.isSome = true := by
    intro all
    have h := List.all_eq_true.mp all _ (List.mem_map_of_mem (AffineConditionedPackets.bits_complete (false,false)))
    rw [noBranch] at h
    contradiction
  simp [AffineConditionedPackets.offer,AffineConditionedPackets.consolidate,unavailable]

def frame : CNF Nat := ports.flatMap (fun v => List.replicate 5 [(v,false),(v,true)])

def input : CNF Nat := packet ++ frame

private def frameBlocks : List Block := blocks (frame,ports)

private theorem split_input : blocks (input,ports) = frameBlocks ++ [localBlock] := by decide +kernel

private theorem frame_passes {b : Block} (occurs : b ∈ frameBlocks) :
    check (AffineCoordinatePackets.board (raw b),raw b) = true := by
  have checkAll : frameBlocks.all (fun b => check (AffineCoordinatePackets.board (raw b),raw b)) = true :=
    by decide +kernel
  exact List.all_eq_true.mp checkAll b occurs

theorem joint_cut_runs : (decideCut (input,ports)).isSome = true := by
  apply cut_affine_ready
  intro b hb
  rw [split_input,List.mem_append,List.mem_singleton] at hb
  rcases hb with frameMember | rfl
  · refine ⟨AffineConditionedPackets.projectTo (inside b) (AffineCoordinatePackets.board (raw b)),?_⟩
    simp [report,affine,certify,frame_passes frameMember]
  · obtain ⟨F,hit⟩ := Option.isSome_iff_exists.mp succeeds_before_any_split
    exact ⟨F,by simp [report,hit]⟩

theorem joint_packet_verdict : solveWith 0 input = some true := by
  have threshold : BinaryComponentInterface.highNames input 9 = ports := by decide +kernel
  have inRange : 9 ≤ input.length := by decide +kernel
  have candidate : ports ∈ CoveredPairClosure.candidates input := by
    rw [← threshold,CoveredPairClosure.candidates,CoveredPhaseInterface.candidates]
    exact List.mem_append_left _ (List.mem_append_left _
      (BinaryComponentInterface.high_names_mem _ inRange))
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp joint_cut_runs
  have sat : input.Satisfiable := ⟨lift (fun v => v == 21 || v == 23 || v == 25),by decide +kernel⟩
  exact (solve_with_admits candidate hit).trans (congrArg some ((cut_exact hit).mpr sat))

end CanonicalResidual.PinSummary.ExteriorScope.AffinePairClosurePackets.Controls
