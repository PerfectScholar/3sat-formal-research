import ResidualAffineConditionedPacketsNative
import ResidualAffineCoordinatePacketsControls

namespace CanonicalResidual.PinSummary.ExteriorScope.AffineConditionedPackets.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open Cofactor (Assignment)
open AffineClauseLearning (pin)
open GuardComponents (Block splitRows)
open PrivatePivotBinaryInterface (raw blocks)
open BinaryComponentInterface (inside)
open GuardedCoreProjection (Projects)
open AffineAbsorption (State)
open AffineCoordinatePackets (Data packetData privateNames allPairs)
open AffinePairPackets (Ends)
open AffineCoordinatePackets.Controls (ports frame)

set_option maxHeartbeats 8000000
set_option maxRecDepth 22000

def gates : CNF Nat :=
  AffineCertificate.rows (0,1,10,false) ++ AffineCertificate.rows (2,3,11,false) ++
  AffineCertificate.rows (4,5,12,false)

def guard (s t : Bool) : Clause Nat := [(10,s),(11,t),(12,true)]

def guards : CNF Nat := [guard false false,guard false true,guard true false,guard true true]

def packet : CNF Nat := gates ++ guards

def localBlock : Block := (splitRows (packet,ports)).reverse

private abbrev d : Data := packetData localBlock
private abbrev p : Ends := (10,11)

private theorem raw_eq : raw localBlock = packet.reverse := by decide +kernel
private theorem ports_eq : inside localBlock = [4,5,2,3,0,1] := by decide +kernel
private theorem hidden_eq : privateNames d.1.2 d.2 = [10,11,12] := by decide +kernel

def slot (i : Nat) : Nat := 10 + i / 2

def toggle (i : Nat) (v : Nat) : Bool := (v == i) || (v == slot i)

private theorem zero_board : d.1.1.Holds (fun _ => false) :=
  (AffineRows.test_exact ..).mp (by decide +kernel)

private theorem toggle_board (i : Nat) (hi : i < 6) : d.1.1.Holds (toggle i) := by
  have found : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (AffineRows.test_exact ..).mp (by decide +kernel)

private theorem missing_label {p : Ends} (seen : p ∈ allPairs d) :
    10 ≤ p.1 ∧ 10 ≤ p.2 ∧ ∃ v ∈ privateNames d.1.2 d.2,v ≠ p.1 ∧ v ≠ p.2 := by
  unfold allPairs at seen
  simp only [hidden_eq,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with h | h | h | h | h | h | h | h | h <;>
    subst p <;> rw [hidden_eq] <;> decide +kernel

private theorem slot_choice {v : Nat} (seen : v ∈ privateNames d.1.2 d.2) (o : Option Nat) :
    ∃ i,i < 6 ∧ slot i = v ∧ o ≠ some i := by
  rw [hidden_eq] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  have choose (j k : Nat) (near : j < 6) (also : k < 6) (diff : j ≠ k)
      (l : slot j = v) (r : slot k = v) : ∃ i,i < 6 ∧ slot i = v ∧ o ≠ some i := by
    by_cases hj : o = some j
    · exact ⟨k,also,r,fun hk => diff (Option.some.inj (hj.symm.trans hk))⟩
    · exact ⟨j,near,l,hj⟩
  rcases seen with rfl | rfl | rfl
  · exact choose 0 1 (by decide) (by decide) (by decide) rfl rfl
  · exact choose 2 3 (by decide) (by decide) (by decide) rfl rfl
  · exact choose 4 5 (by decide) (by decide) (by decide) rfl rfl

theorem no_sparse_coordinates {p : Ends} (seen : p ∈ allPairs d) :
    AffineCoordinatePackets.ready d (AffineCoordinatePackets.table d p) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro ready
  obtain ⟨p1,p2,v,hv,away1,away2⟩ := missing_label seen
  obtain ⟨e,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ready v hv)
  obtain ⟨scope,law⟩ := AffineCoordinatePackets.lookup_sound hit
  obtain ⟨i,hi,target,avoid⟩ := slot_choice hv e.1
  have dim1 : toggle i p.1 = false := by simp [toggle,show p.1 ≠ i by omega,target,Ne.symm away1]
  have dim2 : toggle i p.2 = false := by simp [toggle,show p.2 ≠ i by omega,target,Ne.symm away2]
  have port : e.1.elim false (toggle i) = false := by
    cases h : e.1 with
    | none => rfl
    | some x =>
      have on := scope x (by simp [h])
      change x ∈ inside localBlock at on
      rw [ports_eq] at on
      have less : x < 6 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at on
        omega
      have j : x ≠ i := fun eq => avoid (h.trans (congrArg some eq))
      have k : x ≠ slot i := by unfold slot; omega
      simp [toggle,j,k]
  have before := law (fun _ => false) zero_board
  have after := law (toggle i) (toggle_board i hi)
  have same : AffineCoordinatePackets.value (toggle i) e (toggle i p.1) (toggle i p.2)
      = AffineCoordinatePackets.value (fun _ => false) e false false := by
    rw [dim1,dim2]
    simp only [AffineCoordinatePackets.value,port]
    cases e.1 <;> rfl
  have value : toggle i v = true := by simp [toggle,target]
  exact Bool.noConfusion (value.symm.trans (after.trans (same.trans before.symm)))

theorem previous_report_declines : AffineCoordinatePackets.report localBlock = none := by
  have missed : AffineCoordinatePackets.coordinated localBlock = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro pair used
    simp [AffineCoordinatePackets.offer,AffineCoordinatePackets.body,no_sparse_coordinates used]
  have old : AffinePairPackets.report localBlock = none := by decide +kernel
  simp [AffineCoordinatePackets.report,missed,old]

private theorem gate_exact (u v w : Nat) (a : Assignment) :
    (AffineCertificate.equation (u,v,w,false)).Holds a ↔ a u + a v = a w := by
  cases h1 : a u <;> cases h2 : a v <;> cases h3 : a w <;>
    simp [AffineCertificate.equation,AffineEquation.Holds,h1,h2,h3,Bool.add_eq_xor,Bool.xor]

private theorem gates_exact (a : Assignment) : gates.eval a = true ↔
    a 0 + a 1 = a 10 ∧ a 2 + a 3 = a 11 ∧ a 4 + a 5 = a 12 := by
  simp only [gates,CNF.eval_append,Bool.and_eq_true,AffineCertificate.rows_equation,gate_exact]
  tauto

private theorem gates_on_board {a : Assignment} (base : d.1.1.Holds a) : gates.eval a = true := by
  have left : AffineCertificate.equation (0,1,10,false) ∈ d.1.1 := by decide +kernel
  have middle : AffineCertificate.equation (2,3,11,false) ∈ d.1.1 := by decide +kernel
  have right : AffineCertificate.equation (4,5,12,false) ∈ d.1.1 := by decide +kernel
  exact (gates_exact a).mpr ⟨(gate_exact ..).mp (base _ left),(gate_exact ..).mp (base _ middle),
    (gate_exact ..).mp (base _ right)⟩

private theorem guards_exact (a : Assignment) : guards.eval a = true ↔ a 12 = true := by
  cases a10 : a 10 <;> cases a11 : a 11 <;> cases a12 : a 12 <;>
    simp [guards,guard,CNF.eval,Clause.eval,Literal.eval,a10,a11,a12]

private theorem packet_exact (a : Assignment) : (raw localBlock).eval a = true ↔
    (a 0 + a 1 = a 10 ∧ a 2 + a 3 = a 11 ∧ a 4 + a 5 = a 12) ∧ a 12 = true := by
  have reverse : CNF.eval a packet.reverse = packet.eval a := by
    rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    simp only [List.mem_reverse]
  rw [raw_eq,reverse]
  simp only [packet,CNF.eval_append,Bool.and_eq_true,gates_exact,guards_exact]

def visibleBoard : System := [⟨[4,5],true⟩]

private theorem visible_exact (a : Assignment) : visibleBoard.Holds a ↔ a 4 + a 5 = true := by
  simp [visibleBoard,AffineSystem.Holds,AffineEquation.Holds]

theorem projection_is_parity (a : Assignment) :
    Projects (raw localBlock) (inside localBlock) a ↔ visibleBoard.Holds a := by
  rw [visible_exact]
  constructor
  · rintro ⟨w,model,agree⟩
    obtain ⟨⟨_,_,h⟩,twelve⟩ := (packet_exact w).mp model
    rw [← agree 4 (by decide),← agree 5 (by decide),h,twelve]
  · intro yes
    let w (v : Nat) := if v = 10 then a 0 + a 1 else if v = 11 then a 2 + a 3
      else if v = 12 then true else a v
    refine ⟨w,(packet_exact w).mpr (by simp [w,yes]),?_⟩
    intro v hv
    rw [ports_eq] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem guard_affine (u : Bits) (s t : Bool) :
    RowAffine (conditioned d.1.1 p u) (guard s t) := by
  refine ⟨if (u.1 == s) || (u.2 == t) then [] else [pin (12,true)],?_⟩
  intro a board
  obtain ⟨a10,a11,_⟩ := (conditioned_exact ..).mp board
  rcases u with ⟨x,y⟩
  change a 10 = x at a10
  change a 11 = y at a11
  cases x <;> cases y <;> cases s <;> cases t <;>
    simp [guard,AffineSystem.Holds,AffineClauseLearning.pin_exact,Clause.eval,Literal.eval,a10,a11]

private theorem each_row (u : Bits) (r : Clause Nat) (seen : r ∈ d.1.2) :
    RowAffine (conditioned d.1.1 p u) r := by
  change r ∈ raw localBlock at seen
  rw [raw_eq,List.mem_reverse,packet,List.mem_append] at seen
  rcases seen with left | right
  · refine ⟨[],fun a board => ?_⟩
    have yes := (CNF.eval_eq_true_iff ..).mp (gates_on_board ((conditioned_exact ..).mp board).2.2) r left
    simp [AffineSystem.Holds,yes]
  · simp only [guards,List.mem_cons,List.not_mem_nil,or_false] at right
    rcases right with rfl | rfl | rfl | rfl <;> exact guard_affine u _ _

theorem exact_packet_report : ∃ F : System,report localBlock = some (F,[]) ∧
    ∀ a,F.Holds a ↔ visibleBoard.Holds a := by
  have good := offer_complete (p := p) (branches_ready each_row) (fun _ => AffineCoordinatePackets.board_sound)
    (fun a => (projection_is_parity a).symm)
  obtain ⟨F,hit⟩ := Option.isSome_iff_exists.mp (affine_ready (p := p) (by decide +kernel) good)
  obtain ⟨_,q,_,_,how,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨F,by simp [report,hit],fun a => (offer_exact how (fun _ => AffineCoordinatePackets.board_sound) a).trans
    (projection_is_parity a)⟩

def input : CNF Nat := packet ++ frame

private def frameBlocks : List Block := blocks (frame,ports)
private def frameRows : CNF Nat := (frameBlocks.flatMap raw).dedup

private theorem split_input : blocks (input,ports) = frameBlocks ++ [localBlock] := by decide +kernel

private theorem frame_reports : ∀ b ∈ frameBlocks,report b = some ([],raw b) := by
  have check : frameBlocks.all (fun b => decide (report b = some ([],raw b))) = true := by decide +kernel
  exact fun b hb => of_decide_eq_true (List.all_eq_true.mp check b hb)

private theorem frame_width : ∀ r ∈ frameRows,r.length ≤ 2 := by
  have check : frameRows.all (fun r => decide (r.length ≤ 2)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp check r hr)

private theorem fixed_cut_ready : (decideCut (input,ports)).isSome = true := by
  obtain ⟨F,linear,exact_⟩ := exact_packet_report
  let out : State := (F.dedup,frameRows)
  have joined : prepare (input,ports) = some out := by
    have reports : frameBlocks.map report = frameBlocks.map (fun b => some ([],raw b)) :=
      List.map_congr_left frame_reports
    have empty : frameBlocks.flatMap (fun (_ : Block) => ([] : System)) = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp [prepare,split_input,reports,linear,AffinePairPackets.merge,out,frameRows,List.flatMap_map,
      Function.comp_def,empty]
  have ready := AffinePairPackets.finish_small_presentation (s := out) frame_width
    (H := visibleBoard) (by decide +kernel) (fun a => by
      simpa [out,AffineSystem.Holds] using (exact_ a).symm)
  simpa [decideCut,joined] using ready

theorem expanded_cut_verdict : solveWith 0 input = some true := by
  have threshold : BinaryComponentInterface.highNames input 9 = ports := by decide +kernel
  have inRange : 9 ≤ input.length := by decide +kernel
  have candidate : ports ∈ CoveredPairClosure.candidates input := by
    rw [← threshold,CoveredPairClosure.candidates,CoveredPhaseInterface.candidates]
    exact List.mem_append_left _ (List.mem_append_left _
      (BinaryComponentInterface.high_names_mem _ inRange))
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp fixed_cut_ready
  have sat : input.Satisfiable := ⟨toggle 4,by decide +kernel⟩
  exact (solve_with_admits candidate hit).trans (congrArg some ((cut_exact hit).mpr sat))

def otherPacket : CNF Nat := gates ++ [guard true true]

def otherBlock : Block := (splitRows (otherPacket,ports)).reverse

private def leftBit (v : Nat) : Bool := v == 0
private def rightBit (v : Nat) : Bool := v == 2
private def bothBits (v : Nat) : Bool := leftBit v || rightBit v

private theorem other_ports : inside otherBlock = [4,5,2,3,0,1] := by decide +kernel

private theorem admits_left : Projects (raw otherBlock) (inside otherBlock) leftBit := by
  refine ⟨toggle 0,by decide +kernel,?_⟩
  intro v hv
  rw [other_ports] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem admits_right : Projects (raw otherBlock) (inside otherBlock) rightBit := by
  refine ⟨toggle 2,by decide +kernel,?_⟩
  intro v hv
  rw [other_ports] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem admits_both : Projects (raw otherBlock) (inside otherBlock) bothBits := by
  refine ⟨fun v => toggle 0 v || toggle 2 v,by decide +kernel,?_⟩
  intro v hv
  rw [other_ports] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem zero_outside : ¬ Projects (raw otherBlock) (inside otherBlock) (fun _ => false) := by
  rintro ⟨w,model,same⟩
  have raw_other : raw otherBlock = otherPacket.reverse := by decide +kernel
  have reverse : CNF.eval w otherPacket.reverse = otherPacket.eval w := by
    rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    simp only [List.mem_reverse]
  rw [raw_other,reverse,otherPacket,CNF.eval_append,Bool.and_eq_true] at model
  have values : w 10 = false ∧ w 11 = false ∧ w 12 = false := by
    have h := (gates_exact w).mp model.1
    rw [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide),
      same 4 (by decide),same 5 (by decide)] at h
    exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
  simpa [guard,CNF.eval,Clause.eval,Literal.eval,values.1,values.2.1,values.2.2] using model.2

theorem refuses_nonaffine_union : affine otherBlock = none := by
  cases h : affine otherBlock with
  | none => rfl
  | some F =>
    obtain ⟨_,pair,_,_,hit,_⟩ := List.findSome?_eq_some_iff.mp h
    have repr (a : Assignment) : F.Holds a ↔ Projects (raw otherBlock) (inside otherBlock) a :=
      offer_exact hit (fun _ => AffineCoordinatePackets.board_sound) a
    have undo : (fun v => leftBit v + rightBit v + bothBits v) = (fun _ => false) := by
      funext v
      change (v == 0) + (v == 2) + ((v == 0) || (v == 2)) = false
      have distinct : (v == 0) = true → (v == 2) = false := by
        intro yes
        have : v = 0 := beq_iff_eq.mp yes
        subst v
        decide
      cases left : v == 0
      · cases right : v == 2 <;> rfl
      · rw [distinct left]
        rfl
    have mixed := AffineWidthTwo.mix3 ((repr _).mpr admits_left) ((repr _).mpr admits_right)
      ((repr _).mpr admits_both)
    exact (zero_outside ((repr _).mp (undo ▸ mixed))).elim

end CanonicalResidual.PinSummary.ExteriorScope.AffineConditionedPackets.Controls
