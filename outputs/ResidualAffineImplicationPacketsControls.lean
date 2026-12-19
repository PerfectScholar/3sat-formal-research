import ResidualAffineImplicationPackets
import ResidualAffinePairClosurePacketsControls
import ResidualAffinePairClosurePacketsObstruction

namespace CanonicalResidual.PinSummary.ExteriorScope.AffineImplicationPackets.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardComponents (Block)
open PrivatePivotBinaryInterface (raw blocks)
open BinaryComponentInterface (inside)
open AffineConditionedPackets (System Source)
open AffinePairClosurePackets.Controls (wire ties)
open AffinePairClosurePackets.Obstruction (edge cycle equalityBoard)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (plan)

set_option maxHeartbeats 10500000
set_option maxRecDepth 23000

def ports : List Nat := List.range 6

def gates : CNF Nat := (List.range 3).flatMap fun i => AffineCertificate.rows (wire i)

def next (i : Fin 3) : Nat := (i.val+1)%3

def narrow (i : Fin 3) : Clause Nat := [(20+i.val,false),(20+next i,true)]

def guard (i : Fin 3) : Clause Nat := narrow i ++ [(30,true)]

def guards : CNF Nat := List.ofFn guard

def packet : CNF Nat := gates ++ (guards ++ ties)

def localBlock : Block := (blocks (packet,ports)).headD []

def source : Source := (AffineCoordinatePackets.board (raw localBlock),raw localBlock)

private theorem raw_mem (r : Clause Nat) : r ∈ source.2 ↔ r ∈ packet := by
  have forward : source.2.all packet.contains = true := by decide +kernel
  have back : packet.all source.2.contains = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp forward r h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp back r h)⟩

private theorem guard_mem (i : Fin 3) : guard i ∈ source.2 :=
  (raw_mem _).mpr (List.mem_append_right _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))

private def read (a : Assignment) : Assignment := fun v => a (20+v)

private theorem narrow_read (i : Fin 3) (a : Assignment) :
    (narrow i).eval a = (edge i).eval (read a) := by
  simp [narrow,edge,next,Clause.eval,Literal.eval,read]

private theorem guard_reduces (i : Fin 3) (a : Assignment) (low : a 30 = false) :
    (guard i).eval a = (narrow i).eval a := by
  simp [guard,narrow,Clause.eval,Literal.eval,low]

private theorem wire_exact (i : Nat) (a : Assignment) :
    (AffineCertificate.equation (wire i)).Holds a ↔ a (2*i) + a (2*i+1) = a (20+i) := by
  cases h0 : a (2*i) <;> cases h1 : a (2*i+1) <;> cases ho : a (20+i) <;>
    simp [wire,AffineCertificate.equation,AffineEquation.Holds,h0,h1,ho,Bool.add_eq_xor,Bool.xor]

private theorem gates_exact (a : Assignment) :
    gates.eval a = true ↔ ∀ i < 3,a (2*i) + a (2*i+1) = a (20+i) := by
  constructor
  · intro yes i hi
    apply (wire_exact ..).mp
    apply (AffineCertificate.rows_equation ..).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp yes r
      (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hr⟩)
  · intro h
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,hi,row⟩ := List.mem_flatMap.mp hr
    have gate := (AffineCertificate.rows_equation a (wire i)).mpr ((wire_exact i a).mpr
      (h i (List.mem_range.mp hi)))
    exact (CNF.eval_eq_true_iff ..).mp gate r row

private theorem present_wire {i : Nat} (hi : i < 3) :
    AffineCertificate.equation (wire i) ∈ source.1 := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply AffineCertificate.offered_of_rows
  intro r hr
  exact (raw_mem r).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hr⟩))

private theorem ties_exact (a : Assignment) : ties.eval a = true ↔ a 30 = false ∧ a 31 = false := by
  cases h30 : a 30 <;> cases h31 : a 31 <;>
    simp [ties,CNF.eval,Clause.eval,Literal.eval,h30,h31]

private def seedRows : CNF Nat := source.2.filter (fun r => !guards.contains r)

private theorem seed_eq : source.1 = AffineCoordinatePackets.board seedRows := by decide +kernel

private theorem board_exact (a : Assignment) :
    source.1.Holds a ↔ (gates.eval a = true ∧ ties.eval a = true) := by
  constructor
  · intro on
    have lc : (⟨[30],false⟩ : AffineEquation Nat) ∈ source.1 := by decide +kernel
    have rc : (⟨[31],false⟩ : AffineEquation Nat) ∈ source.1 := by decide +kernel
    exact ⟨(gates_exact a).mpr (fun i hi => (wire_exact i a).mp (on _ (present_wire hi))),
      (ties_exact a).mpr ⟨by simpa [AffineEquation.Holds] using on _ lc,
        by simpa [AffineEquation.Holds] using on _ rc⟩⟩
  · rintro ⟨gs,ts⟩
    rw [seed_eq]
    apply AffineCoordinatePackets.board_sound
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨used,other⟩ := List.mem_filter.mp hr
    have shape := (raw_mem r).mp used
    simp only [packet,List.mem_append] at shape
    rcases shape with g | h | t
    · exact (CNF.eval_eq_true_iff ..).mp gs r g
    · simp [h] at other
    · exact (CNF.eval_eq_true_iff ..).mp ts r t

private theorem guard_short (i : Fin 3) : narrow i ∈ shortFrame source := by
  apply (short_frame_exact ..).mpr
  refine ⟨by simp [narrow],guard i,guard_mem i,List.subset_append_left _ _,?_⟩
  intro a on
  exact (guard_reduces i a ((ties_exact a).mp ((board_exact a).mp on).2).1).symm

private theorem read_cycle (a : Assignment) (on : (shortFrame source).eval a = true) :
    cycle.2.eval (read a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r seen
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp seen
  exact (narrow_read i a).symm.trans ((CNF.eval_eq_true_iff ..).mp on _ (guard_short i))

private def shifted (e : AffineEquation Nat) : AffineEquation Nat :=
  ⟨e.vars.map (20+·),e.rhs⟩

private theorem shifted_eval (e : AffineEquation Nat) (a : Assignment) :
    (shifted e).Holds a ↔ e.Holds (read a) := by
  simp only [shifted,AffineEquation.Holds,List.map_map,Function.comp_def]
  rfl

private theorem shifted_scope {e : AffineEquation Nat} (used : e ∈ equalityBoard) :
    (shifted e).vars ⊆ (shortFrame source).vars := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have index : v < 3 := by
    simp only [equalityBoard,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp at hv <;> omega
  exact CNF.mem_vars.mpr ⟨_,guard_short ⟨v,index⟩,false,List.mem_cons_self⟩

theorem graph_learns_cycle {a : Assignment} (on : (close source).Holds a) :
    equalityBoard.Holds (read a) := by
  intro e he
  apply (shifted_eval e a).mp
  apply close_forces_graph (shifted_scope he) _ on
  intro b graphModel
  exact (shifted_eval e b).mpr (((AffinePairClosurePackets.Obstruction.cycle_is_affine _).mp
    (read_cycle b graphModel)) e he)

theorem block_certifies : (certify source).isSome = true := by
  apply (certify_recognizes source).mpr
  intro a on
  obtain ⟨gatesOn,tiesOn⟩ := (board_exact a).mp (close_refines source a on)
  have low := ((ties_exact a).mp tiesOn).1
  have cycleOn := (AffinePairClosurePackets.Obstruction.cycle_is_affine _).mpr (graph_learns_cycle on)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have shape := (raw_mem r).mp hr
  simp only [packet,List.mem_append] at shape
  rcases shape with gate | inGuard | tie
  · exact (CNF.eval_eq_true_iff ..).mp gatesOn r gate
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inGuard
    exact (guard_reduces i a low).trans ((narrow_read i a).trans
      ((CNF.eval_eq_true_iff ..).mp cycleOn _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  · exact (CNF.eval_eq_true_iff ..).mp tiesOn r tie

private def indexAt (v : Nat) : Option Nat :=
  if v < 6 ∧ v%2 = 0 then some (v/2) else
    if 20 ≤ v ∧ v < 23 then some (v-20) else none

private def patch (a b : Assignment) (v : Nat) : Bool :=
  (indexAt v).elim (a v) (fun i => a v + (b i + read a i))

private theorem patch_even (a b : Assignment) {i : Nat} (hi : i < 3) :
    patch a b (2*i) = a (2*i) + (b i + read a i) := by
  have d : (2*i)/2 = i := by omega
  have even : (2*i)%2 = 0 := by omega
  simp [patch,indexAt,show 2*i < 6 by omega,d,even]

private theorem patch_odd (a b : Assignment) {i : Nat} (hi : i < 3) :
    patch a b (2*i+1) = a (2*i+1) := by
  have odd : (2*i+1)%2 = 1 := by omega
  simp [patch,indexAt,odd,show ¬20 ≤ 2*i+1 by omega]

private theorem patch_output (a b : Assignment) {i : Nat} (hi : i < 3) :
    patch a b (20+i) = b i := by
  have reduce : indexAt (20+i) = some i := by
    simp [indexAt,show ¬20+i < 6 by omega,show 20 ≤ 20+i by omega,
      show 20+i < 23 by omega,show 20+i-20 = i by omega]
  simp only [patch,reduce,Option.elim_some,read]
  cases a (20+i) <;> cases b i <;> rfl

private theorem patch_model {a : Assignment} (b : Assignment) (on : source.1.Holds a) :
    source.1.Holds (patch a b) := by
  obtain ⟨g,t⟩ := (board_exact a).mp on
  refine (board_exact _).mpr ⟨(gates_exact _).mpr ?_,(ties_exact _).mpr ?_⟩
  · intro i hi
    have shape := (gates_exact a).mp g i hi
    rw [patch_even a b hi,patch_odd a b hi,patch_output a b hi,read,← shape]
    cases a (2*i) <;> cases a (2*i+1) <;> cases b i <;> rfl
  · have bits := (ties_exact a).mp t
    exact ⟨by simpa [patch,indexAt] using bits.1,by simpa [patch,indexAt] using bits.2⟩

private theorem patch_preserves_edge (i : Fin 3) (a b : Assignment) :
    (edge i).eval (read (patch a b)) = (edge i).eval b := by
  have next_lt : (i.val+1)%3 < 3 := Nat.mod_lt _ (by decide)
  simp [edge,Clause.eval,Literal.eval,read,patch_output a b i.isLt,patch_output a b next_lt]

private theorem patch_mix (a x y z : Assignment) (mixed : (fun v => x v + y v + z v) = read a) :
    (fun v => patch a x v + patch a y v + patch a z v) = a := by
  have cancel (bit given l m r : Bool) (h : l+m+r=given) :
      bit+(l+given) + (bit+(m+given)) + (bit+(r+given)) = bit := by
    cases bit <;> cases given <;> cases l <;> cases m <;> cases r <;> cases h <;> rfl
  funext v
  cases h : indexAt v with
  | none =>
    simp only [patch,h,Option.elim_none]
    cases a v <;> rfl
  | some i =>
    simp only [patch,h,Option.elim_some]
    exact cancel _ _ _ _ _ (congrFun mixed i)

private theorem reduce_row {r : Clause Nat} (used : r ∈ source.2) :
    ∃ i : Fin 3,∀ a : Assignment,source.1.Holds a → (edge i).eval (read a) = true → r.eval a = true := by
  have fromPacket := (raw_mem r).mp used
  simp only [packet,List.mem_append] at fromPacket
  rcases fromPacket with gate | inGuard | tie
  · exact ⟨0,fun a on _ => (CNF.eval_eq_true_iff ..).mp ((board_exact a).mp on).1 r gate⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inGuard
    refine ⟨i,fun a on edgeOn => ?_⟩
    exact (guard_reduces i a ((ties_exact a).mp ((board_exact a).mp on).2).1).trans
      ((narrow_read i a).trans edgeOn)
  · exact ⟨0,fun a on _ => (CNF.eval_eq_true_iff ..).mp ((board_exact a).mp on).2 r tie⟩

theorem pair_spans_under_wiring : AffinePairClosurePackets.PairSpans source := by
  intro r hr t ht a on
  obtain ⟨i,rTest⟩ := reduce_row hr
  obtain ⟨j,tTest⟩ := reduce_row ht
  have iIn : edge i ∈ cycle.2 := List.mem_ofFn.mpr ⟨i,rfl⟩
  have jIn : edge j ∈ cycle.2 := List.mem_ofFn.mpr ⟨j,rfl⟩
  have readable : cycle.1.Holds (read a) := by simp [cycle,AffineSystem.Holds]
  obtain ⟨x,y,z,points,law⟩ :=
    AffinePairClosurePackets.Obstruction.every_pair_spans _ iIn _ jIn _ readable
  refine ⟨patch a x,patch a y,patch a z,?_,patch_mix a x y z law⟩
  have each (b : Assignment) (seen : b ∈ [x,y,z]) :
      source.1.Holds (patch a b) ∧ r.eval (patch a b) = true ∧ t.eval (patch a b) = true := by
    obtain ⟨_,left,right⟩ := points b seen
    have valid := patch_model b on
    exact ⟨valid,rTest _ valid ((patch_preserves_edge i a b).trans left),
      tTest _ valid ((patch_preserves_edge j a b).trans right)⟩
  intro w listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact each x (by simp)
  · exact each y (by simp)
  · exact each z (by simp)

theorem previous_compiler_refuses : AffinePairClosurePackets.certify source = none := by
  let a : Assignment := fun v => v == 0 || v == 20
  exact AffinePairClosurePackets.certify_none_of_pair_spans pair_spans_under_wiring
    (a := a) ((AffineRows.test_exact ..).mp (by decide +kernel)) (by decide +kernel)

def frame : CNF Nat := ports.flatMap (fun v => List.replicate 5 [(v,false),(v,true)])

def input : CNF Nat := packet ++ frame

private def frameBlocks : List Block := blocks (frame,ports)

private theorem split_input : blocks (input,ports) = frameBlocks ++ [localBlock] := by decide +kernel

private theorem frame_passes {b : Block} (occurs : b ∈ frameBlocks) :
    AffinePairClosurePackets.check (AffineCoordinatePackets.board (raw b),raw b) = true := by
  have hits : frameBlocks.all (fun b =>
      AffinePairClosurePackets.check (AffineCoordinatePackets.board (raw b),raw b)) = true := by decide +kernel
  exact List.all_eq_true.mp hits b occurs

theorem graph_cut_runs : (decideCut (input,ports)).isSome = true := by
  apply cut_affine_ready
  intro b hb
  rw [split_input,List.mem_append,List.mem_singleton] at hb
  rcases hb with frameMember | rfl
  · refine ⟨AffineConditionedPackets.projectTo (inside b) (AffineCoordinatePackets.board (raw b)),?_⟩
    simp [report,affine,certify,frame_passes frameMember]
  · obtain ⟨F,hit⟩ := Option.isSome_iff_exists.mp block_certifies
    have projected : affine localBlock = some (AffineConditionedPackets.projectTo (inside localBlock) F) := by
      change (certify source).map _ = _
      simp [hit]
    exact ⟨AffineConditionedPackets.projectTo (inside localBlock) F,by simp [report,projected]⟩

theorem graph_packet_verdict : solveWith 0 input = some true := by
  have threshold : BinaryComponentInterface.highNames input 9 = ports := by decide +kernel
  have inRange : 9 ≤ input.length := by decide +kernel
  have candidate : ports ∈ CoveredPairClosure.candidates input := by
    rw [← threshold,CoveredPairClosure.candidates,CoveredPhaseInterface.candidates]
    exact List.mem_append_left _ (List.mem_append_left _
      (BinaryComponentInterface.high_names_mem _ inRange))
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp graph_cut_runs
  have sat : input.Satisfiable := ⟨fun _ => false,by decide +kernel⟩
  exact (solve_with_admits candidate hit).trans (congrArg some ((cut_exact hit).mpr sat))

def extra : Clause Nat := [(0,false),(1,false),(3,true)]

def retrySource : Source := ([],cycle.2 ++ [extra])

theorem a_new_implication_after_feedback :
    [(0,false),(3,true)] ∉ shortFrame retrySource ∧
      [(0,false),(3,true)] ∈ shortFrame (feed (plan retrySource) retrySource.1,retrySource.2) := by
  refine ⟨by decide +kernel,(short_frame_exact ..).mpr ?_⟩
  have cycleEdge (i : Fin 3) : edge i ∈ shortFrame retrySource := by
    have there : edge i ∈ retrySource.2 := List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact (short_frame_exact ..).mpr ⟨by simp [edge],edge i,there,fun _ h => h,fun _ _ => rfl⟩
  let e : AffineEquation Nat := ⟨[0,1],false⟩
  have nameScope : e.vars ⊆ (shortFrame retrySource).vars := by
    intro v hv
    exact CNF.mem_vars.mpr ⟨edge 0,cycleEdge 0,v == 1,by
      change v ∈ [0,1] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;> decide +kernel⟩
  have learns (a : Assignment) (on : (graph retrySource).Holds a) : e.Holds a := by
    apply (graph_entails retrySource e nameScope).mpr _ a on
    intro b model
    have all : cycle.2.eval b = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      exact (CNF.eval_eq_true_iff ..).mp model _ (cycleEdge i)
    exact (AffinePairClosurePackets.Obstruction.cycle_is_affine _).mp all e (by
      simp [e,equalityBoard])
  refine ⟨by decide,extra,List.mem_append_right _ List.mem_cons_self,?_,?_⟩
  · intro l seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl <;> decide +kernel
  · intro a on
    have eq := learns a ((feed_exact (plan retrySource) retrySource.1 a).mp on).2
    have equal : a 0 = a 1 := by
      change a 0 + (a 1 + 0) = false at eq
      cases h0 : a 0 <;> cases h1 : a 1 <;> simp [h0,h1,Bool.add_eq_xor,Bool.xor] at eq ⊢
    simp [extra,Clause.eval,Literal.eval,equal]

def parityRow : Source := ([⟨[0,1,2],false⟩], [[(0,true),(1,true),(2,true)]])

theorem collective_shortening :
    [(0,true),(1,true)] ∈ shortFrame parityRow ∧
      AffineCollectiveFusion.active (parityRow.1,[(0,true),(1,true),(2,true)]) = [(0,true),(1,true),(2,true)] := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.AffineImplicationPackets.Controls
