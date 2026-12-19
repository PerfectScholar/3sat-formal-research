import ResidualAffineCoordinatePacketsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffineCoordinatePackets.Controls

open Cslib.Logic.PL Cslib.Complexity
open GuardComponents (Block splitRows)
open PrivatePivotBinaryInterface (blocks raw binary)
open BinaryComponentInterface (inside majority binary_cnf_majority)
open GuardedCoreProjection (Projects)
open AffineAbsorption (State)
open AffinePairPackets (Sheet Ends Models)
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover
  (phases Members ScopedBinary Represents)

set_option maxHeartbeats 6200000
set_option maxRecDepth 20000

def ports : List Nat := [0,1,2,3,4,5]

def packet : CNF Nat :=
  AffineCertificate.rows (0,1,10,false) ++ AffineCertificate.rows (2,3,11,false) ++
  AffineCertificate.rows (4,5,12,false) ++ AffineCertificate.rows (10,11,12,false)

def localBlock : Block := (splitRows (packet,ports)).reverse

private abbrev d : Data := packetData localBlock
private abbrev p : Ends := (10,11)

private theorem raw_eq : raw localBlock = packet.reverse := by decide +kernel
private theorem ports_eq : inside localBlock = [4,5,2,3,0,1] := by decide +kernel
private theorem hidden_eq : privateNames d.1.2 d.2 = [10,11,12] := by decide +kernel

theorem previous_report_declines : AffinePairPackets.report localBlock = none := by decide +kernel

private theorem gate (u v w : Nat) (a : Nat → Bool) :
    (AffineCertificate.equation (u,v,w,false)).Holds a ↔ a u + a v = a w := by
  cases h1 : a u <;> cases h2 : a v <;> cases h3 : a w <;>
    simp [AffineCertificate.equation,AffineEquation.Holds,h1,h2,h3,Bool.add_eq_xor,Bool.xor]

private theorem board_has_gate :
    AffineCertificate.equation (10,11,12,false) ∈ d.1.1 := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply AffineCertificate.offered_of_rows
  intro r inGate
  rw [raw_eq,List.mem_reverse]
  exact List.mem_append_right _ inGate

private theorem known_pure {v : Nat} (hv : v ∈ privateNames d.1.2 d.2) :
    ∃ c,c ∈ coefficients ∧ test d p v (none,c) = true := by
  rw [hidden_eq] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  have empty (x : Bool) : false + x = x := by cases x <;> rfl
  have zero (x : Bool) : x + false = x := by cases x <;> rfl
  rcases hv with rfl | rfl | rfl
  · refine ⟨((true,false),false),by decide +kernel,(AffineWidthTwo.implies_exact _ _).mpr ?_⟩
    intro a _
    exact (equation_exact p 10 _ a).mpr (by simp [value,shift,empty,zero])
  · refine ⟨((false,true),false),by decide +kernel,(AffineWidthTwo.implies_exact _ _).mpr ?_⟩
    intro a _
    exact (equation_exact p 11 _ a).mpr (by simp [value,shift,empty,zero])
  · refine ⟨((true,true),false),by decide +kernel,(AffineWidthTwo.implies_exact _ _).mpr ?_⟩
    intro a good
    exact (equation_exact p 12 _ a).mpr (by simpa [value,shift,empty,zero] using ((gate 10 11 12 a).mp
      (good _ board_has_gate)).symm)

private theorem pure_choices (v : Nat) (hv : v ∈ privateNames d.1.2 d.2) :
    ∃ e,pickExpression d p v = some e ∧ e.1 = none := by
  obtain ⟨c,seen,yes⟩ := known_pure hv
  exact pure_expression seen yes

private theorem complete_table : ready d (table d p) = true :=
  ready_if fun v hv => let ⟨e,he,_⟩ := pure_choices v hv; ⟨e,he⟩

private theorem all_rows :
    (raw localBlock).all (fun r => decide (r.length ≤ 3) &&
      r.any (fun l => !(inside localBlock).contains l.1)) = true := by decide +kernel

private theorem short_phases :
    ∀ f ∈ phases (four (body d p)),∀ r ∈ f,r.length ≤ 2 := by
  have every (x y : Bool) : ∀ r ∈ ground (body d p) x y,r.length ≤ 2 := by
    apply ground_binary x y complete_table
    · intro v hv e selected
      obtain ⟨f,hf,pure⟩ := pure_choices v hv
      have eq := Option.some.inj ((lookup_source selected).symm.trans hf)
      exact eq ▸ pure
    · intro r hr
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_rows r hr)).1
    · intro r hr _
      obtain ⟨l,hl,outside⟩ :=
        List.any_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_rows r hr)).2
      refine ⟨l,hl,?_⟩
      change l.1 ∉ inside localBlock
      simpa using outside
  intro f hf
  simp only [phases,four,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact every false false
  · exact every false true
  · exact every true false
  · exact every true true

def parity (a : Nat → Bool) : Prop := a 4 + a 5 = (a 0 + a 1) + (a 2 + a 3)

private theorem packet_eval (a : Nat → Bool) :
    (raw localBlock).eval a = true ↔
      a 0 + a 1 = a 10 ∧ a 2 + a 3 = a 11 ∧ a 4 + a 5 = a 12 ∧ a 10 + a 11 = a 12 := by
  have reverse : CNF.eval a packet.reverse = packet.eval a := by
    rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    simp only [List.mem_reverse]
  rw [raw_eq,reverse]
  simp only [packet,CNF.eval_append,Bool.and_eq_true,AffineCertificate.rows_equation,gate]
  tauto

theorem projection_is_parity (a : Nat → Bool) : Projects (raw localBlock) (inside localBlock) a ↔ parity a := by
  constructor
  · rintro ⟨w,model,agree⟩
    obtain ⟨h1,h2,h3,h4⟩ := (packet_eval w).mp model
    have port (u : Nat) (h : u ∈ ports) : w u = a u := by
      apply agree
      rw [ports_eq]
      simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
      tauto
    unfold parity
    rw [← port 0 (by decide),← port 1 (by decide),← port 2 (by decide),
      ← port 3 (by decide),← port 4 (by decide),← port 5 (by decide),h1,h2,h3,h4]
  · intro yes
    let w (v : Nat) := if v = 10 then a 0 + a 1 else if v = 11 then a 2 + a 3
      else if v = 12 then (a 0 + a 1) + (a 2 + a 3) else a v
    refine ⟨w,(packet_eval w).mpr ?_,?_⟩
    · simpa [w,parity] using yes
    · intro v hv
      rw [ports_eq] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def visibleBoard : XORSAT.System := [⟨ports,false⟩]

private theorem parity_board (a : Nat → Bool) : visibleBoard.Holds a ↔ parity a := by
  simp only [visibleBoard,AffineSystem.Holds,List.mem_cons,List.not_mem_nil,or_false,forall_eq,
    AffineEquation.Holds,ports,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,parity]
  have split (x y z : Bool) : (x+y)+z=false ↔ z=x+y := by
    cases x <;> cases y <;> cases z <;> decide +kernel
  rw [show a 0 + (a 1 + (a 2 + (a 3 + (a 4 + a 5)))) =
    ((a 0 + a 1) + (a 2 + a 3)) + (a 4 + a 5) by ac_rfl,split]

private theorem phases_match (a : Nat → Bool) : Members (phases (four (body d p))) a ↔ parity a :=
  (phases_exact complete_table (fun _ => board_sound) a).trans (projection_is_parity a)

theorem two_coordinates_suffice : (coordinated localBlock).isSome = true := by
  let s : Sheet := (four (body d p),d.2)
  have shape : ScopedBinary s.2 (phases s.1) := fun f hf => ⟨phases_scope hf,short_phases f hf⟩
  have repr : Represents s.2 (phases s.1) visibleBoard := by
    constructor
    · intro e he v hv
      have one : e = (⟨ports,false⟩ : AffineEquation Nat) := List.mem_singleton.mp he
      subst e
      change v ∈ ports at hv
      change v ∈ inside localBlock
      rw [ports_eq]
      simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
      tauto
    · intro a
      exact (parity_board a).trans (phases_match a).symm
  have found := AffinePairPackets.recognizes_affine (s := s) shape repr
  exact coordinated_ready (p := p) (by decide +kernel) (by simpa [offer,body,s,complete_table] using found)

private def marked (u v w : Nat) : Bool := w == u || w == v

private theorem parity_not_binary :
    ¬ ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2) ∧ ∀ a,g.eval a = true ↔ parity a := by
  rintro ⟨g,thin,verdict⟩
  have empty : parity (fun _ => false) := by unfold parity; decide +kernel
  have left : parity (marked 0 1) := by unfold parity; decide +kernel
  have right : parity (marked 0 2) := by unfold parity; decide +kernel
  have bad : ¬ parity (majority (fun _ => false) (marked 0 1) (marked 0 2)) := by
    unfold parity
    decide +kernel
  exact bad ((verdict _).mp (binary_cnf_majority thin
    ((verdict _).mpr empty) ((verdict _).mpr left) ((verdict _).mpr right)))

theorem exact_packet_report : ∃ F : XORSAT.System,report localBlock = some (F,[]) ∧
    ∀ a,F.Holds a ↔ visibleBoard.Holds a := by
  obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp two_coordinates_suffice
  obtain ⟨_,basis,_,_,offered,_⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨thin,exact_⟩ := offer_exact offered (fun _ => board_sound)
  have projected (a : Nat → Bool) : Models out a ↔ parity a :=
    (exact_ a).trans (projection_is_parity a)
  have linear : out.2 = [] := by
    rcases coordinated_form hit with left | right
    · exact False.elim (parity_not_binary ⟨out.2,thin,fun a => by
        simpa [Models,left,AffineSystem.Holds] using projected a⟩)
    · exact right
  refine ⟨out.1,?_,?_⟩
  · simp [report,hit,← linear]
  · intro a
    simpa [Models,linear] using (projected a).trans (parity_board a).symm

def frame : CNF Nat :=
  ports.flatMap (fun v => List.replicate 5 [(v,false),(v,true)])

def input : CNF Nat := packet ++ frame

private def frameBlocks : List Block := blocks (frame,ports)
private def frameRows : CNF Nat := (frameBlocks.flatMap raw).dedup

private theorem split_input : blocks (input,ports) = frameBlocks ++ [localBlock] := by decide +kernel
private theorem frame_reports : ∀ b ∈ frameBlocks,report b = some ([],raw b) := by
  have check : frameBlocks.all (fun b => decide (report b = some ([],raw b))) = true := by decide +kernel
  intro b hb
  exact of_decide_eq_true (List.all_eq_true.mp check b hb)

private theorem frame_width : ∀ r ∈ frameRows,r.length ≤ 2 := by
  have check : frameRows.all (fun r => decide (r.length ≤ 2)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp check r hr)

private theorem fixed_cut_ready : (decideCut (input,ports)).isSome = true := by
  obtain ⟨F,linear,proof⟩ := exact_packet_report
  let out : State := (F.dedup,frameRows)
  have joined : prepare (input,ports) = some out := by
    have reports : frameBlocks.map report = frameBlocks.map (fun b => some ([],raw b)) :=
      List.map_congr_left frame_reports
    have empty : frameBlocks.flatMap (fun (_ : Block) => ([] : XORSAT.System)) = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp [prepare,split_input,reports,linear,AffinePairPackets.merge,out,frameRows,List.flatMap_map,
      Function.comp_def,empty]
  have ready := AffinePairPackets.finish_small_presentation (s := out) frame_width
    (H := visibleBoard) (by decide +kernel) (fun a => by
      simpa [out,AffineSystem.Holds] using (proof a).symm)
  simpa [decideCut,joined] using ready

theorem expanded_cut_verdict : solveWith 0 input = some true := by
  have threshold : BinaryComponentInterface.highNames input 9 = ports := by decide +kernel
  have inRange : 9 ≤ input.length := by decide +kernel
  have candidate : ports ∈ CoveredPairClosure.candidates input := by
    rw [← threshold,CoveredPairClosure.candidates,CoveredPhaseInterface.candidates]
    exact List.mem_append_left _ (List.mem_append_left _
      (BinaryComponentInterface.high_names_mem _ inRange))
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp fixed_cut_ready
  have sat : input.Satisfiable := ⟨fun _ => false,by decide +kernel⟩
  exact (solve_with_admits candidate hit).trans (congrArg some ((cut_exact hit).mpr sat))

end CanonicalResidual.PinSummary.ExteriorScope.AffineCoordinatePackets.Controls
