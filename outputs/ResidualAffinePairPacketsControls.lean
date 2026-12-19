import ResidualAffinePairPacketsNative
import ResidualCoveredPairClosureControls

namespace CanonicalResidual.PinSummary.ExteriorScope.AffinePairPackets.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open GuardComponents (Block splitRows)
open AffineAbsorption (State)
open BinaryComponentInterface (inside majority binary_cnf_majority)
open PrivatePivotBinaryInterface (blocks raw binary)
open CoveredPairClosure.Controls (xorRows)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover
  (phases Members ScopedBinary Represents)

set_option maxHeartbeats 7600000
set_option maxRecDepth 23000

def privateLabel (second : Bool) : Nat := if second then 20 else 10

def link (u v : Nat) (flip : Bool) : CNF Nat :=
  [[(u,false),(v,!flip)],[(u,true),(v,flip)]]

def packet (h : Nat) (flip : Bool) : CNF Nat :=
  xorRows 0 1 h ++ xorRows 2 3 (h+1) ++ link h (h+1) flip

def cut : List Nat := [0,1,2,3]

def localBlock (second flip : Bool) : Block := (splitRows (packet (privateLabel second) flip,cut)).reverse

def frame : CNF Nat := [[(0,false)]]

def input (flip : Bool) : CNF Nat := packet 10 false ++ packet 20 flip ++ frame

def board (flip : Bool) : XORSAT.System := [⟨cut,flip⟩]

private theorem board_eval (flip : Bool) (a : Nat → Bool) :
    (board flip).Holds a ↔ Bool.xor (Bool.xor (a 0) (a 1)) (Bool.xor (a 2) (a 3)) = flip := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp [board,cut,AffineSystem.Holds,AffineEquation.Holds,h0,h1,h2,h3,Bool.xor] <;>
    cases flip <;> decide +kernel

private theorem xor_eval (u v w : Nat) (a : Nat → Bool) :
    (xorRows u v w).eval a = true ↔ Bool.xor (a u) (a v) = a w := by
  cases hu : a u <;> cases hv : a v <;> cases hw : a w <;>
    simp [xorRows,CNF.eval,Clause.eval,Literal.eval,hu,hv,hw,Bool.xor]

private theorem link_eval (u v : Nat) (flip : Bool) (a : Nat → Bool) :
    (link u v flip).eval a = true ↔ Bool.xor (a u) (a v) = flip := by
  cases hu : a u <;> cases hv : a v <;> cases flip <;>
    simp [link,CNF.eval,Clause.eval,Literal.eval,hu,hv,Bool.xor]

private theorem packet_eval (h : Nat) (flip : Bool) (a : Nat → Bool) :
    (packet h flip).eval a = true ↔
      Bool.xor (a 0) (a 1) = a h ∧ Bool.xor (a 2) (a 3) = a (h+1) ∧ Bool.xor (a h) (a (h+1)) = flip := by
  simp only [packet,CNF.eval_append,Bool.and_eq_true,xor_eval,link_eval]
  tauto

theorem projected_packet {h : Nat} (fresh : 4 ≤ h) (flip : Bool) (a : Nat → Bool) :
    CoveredPairProjection.Projected (packet h flip,(h,h+1)) a ↔ (board flip).Holds a := by
  rw [board_eval,CoveredPairProjection.Projected]
  constructor
  · rintro ⟨w,agree,model⟩
    obtain ⟨left,right,link⟩ := (packet_eval h flip w).mp model
    have h0 : w 0 = a 0 := agree 0 (by change 0 ≠ h; omega) (by change 0 ≠ h+1; omega)
    have h1 : w 1 = a 1 := agree 1 (by change 1 ≠ h; omega) (by change 1 ≠ h+1; omega)
    have h2 : w 2 = a 2 := agree 2 (by change 2 ≠ h; omega) (by change 2 ≠ h+1; omega)
    have h3 : w 3 = a 3 := agree 3 (by change 3 ≠ h; omega) (by change 3 ≠ h+1; omega)
    rw [← h0,← h1,← h2,← h3,left,right,link]
  · intro same
    let w (v : Nat) := if v = h then Bool.xor (a 0) (a 1)
      else if v = h+1 then Bool.xor (a 2) (a 3) else a v
    refine ⟨w,fun v l r => by simp [w,l,r],(packet_eval h flip w).mpr ?_⟩
    have outside (v : Nat) (hv : v < 4) : w v = a v := by
      change (if v = h then Bool.xor (a 0) (a 1) else if v = h+1 then Bool.xor (a 2) (a 3) else a v) = a v
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    have l : w h = Bool.xor (a 0) (a 1) := by simp [w]
    have r : w (h+1) = Bool.xor (a 2) (a 3) := by simp [w]
    exact ⟨by rw [outside 0 (by decide),outside 1 (by decide),l],
      by rw [outside 2 (by decide),outside 3 (by decide),r],by rwa [l,r]⟩

private def mark (flip : Bool) (u v : Nat) (w : Nat) : Bool :=
  ((w == 3) && flip) || w == u || w == v

theorem packet_individually_satisfiable (second flip : Bool) :
    (packet (privateLabel second) flip).Satisfiable := by
  have allowed : (board flip).Holds (mark flip 5 5) := by
    rw [board_eval]
    cases flip <;> decide +kernel
  obtain ⟨a,_,yes⟩ := (projected_packet (h := privateLabel second)
    (by cases second <;> decide +kernel) flip _).mpr allowed
  exact ⟨a,yes⟩

private theorem board_not_binary (flip : Bool) :
    ¬ ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2) ∧ ∀ a,g.eval a = true ↔ (board flip).Holds a := by
  rintro ⟨g,thin,h⟩
  have x : (board flip).Holds (mark flip 5 5) := by
    rw [board_eval]
    cases flip <;> decide +kernel
  have y : (board flip).Holds (mark flip 0 1) := by
    rw [board_eval]
    cases flip <;> decide +kernel
  have z : (board flip).Holds (mark flip 0 2) := by
    rw [board_eval]
    cases flip <;> decide +kernel
  have no : ¬ (board flip).Holds (majority (mark flip 5 5) (mark flip 0 1) (mark flip 0 2)) := by
    rw [board_eval]
    cases flip <;> decide +kernel
  exact no ((h _).mp (binary_cnf_majority thin ((h _).mpr x) ((h _).mpr y) ((h _).mpr z)))

private theorem local_labels (second flip : Bool) :
    raw (localBlock second flip) = (packet (privateLabel second) flip).reverse ∧
    inside (localBlock second flip) = [2,3,0,1] ∧
    ends (localBlock second flip) = some (privateLabel second+1,privateLabel second) ∧
    binary (localBlock second flip) = false := by cases second <;> cases flip <;> decide +kernel

theorem packet_report (second flip : Bool) :
    ∃ F : XORSAT.System, report (localBlock second flip) = some (F,[]) ∧
      ∀ a : Nat → Bool,F.Holds a ↔ (board flip).Holds a := by
  let b := localBlock second flip
  let p := (privateLabel second+1,privateLabel second)
  let s : Sheet := (four b p,inside b)
  obtain ⟨body,ports,seen,wide⟩ := local_labels second flip
  have thin : narrow s = true := by cases second <;> cases flip <;> decide +kernel
  have shape : ScopedBinary s.2 (phases s.1) := fun f hf => ⟨four_scope seen hf,
    fun r hr => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp thin f hf) r hr)⟩
  have match_ (a : Nat → Bool) : Members (phases s.1) a ↔ (board flip).Holds a := by
    change Members (phases (four b p)) a ↔ _
    rw [four_exact]
    change CoveredPairProjection.Projected (raw (localBlock second flip),p) a ↔ _
    rw [body]
    apply Iff.trans ?_ (projected_packet (h := privateLabel second) (by cases second <;> decide +kernel) flip a)
    have reverse (x : Nat → Bool) :
        CNF.eval x (packet (privateLabel second) flip).reverse = (packet (privateLabel second) flip).eval x := by
      rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
      simp only [List.mem_reverse]
    simp only [CoveredPairProjection.Projected,reverse]
    constructor <;> rintro ⟨w,kept,model⟩ <;> exact ⟨w,fun v l r => kept v r l,model⟩
  have localRep : Represents s.2 (phases s.1) (board flip) := by
    constructor
    · intro e used v hv
      have eq : e = (⟨cut,flip⟩ : AffineEquation Nat) := List.mem_singleton.mp used
      subst e
      change v ∈ inside (localBlock second flip)
      rw [ports]
      change v ∈ cut at hv
      simp only [cut,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
      tauto
    · exact fun a => (match_ a).symm
  have refuses : ¬ ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2) ∧
      ∀ a,g.eval a = true ↔ Members (phases s.1) a := by
    rintro ⟨g,width,exact_⟩
    exact board_not_binary flip ⟨g,width,fun a => (exact_ a).trans (match_ a)⟩
  obtain ⟨F,hF⟩ := recognizes_affine_only shape localRep refuses
  refine ⟨F,?_,?_⟩
  · simpa [report,wide,seen,s,b,p] using hF
  · intro a
    have yes := (recognize_exact (fun f hf => (shape f hf).1) hF).2 a
    simpa [Models] using yes.trans (match_ a)

private theorem found_cut (flip : Bool) :
    BinaryComponentInterface.highNames (input flip) 7 = cut := by cases flip <;> decide +kernel

private theorem panel_order (flip : Bool) :
    blocks (input flip,cut) = [splitRows (frame,cut),localBlock true flip,localBlock false false] := by
  cases flip <;> decide +kernel

theorem prepares_mixed (flip : Bool) : ∃ s : State, prepare (input flip,cut) = some s ∧
    s.2 = frame ∧ ∀ a : Nat → Bool,s.1.Holds a ↔ (board false ++ board flip).Holds a := by
  obtain ⟨F,hF,exactF⟩ := packet_report false false
  obtain ⟨G,hG,exactG⟩ := packet_report true flip
  have ordinary : report (splitRows (frame,cut)) = some ([],frame) := by decide +kernel
  refine ⟨((G ++ F).dedup,frame),?_,rfl,?_⟩
  · simp only [prepare,panel_order,List.map_cons,List.map_nil,hF,hG,ordinary,merge]
    simp [frame]
  · intro a
    simp only [AffineSystem.Holds,List.mem_dedup,List.forall_mem_append]
    exact ((exactG a).and (exactF a)).trans and_comm

theorem mixed_cut_ready (flip : Bool) : (decideCut (input flip,cut)).isSome = true := by
  obtain ⟨s,hs,hframe,match_⟩ := prepares_mixed flip
  have thin : ∀ r ∈ s.2,r.length ≤ 2 := by simp [hframe,frame]
  have admitted := finish_small_presentation thin (H := board false ++ board flip)
    (by simp [board]) (fun a => (match_ a).symm)
  simpa [decideCut,hs] using admitted

private theorem positive : (input false).Satisfiable := ⟨fun _ => false,by decide +kernel⟩

private theorem negative : ¬ (input true).Satisfiable := by
  obtain ⟨s,hs,_,match_⟩ := prepares_mixed true
  intro source
  obtain ⟨a,core,_⟩ := (prepare_exact hs).2.mpr source
  have both := (AffineRelativeBasis.holds_append _ _ _).mp ((match_ a).mp core)
  exact Bool.false_ne_true (((board_eval false a).mp both.1).symm.trans ((board_eval true a).mp both.2))

theorem opposite_joint_verdicts :
    solveWith 0 (input false) = some true ∧ solveWith 0 (input true) = some false := by
  have cutMember (flip : Bool) : cut ∈ CoveredPairClosure.candidates (input flip) := by
    rw [← found_cut flip,CoveredPairClosure.candidates,CoveredPhaseInterface.candidates]
    exact List.mem_append_left _ (List.mem_append_left _
      (BinaryComponentInterface.high_names_mem _ (by cases flip <;> decide +kernel)))
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (mixed_cut_ready false)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (mixed_cut_ready true)
  have yes := (decide_cut_exact ht).mpr positive
  have no := Bool.eq_false_of_not_eq_true (fun h => negative ((decide_cut_exact hb).mp h))
  exact ⟨(solve_with_admits (cutMember false) ht).trans (congrArg some yes),
    (solve_with_admits (cutMember true) hb).trans (congrArg some no)⟩

end CanonicalResidual.PinSummary.ExteriorScope.AffinePairPackets.Controls
