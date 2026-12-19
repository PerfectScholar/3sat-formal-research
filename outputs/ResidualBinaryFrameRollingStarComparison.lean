import ResidualBinaryFrameRollingStar
import ResidualBinaryFramePrivateCover

namespace CanonicalResidual.BinaryFrameMonomials.Rolling.Star

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)

private def onePerTriple (v : Nat) : Bool := decide (v % 3 = 1)

theorem board_model (n : Nat) : (board n).Holds onePerTriple := by
  induction n with
  | zero => simp [AffineSystem.Holds,board]
  | succ n ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | old
    · have first : (3*n+1)%3 = 1 := by omega
      have second : (3*n+2)%3 = 2 := by omega
      have third : (3*n+3)%3 = 0 := by omega
      simp [row,AffineEquation.Holds,onePerTriple,first,second,third,Bool.add_eq_xor]
    · exact ih e old

private theorem private_star {n : Nat} {es : XORSAT.System} (absent : 0 ∉ XORSAT.labels es) :
    PrivateCover.accepts (PrivateCover.privateFrame (es,frame n)) = true := by
  apply (PrivateCover.accepts_exact _).mpr
  constructor
  · intro r hr
    obtain ⟨original,ho,rfl⟩ := List.mem_map.mp hr
    exact (List.length_filter_le _ _).trans (frame_width n original ho)
  · refine ⟨fun _ => false,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨original,ho,rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ho
    have kept : (0,false) ∈ PrivateCover.privateRow (XORSAT.labels es) [(0,false),(i+1,false)] :=
      List.mem_filter.mpr ⟨List.mem_cons_self,by simp [absent]⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(0,false),kept,rfl⟩

theorem cover_accepts_every_order {n : Nat} {es : XORSAT.System} (reordered : (board n).Perm es) :
    PrivateCover.solve (es,frame n) = some true := by
  have absent : 0 ∉ XORSAT.labels es := by
    intro hit
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp hit
    exact (Nat.lt_irrefl 0) (board_scope n e (reordered.mem_iff.mpr he) 0 hv).1
  have sat : XORSAT.solve es = true := (XORSAT.solve_eq_true_iff es).mpr
    ⟨onePerTriple,fun e he => board_model n e (reordered.mem_iff.mpr he)⟩
  simp [PrivateCover.solve,private_star absent,sat]

theorem representation_separation {n limit : Nat} {es : XORSAT.System} (small : limit+1 < 3^n)
    (reordered : (board n).Perm es) : solve limit (es,frame n) = none ∧
      PrivateCover.solve (es,frame n) = some true :=
  ⟨no_order_fits small reordered,cover_accepts_every_order reordered⟩

private def raw : CNF Nat :=
  AffineCertificate.rows (1,2,3,true) ++ AffineCertificate.rows (4,5,6,true) ++ frame 2

set_option maxHeartbeats 1500000 in
theorem raw_cover : PrivateCover.solve (AffineAbsorption.reduce (raw,[])) = some true ∧
    PrivateCover.decideCNF 0 raw = some true := by
  decide +kernel

theorem shared_clause_can_block_cover : PrivateCover.solve (board 2,[(1,true)] :: frame 2) = none := by
  decide +kernel

end CanonicalResidual.BinaryFrameMonomials.Rolling.Star
