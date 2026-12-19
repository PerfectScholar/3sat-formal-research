import ResidualBinaryFrameSharedProjectionNative
import ResidualBinaryFrameRollingStarComparison

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.Examples

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open Rolling.Star (board row board_scope board_model frame frame_width guard_false frame_names FullProjection)

def wire (x y : Nat) : CNF Nat := [[(x,false),(y,true)],[(x,true),(y,false)]]

theorem wire_eval (x y : Nat) (a : Assignment) : (wire x y).eval a = true ↔ a x = a y := by
  cases hx : a x <;> cases hy : a y <;> simp [wire,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy]

def wiredFrame (n : Nat) : CNF Nat := frame n ++ wire 1 (3*n+1)

theorem wired_width (n : Nat) : ∀ r ∈ wiredFrame n, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with before | after
  · exact frame_width n r before
  · simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at after
    rcases after with rfl | rfl <;> rfl

theorem wired_full (n : Nat) : FullProjection (wiredFrame n) n := by
  intro a
  let b (v : Nat) := if v = 0 then false else if v = 3*n+1 then a 1 else a v
  have left : (frame n).eval b = true := guard_false n b rfl
  have atOne : b 1 = a 1 := by simp [b]
  have atWire : b (3*n+1) = a 1 := by simp [b]
  have wired : (wire 1 (3*n+1)).eval b = true := (wire_eval _ _ _).mpr (atOne.trans atWire.symm)
  refine ⟨b,by simp [wiredFrame,CNF.eval_append,left,wired],?_⟩
  intro v positive small
  have off : v ≠ 3*n+1 := by omega
  simp [b,positive.ne',off]

private theorem wired_reads (n v : Nat) (pos : 0 < v) (small : v ≤ 3*n) : v ∈ (wiredFrame n).vars := by
  obtain ⟨r,hr,sgn,read⟩ := CNF.mem_vars.mp (frame_names n v pos small)
  exact CNF.mem_vars.mpr ⟨r,List.mem_append_left (wire 1 (3*n+1)) hr,sgn,read⟩

private theorem board_reads (n v : Nat) (pos : 0 < v) (small : v ≤ 3*n) : v ∈ XORSAT.labels (board n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    apply XORSAT.mem_labels.mpr
    by_cases old : v ≤ 3*n
    · obtain ⟨r,hr,read⟩ := XORSAT.mem_labels.mp (ih old)
      exact ⟨r,List.mem_cons_of_mem _ hr,read⟩
    · refine ⟨row n,List.mem_cons_self,?_⟩
      simp [row]
      omega

theorem wired_no_order_fits {n limit : Nat} {es : XORSAT.System} (small : limit+1 < 3^n)
    (reordered : (board n).Perm es) : Rolling.solve limit (es,wiredFrame n) = none := by
  let s : State := (es,wiredFrame n)
  let base := center s.2
  have frameLive : s.2.Satisfiable := by
    obtain ⟨a,live,_⟩ := wired_full n (fun _ => false)
    exact ⟨a,live⟩
  have model : s.2.eval base.contains = true := by
    rw [center_reads]
    exact TwoSAT.eval_assignment_of_satisfiable (wired_width n) frameLive
  have width : s.2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (wired_width n r hr)
  have large := Rolling.Star.full_size_of_cube (wired_width n) (wired_full n) model (Rolling.frame_covered s)
    (fun v hp hb => Rolling.frame_covered s (wired_reads n v hp hb))
    (fun _ hr => Rolling.equation_covered s hr)
    (fun _ _ => ⟨fun b e he => b e (reordered.mem_iff.mp he),fun b e he => b e (reordered.mem_iff.mpr he)⟩)
  have refused := Rolling.run_none_of_full_size (Nat.lt_of_lt_of_le small large)
  change Rolling.solve limit s = none
  rw [Rolling.solve,ite_eq_left width,Rolling.solveWith,ite_eq_left model,refused]
  rfl

theorem private_cover_declines {n : Nat} {es : XORSAT.System} (positive : 0 < n)
    (reordered : (board n).Perm es) : PrivateCover.solve (es,wiredFrame n) = none := by
  let s : State := (es,wiredFrame n)
  have on : 1 ∈ XORSAT.labels es := by
    obtain ⟨r,hr,read⟩ := XORSAT.mem_labels.mp (board_reads n 1 (by omega) (by omega))
    exact XORSAT.mem_labels.mpr ⟨r,reordered.mem_iff.mp hr,read⟩
  have off : 3*n+1 ∉ XORSAT.labels es := by
    intro listed
    obtain ⟨r,hr,read⟩ := XORSAT.mem_labels.mp listed
    have h := (board_scope n r (reordered.mem_iff.mpr hr) _ read).2
    omega
  have pos : [(3*n+1,true)] ∈ PrivateCover.privateFrame s := by
    have reads : [(1,false),(3*n+1,true)] ∈ s.2 := List.mem_append_right _ List.mem_cons_self
    exact List.mem_map.mpr ⟨_,reads,by simp [PrivateCover.privateRow,s,on,off]⟩
  have neg : [(3*n+1,false)] ∈ PrivateCover.privateFrame s := by
    have reads : [(1,true),(3*n+1,false)] ∈ s.2 := List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact List.mem_map.mpr ⟨_,reads,by simp [PrivateCover.privateRow,s,on,off]⟩
  have no : ¬ (PrivateCover.privateFrame s).Satisfiable := by
    rintro ⟨a,good⟩
    have p := (CNF.eval_eq_true_iff ..).mp good _ pos
    have q := (CNF.eval_eq_true_iff ..).mp good _ neg
    simp [Clause.eval_cons,Literal.eval] at p q
    simp [p] at q
  have refuse : ¬ PrivateCover.accepts (PrivateCover.privateFrame s) = true := fun hit =>
    no ((PrivateCover.accepts_exact _).mp hit).2
  exact ite_eq_right refuse

theorem solves_wired {n limit : Nat} {es : XORSAT.System} (reordered : (board n).Perm es) :
    solve limit (es,wiredFrame n) = some true := by
  have extension : ∀ a, es.Holds a → ∃ b, (wiredFrame n).eval b = true ∧
      GuardedCoreProjection.Agree (XORSAT.labels es) b a := by
    intro a _
    obtain ⟨b,live,agrees⟩ := wired_full n a
    refine ⟨b,live,?_⟩
    intro v hv
    obtain ⟨row,hr,read⟩ := XORSAT.mem_labels.mp hv
    have h := board_scope n row (reordered.mem_iff.mpr hr) v read
    exact agrees v h.1 h.2
  have good := solves_of_all_extend (s := (es,wiredFrame n)) (wired_width n) limit extension
  have sat : XORSAT.solve es = true := by
    have original : XORSAT.Satisfiable (board n) := ⟨_,board_model n⟩
    obtain ⟨a,model⟩ := original
    exact (XORSAT.solve_eq_true_iff es).mpr ⟨a,fun e he => model e (reordered.mem_iff.mpr he)⟩
  rw [good,sat]

theorem adaptive_separation {n limit : Nat} {es : XORSAT.System} (small : limit+1 < 3^n)
    (reordered : (board n).Perm es) : Rolling.solve limit (es,wiredFrame n) = none ∧
      PrivateCover.solve (es,wiredFrame n) = none ∧ solve limit (es,wiredFrame n) = some true := by
  have nPositive : 0 < n := by cases n <;> simp_all
  exact ⟨wired_no_order_fits small reordered,private_cover_declines nPositive reordered,solves_wired reordered⟩

private def aliasFrame : CNF Nat := wire 1 0 ++ wire 2 0
private def same : State := ([⟨[1,2],false⟩],aliasFrame)
private def opposite : State := ([⟨[1,2],true⟩],aliasFrame)

theorem projected_equality_controls :
    (project same).eval (fun v => v == 1) = false ∧ (trim same).2 = [] ∧ solve 0 same = some true ∧
      (trim opposite).2 ≠ [] ∧ solve 4 opposite = some false := by
  decide +kernel

private def raw : CNF Nat :=
  AffineCertificate.rows (1,2,3,true) ++ AffineCertificate.rows (4,5,6,true) ++ wiredFrame 2

set_option maxHeartbeats 2000000 in
theorem raw_adapts :
    PrivateCover.solve (AffineAbsorption.reduce (raw,[])) = none ∧
      solve 0 (AffineAbsorption.reduce (raw,[])) = some true ∧ decideCNF 0 raw = some true := by
  decide +kernel

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.Examples
