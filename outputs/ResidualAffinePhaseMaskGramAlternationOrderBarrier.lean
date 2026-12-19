import ResidualAffinePhaseMaskGramAlternationClosureNative
import ResidualAffinePhaseMaskGramDifferenceControls

/-! A satisfiable binary triangle has an affine final solution set. Every
two-clause prefix has both sides spanning the full ambient cube. Thus no
permutation repairs the stream, even after rank-one closure. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.OrderBarrier

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open Difference.Controls (cube cube_twist cube_reads)

set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

def notBoth : Row := [(0,false),(1,false)]

def back : Row := [(0,true),(2,false)]

def atLeast : Row := [(1,true),(2,true)]

def triangle : CNF Nat := [notBoth,back,atLeast]

def triangleBoard : Equations := [⟨[0,2],false⟩,⟨[0,1],true⟩]

theorem triangle_exact (a : Assignment) :
    triangleBoard.Holds a ↔ triangle.eval a = true := by
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [triangleBoard,triangle,notBoth,back,atLeast,AffineSystem.Holds,AffineEquation.Holds,
      CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
      Bool.zero_eq_false,Bool.add_eq_xor,x,y,z]

theorem triangle_final_affine {cs : CNF Nat} (order : cs.Perm triangle) :
    ∀ a : Assignment, alternates [triangleBoard] a ↔ cs.eval a = true := by
  intro a
  have rep : alternates [triangleBoard] a ↔ triangle.eval a = true := by
    simpa [alternates] using triangle_exact a
  rw [rep]
  refine ⟨fun h => (CNF.eval_eq_true_iff ..).mpr fun c used => ?_,
    fun h => (CNF.eval_eq_true_iff ..).mpr fun c used => ?_⟩
  · exact (CNF.eval_eq_true_iff ..).mp h c (order.mem_iff.mp used)
  · exact (CNF.eval_eq_true_iff ..).mp h c (order.mem_iff.mpr used)

private abbrev Point := Bool × Bool × Bool

private def corners : List Point :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

private def write (a : Assignment) (p : Point) : Assignment := cube a p.1 p.2.1 p.2.2

private def mix (x y z : Point) : Point :=
  (x.1+y.1+z.1,x.2.1+y.2.1+z.2.1,x.2.2+y.2.2+z.2.2)

private def spansTest (cs : CNF Nat) (b : Bool) : Bool :=
  let side := corners.filter fun p => cs.eval (write (fun _ => false) p) == b
  let sums := side.flatMap fun x => side.flatMap fun y => side.map (mix x y)
  corners.all sums.contains

private theorem avoids_tail {cs : CNF Nat}
    (locality : ∀ c ∈ cs, ∀ l ∈ c, l.1 < 3) (a : Assignment) (p : Point) :
    cs.eval (write a p) = cs.eval (write (fun _ => false) p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,Clause.eval_eq_true_iff]
  apply forall₂_congr
  intro c hc
  apply exists_congr
  intro l
  apply and_congr_right
  intro hl
  have range := locality c hc l hl
  have slots : l.1 = 0 ∨ l.1 = 1 ∨ l.1 = 2 := by omega
  rcases slots with zero | one | two
  · simp [write,zero,cube]
  · simp [write,one,cube]
  · simp [write,two,cube]

private theorem spans_of_test {cs : CNF Nat} {b : Bool}
    (locality : ∀ c ∈ cs, ∀ l ∈ c, l.1 < 3) (test : spansTest cs b = true) :
    Spans [] (fun a => cs.eval a = b) := by
  intro F includes a _
  let read : Point := (a 0,a 1,a 2)
  let side := corners.filter fun p => cs.eval (write (fun _ => false) p) == b
  have readMem : read ∈ corners := by
    cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;> simp [read,corners,x,y,z]
  have found := List.contains_iff_mem.mp (List.all_eq_true.mp test read readMem)
  obtain ⟨x,hx,hxRest⟩ := List.mem_flatMap.mp found
  obtain ⟨y,hy,hyRest⟩ := List.mem_flatMap.mp hxRest
  obtain ⟨z,hz,point⟩ := List.mem_map.mp hyRest
  have accepts (p : Point) (hp : p ∈ side) : F.Holds (write a p) := by
    apply includes _ (by simp [AffineSystem.Holds])
    rw [avoids_tail locality]
    exact beq_iff_eq.mp (List.mem_filter.mp hp).2
  have h := Support.twist_holds (accepts x hx) (accepts y hy) (accepts z hz)
  simp only [write,cube_twist] at h
  have fits : F.Holds (write a (mix x y z)) := h
  rw [point] at fits
  simpa only [read,write,cube_reads] using fits

private theorem row_local {r : Row} (used : r ∈ triangle) :
    ∀ l ∈ r, l.1 < 3 := by
  simp [triangle] at used
  rcases used with rfl | rfl | rfl <;>
    intro l mem <;>
    simp [notBoth,back,atLeast] at mem <;>
    rcases mem with rfl | rfl <;> decide

theorem each_pair_both_span {r s : Row} (rUsed : r ∈ triangle) (sUsed : s ∈ triangle)
    (different : r ≠ s) :
    Spans [] (fun a => CNF.eval a [r,s] = true) ∧
      Spans [] (fun a => ¬ CNF.eval a [r,s] = true) := by
  have locality : ∀ c ∈ ([r,s] : CNF Nat), ∀ l ∈ c, l.1 < 3 := by
    intro c hc
    rcases (show c = r ∨ c = s by simpa using hc) with rfl | rfl
    · exact row_local rUsed
    · exact row_local sUsed
  have tests : spansTest [r,s] true = true ∧ spansTest [r,s] false = true := by
    simp [triangle] at rUsed sUsed
    rcases rUsed with rfl | rfl | rfl <;> rcases sUsed with rfl | rfl | rfl <;>
      first | exact (different rfl).elim | decide +kernel
  refine ⟨spans_of_test locality tests.1,?_⟩
  intro F contains
  apply spans_of_test locality tests.2 F
  intro a on no
  apply contains a on
  rw [no]
  decide

theorem pair_affine_consequences_trivial {r s : Row} (rUsed : r ∈ triangle) (sUsed : s ∈ triangle)
    (different : r ≠ s) {F : Equations}
    (entails : ∀ a : Assignment, CNF.eval a [r,s] = true → F.Holds a) :
    ∀ a : Assignment, F.Holds a :=
  fun a => (each_pair_both_span rUsed sUsed different).1 F (fun x _ yes => entails x yes) a
    (by simp [AffineSystem.Holds])

theorem triangle_gains_affine_information :
    (∀ a : Assignment, triangle.eval a = true → triangleBoard.Holds a) ∧
      ¬ (∀ a : Assignment, triangleBoard.Holds a) := by
  refine ⟨fun a => (triangle_exact a).mpr,fun full => ?_⟩
  have allFalse := full (fun _ => false)
  simp [triangleBoard,AffineSystem.Holds,AffineEquation.Holds] at allFalse

theorem every_order_has_blocked_prefix {cs : CNF Nat} (order : cs.Perm triangle) :
    ¬ PrefixRepresentable (([] : Equations),cs) := by
  intro ready
  have len : cs.length = 3 := order.length_eq
  have nodup : cs.Nodup := order.nodup_iff.mpr (by decide : triangle.Nodup)
  rcases cs with _ | ⟨r,_ | ⟨s,rest⟩⟩
  · simp at len
  · simp at len
  have take : [r,s] <+: r::s::rest := ⟨rest,rfl⟩
  have different : r ≠ s := fun same => (List.nodup_cons.mp nodup).1 (by simp [same])
  obtain ⟨positive,negative⟩ := each_pair_both_span
    (order.mem_iff.mp (by simp)) (order.mem_iff.mp (by simp)) different
  obtain ⟨xs,law⟩ := ready [r,s] take (by simp)
  apply alternating_barrier (H := []) (⟨fun _ => false,by simp [AffineSystem.Holds]⟩)
    xs _ positive negative
  intro a h
  exact (law a).trans (and_iff_right h)

theorem every_order_closure_fixed {cs : CNF Nat} (order : cs.Perm triangle) :
    RankOneClosure.close (([] : Equations),cs) = (([] : Equations),cs) := by
  have fixed : RankOneClosure.step (([] : Equations),cs) = (([] : Equations),cs) := by
    apply (RankOneClosure.no_change_iff _).mpr
    intro c used
    have item := order.mem_iff.mp used
    simp [triangle] at item
    change RankOneClosure.inspect (([] : Equations),c) = none
    rcases item with rfl | rfl | rfl <;> decide +kernel
  unfold RankOneClosure.close
  rw [Function.iterate_fixed fixed]

theorem every_order_frame_empty {cs : CNF Nat} (order : cs.Perm triangle) :
    (MinimumClause.ofCNF cs).1 = ([] : Equations) := by
  change AffineCertificate.extract cs = []
  have none : cs.filter (AffineCertificate.eligible cs) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨used,check⟩ := List.mem_filter.mp hc
    have item := order.mem_iff.mp used
    simp [triangle] at item
    rcases item with rfl | rfl | rfl <;>
      simp [AffineCertificate.eligible,notBoth,back,atLeast] at check
  simp [AffineCertificate.extract,none]

theorem every_order_closed_refuses {cs : CNF Nat} (order : cs.Perm triangle) :
    Closure.decide (MinimumClause.ofCNF cs) = none := by
  have shape : MinimumClause.ofCNF cs = (([] : Equations),cs) :=
    Prod.ext (every_order_frame_empty order) rfl
  rw [shape]
  cases h : Closure.decide (([] : Equations),cs) with
  | none => rfl
  | some b =>
    have path := (Closure.decide_iff (([] : Equations),cs)).mp ⟨b,h⟩
    rw [every_order_closure_fixed order] at path
    exact (every_order_has_blocked_prefix order path).elim

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.OrderBarrier
