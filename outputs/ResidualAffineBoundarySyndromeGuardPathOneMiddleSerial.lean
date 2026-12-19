import ResidualAffineBoundarySyndromeGuardPathOneMiddleRun

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle.Serial

open Cslib.Logic.PL
open Cofactor (Assignment)
open Propagation (Feasible enabled)
open BypassPairs (retained)
open Factors (Between)
open BypassRegions (inner_exact internal)
open BypassPairs (retained_spec)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire Arc ReachEnd Respects on active active_mem reach_iff_no_model reachable_reads)

set_option maxHeartbeats 900000
set_option maxRecDepth 4400

def left (r : Clause Nat) (i : Nat) : Wire := (r[0]?,(0,2*i+2))

def middle (r : Clause Nat) (i : Nat) : Wire := (r[1]?,(2*i+2,2*i+3))

def right (r : Clause Nat) (i : Nat) : Wire := (r[2]?,(2*i+3,1))

def arm (r : Clause Nat) (i : Nat) : List Wire := [left r i,middle r i,right r i]

def compile (f : CNF Nat) : List Wire := f.zipIdx.flatMap fun p => arm p.1 p.2

theorem compile_size (f : CNF Nat) : (compile f).length = 3*f.length := by
  simp [compile,List.length_flatMap,arm,Nat.mul_comm]

private theorem every_wire {f : CNF Nat} {w : Wire} (used : w ∈ compile f) :
    ∃ r i, f[i]? = some r ∧ (w = left r i ∨ w = middle r i ∨ w = right r i) := by
  obtain ⟨⟨r,i⟩,listed,bound⟩ := List.mem_flatMap.mp used
  exact ⟨r,i,List.mk_mem_zipIdx_iff_getElem?.mp listed,by simpa [arm] using bound⟩

private theorem atIndex {f : CNF Nat} {r : Clause Nat} {i : Nat} {w : Wire}
    (located : f[i]? = some r) (belongs : w ∈ arm r i) : w ∈ compile f :=
  List.mem_flatMap.mpr ⟨(r,i),List.mk_mem_zipIdx_iff_getElem?.mpr located,belongs⟩

private theorem labels {r : Clause Nat} (small : r.length ≤ 3) (i : Nat) :
    clauseTriple (left r i) (middle r i) (right r i) = r := by
  rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp at small; omega

theorem compile_exact {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3) (a : Assignment) :
    Feasible (compile f) a ↔ f.eval a = true := by
  constructor
  · intro safe
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,entry⟩ := List.mem_iff_getElem?.mp hr
    rw [← labels (small r hr) i]
    apply (tripleExact ..).mpr
    rintro ⟨first,second,last⟩
    have x : Arc (active (compile f) (enabled a)) 0 (2*i+2) :=
      active_mem.mpr ⟨left r i,atIndex entry List.mem_cons_self,first,rfl⟩
    have y : Arc (active (compile f) (enabled a)) (2*i+2) (2*i+3) :=
      active_mem.mpr ⟨middle r i,atIndex entry (List.mem_cons_of_mem _ List.mem_cons_self),second,rfl⟩
    have z : Arc (active (compile f) (enabled a)) (2*i+3) 1 :=
      active_mem.mpr ⟨right r i,atIndex entry (by simp [arm]),last,rfl⟩
    exact safe (((Relation.ReflTransGen.single x).tail y).tail z)
  · intro model path
    let sep (v : Nat) :=
      if v = 0 then true else if v = 1 then false else
        let r := (f[(v-2)/2]?).getD []
        if v % 2 = 0 then on (enabled a) r[0]?
        else on (enabled a) r[0]? && on (enabled a) r[1]?
    have sepStart : sep 0 = true := rfl
    have sepEnd : sep 1 = false := rfl
    have sepL {i : Nat} {r : Clause Nat} (h : f[i]? = some r) :
        sep (2*i+2) = on (enabled a) (left r i).1 := by
      have parity : (2*i+2)%2 = 0 := by omega
      simp [sep,parity,h,left]
    have sepR {i : Nat} {r : Clause Nat} (h : f[i]? = some r) :
        sep (2*i+3) = (on (enabled a) (left r i).1 && on (enabled a) (middle r i).1) := by
      have idx : (2*i+1)/2 = i := by omega
      simp [sep,idx,h,left,middle]
    refine (reach_iff_no_model _).mp path ⟨sep,sepStart,sepEnd,?_⟩
    intro e he source
    obtain ⟨w,used,opens,rfl⟩ := active_mem.mp he
    obtain ⟨r,i,entry,rfl | rfl | rfl⟩ := every_wire used
    · exact (sepL entry).trans opens
    · have first : on (enabled a) (left r i).1 = true := (sepL entry).symm.trans source
      exact (sepR entry).trans (Bool.and_eq_true_iff.mpr ⟨first,opens⟩)
    · have before := Bool.and_eq_true_iff.mp ((sepR entry).symm.trans source)
      have listed : r ∈ f := List.mem_iff_getElem?.mpr ⟨i,entry⟩
      have penalty := (CNF.eval_eq_true_iff ..).mp model r listed
      rw [← labels (small r listed) i] at penalty
      exact ((tripleExact ..).mp penalty ⟨before.1,before.2,opens⟩).elim

theorem compile_sat {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3) :
    (∃ a : Assignment, Feasible (compile f) a) ↔ f.Satisfiable :=
  exists_congr (compile_exact small)

private theorem only_middle {f : CNF Nat} {w : Wire} (hw : w ∈ compile f) (inside : internal w = true) :
    ∃ r i, w = middle r i := by
  obtain ⟨r,i,_,rfl | rfl | rfl⟩ := every_wire hw
  · simp [internal,BypassRegions.inner,left] at inside
  · exact ⟨r,i,rfl⟩
  · simp [internal,BypassRegions.inner,right] at inside

theorem compile_marked_empty (f : CNF Nat) : marked (compile f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨w,hw,_,z,hz,walk⟩ := marked_spec.mp hv
  obtain ⟨r,i,rfl⟩ := only_middle (guardedInside_spec.mp hw).1 (guardedInside_spec.mp hw).2.1
  obtain ⟨s,j,rfl⟩ := only_middle (guardedInside_spec.mp hz).1 (guardedInside_spec.mp hz).2.1
  let odd (p : Nat) := decide (p%2=1)
  have source : odd (2*i+3) = true := decide_eq_true (by omega)
  have target : odd (2*j+2) = false := by simp [odd]
  have respect : Respects (bareInside (compile f)) odd := by
    intro e used start
    obtain ⟨u,hu,inMiddle,_,rfl⟩ := bareInside_spec.mp used
    obtain ⟨t,k,rfl⟩ := only_middle hu inMiddle
    change decide ((2*k+3)%2=1) = true
    exact decide_eq_true (by omega)
  exact Bool.noConfusion ((reachable_reads respect walk source).symm.trans target)

theorem compile_retained_empty (f : CNF Nat) : (strip (compile f)).2 = [] := by
  change retained (compile f) (ports (compile f)) = []
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w kept
  obtain ⟨used,fromLeft,toRight⟩ := retained_spec.mp kept
  obtain ⟨src,dst⟩ := Factors.vertices_wire used
  have remove {v : Nat} (h : v ∈ Factors.vertices (compile f)) (high : 2 ≤ v) : v ∈ ports (compile f) := by
    refine ports_spec.mpr ⟨h,(BypassRegions.inner_exact _).mpr ⟨by omega,by omega⟩,?_⟩
    rw [compile_marked_empty]
    simp
  obtain ⟨r,i,_,rfl | rfl | rfl⟩ := every_wire used
  · exact toRight (remove dst (show 2 ≤ 2*i+2 by omega))
  · exact fromLeft (remove src (show 2 ≤ 2*i+2 by omega))
  · exact fromLeft (remove src (show 2 ≤ 2*i+3 by omega))

theorem compiled_formula_exact {f : CNF Nat} (short : ∀ r ∈ f, r.length ≤ 3) (a : Assignment) :
    (strip (compile f)).1.eval a = true ↔ f.eval a = true := by
  have h := strip_exact (compile f) a
  rw [compile_retained_empty] at h
  have empty : Feasible [] a := by
    intro p
    exact (reach_iff_no_model _).mp p ⟨fun v => v == 0,rfl,rfl,by simp [Respects,active]⟩
  exact ((h.trans (and_iff_left empty)).symm.trans (compile_exact short a))

end CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle.Serial
