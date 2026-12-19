import ResidualAffineCoverProjectedTriangleGeometry

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)

set_option maxRecDepth 14000
set_option maxHeartbeats 2100000

private theorem phase_source {p : BoundedPivot.Input} {b : Bool} {r : Clause Nat} (used : r ∈ BoundedPivot.phase p b) :
    ∃ c ∈ p.1, (p.2,!b) ∈ c ∧ (p.2,b) ∉ c ∧ support r = (support c).erase p.2 := by
  obtain ⟨c,touched,opp,rfl⟩ := CNF.mem_restrict.mp used
  obtain ⟨original,hit⟩ := List.mem_filter.mp touched
  have active := (SinglePairPivot.touches_iff p.2 c).mp hit
  have stays : (p.2,!b) ∈ c := by cases b <;> simp_all
  refine ⟨c,original,stays,opp,?_⟩
  ext v
  simp only [Finset.mem_erase,support_mem,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,t⟩,⟨seen,apart⟩,rfl⟩
    refine ⟨?_,⟨(u,t),seen,rfl⟩⟩
    intro same
    change u = p.2 at same
    subst u
    cases b <;> cases t <;> simp_all
  · rintro ⟨apart,⟨l,seen,rfl⟩⟩
    refine ⟨l,⟨seen,?_⟩,rfl⟩
    intro same
    exact apart (congrArg Prod.fst same)

private theorem summary_sources {p : BoundedPivot.Input} {r : Clause Nat}
    (ready : eligible p = true) (one : BoundedPivot.summary p = [r]) :
    ∃ c ∈ p.1, ∃ d ∈ p.1, c ≠ d ∧ p.2 ∈ support c ∩ support d ∧ support r = boundary c d p.2 := by
  have count := BoundedPivot.summary_length p
  rw [one,List.length_singleton] at count
  have small := (SinglePairPivot.eligible_iff p).mp (eligible_small ready)
  have low := small false
  have high := small true
  have lowPos : (BoundedPivot.phase p false).length ≠ 0 := by
    intro none
    rw [none,Nat.zero_mul] at count
    exact Nat.one_ne_zero count
  have highPos : (BoundedPivot.phase p true).length ≠ 0 := by
    intro none
    rw [none,Nat.mul_zero] at count
    exact Nat.one_ne_zero count
  have nFalse : (BoundedPivot.phase p false).length = 1 := by omega
  have nTrue : (BoundedPivot.phase p true).length = 1 := by omega
  obtain ⟨a,fa⟩ := List.length_eq_one_iff.mp nFalse
  obtain ⟨b,fb⟩ := List.length_eq_one_iff.mp nTrue
  have shape : BoundedPivot.summary p = [(a ++ b).dedup] := by
    simp [BoundedPivot.summary,fa,fb,PairProjection.disjoin,CrossingProjection.resolve]
  have same : r = (a ++ b).dedup := List.cons.inj (one.symm.trans shape) |>.1
  obtain ⟨c,hc,yes,no,viewA⟩ := phase_source (show a ∈ BoundedPivot.phase p false by simp [fa])
  obtain ⟨d,hd,yesD,noD,viewB⟩ := phase_source (show b ∈ BoundedPivot.phase p true by simp [fb])
  have apart : c ≠ d := fun eq => no (eq.symm ▸ yesD)
  have shared : p.2 ∈ support c ∩ support d :=
    Finset.mem_inter.mpr ⟨support_mem.mpr ⟨_,yes,rfl⟩,support_mem.mpr ⟨_,yesD,rfl⟩⟩
  have union : support ((a ++ b).dedup) = support a ∪ support b := by
    ext v
    simp only [support_mem,List.mem_dedup,List.mem_append,Finset.mem_union]
    constructor
    · rintro ⟨l,inA | inB,eq⟩
      · exact Or.inl ⟨l,inA,eq⟩
      · exact Or.inr ⟨l,inB,eq⟩
    · rintro (⟨l,yes,eq⟩ | ⟨l,yes,eq⟩)
      · exact ⟨l,Or.inl yes,eq⟩
      · exact ⟨l,Or.inr yes,eq⟩
  refine ⟨c,hc,d,hd,apart,shared,?_⟩
  rw [same,union,viewA,viewB]
  ext v
  simp only [Finset.mem_union,Finset.mem_erase,boundary]
  tauto

theorem projected_parents_are_original {f g : CNF Nat} (linear : HornPair.LinearThree f) (quiet : NoTriangle f)
    (trace : Traced f g) {v : Nat} {r : Clause Nat} (ok : eligible (g,v) = true)
    (one : BoundedPivot.summary (g,v) = [r]) :
    ∃ c ∈ g, ∃ d ∈ g, c ≠ d ∧ c.length = 3 ∧ d.length = 3 ∧
      v ∈ support c ∩ support d ∧ support r = boundary c d v := by
  obtain ⟨c,hc,d,hd,apart,shared,view⟩ := summary_sources ok one
  obtain ⟨row,eq,four⟩ := summary_four ok
  have exactly : r = row := List.cons.inj (one.symm.trans eq) |>.1
  have arC := (trace.origin c hc).arity linear
  have arD := (trace.origin d hd).arity linear
  obtain ⟨maxTwo,mixed⟩ := trace.overlap linear quiet hc hd apart
  have union := Finset.card_union_add_card_inter (support c) (support d)
  have point : v ∈ support c ∪ support d := Finset.mem_union_left _ (Finset.mem_inter.mp shared).1
  have enough : (support c ∪ support d).card ≤ 5 := by
    have cap := card_le_length r
    rw [view,boundary,Finset.card_erase_of_mem point,exactly,four] at cap
    omega
  rw [arC.2,arD.2] at union
  have bothThree : c.length = 3 ∧ d.length = 3 := by
    rcases arC.1 with c3 | c4 <;> rcases arD.1 with d3 | d4
    · exact ⟨c3,d3⟩
    · have smaller := mixed (Or.inl c3)
      omega
    · have smaller := mixed (Or.inr d3)
      omega
    · omega
  exact ⟨c,hc,d,hd,apart,bothThree.1,bothThree.2,shared,view⟩

theorem trace_after_reduce {f g : CNF Nat} (linear : HornPair.LinearThree f) (quiet : NoTriangle f)
    (trace : Traced f g) : Nonempty (Traced f (reduce g)) := by
  classical
  cases found : pick g with
  | none => simpa only [reduce,found,Option.elim_none] using (show Nonempty (Traced f g) from ⟨trace⟩)
  | some v =>
    have ok := (picked found).1
    obtain ⟨r,only,four⟩ := summary_four ok
    obtain ⟨c,hc,d,hd,apart,cThree,dThree,pivot,view⟩ := projected_parents_are_original linear quiet trace ok only
    obtain ⟨origC,parentsC⟩ := (trace.origin c hc).original_of_three cThree
    obtain ⟨origD,parentsD⟩ := (trace.origin d hd).original_of_three dThree
    let originR : Origin f r := .merged origC origD apart pivot view four
    have layout : reduce g = BoundedPivot.outsideRows (g,v) ++ [r] := by
      simp [reduce,found,BoundedPivot.output,only]
    have survivors (x : Clause Nat) (used : x ∈ reduce g) (ne : x ≠ r) :
        x ∈ g ∧ x ≠ c ∧ x ≠ d := by
      have outside : x ∈ BoundedPivot.outsideRows (g,v) := by
        rcases List.mem_append.mp (layout ▸ used) with old | added
        · exact old
        · exact (ne (List.mem_singleton.mp added)).elim
      have orig : x ∈ g := (List.mem_filter.mp outside).1
      have no : v ∉ support x := by
        intro bad
        obtain ⟨⟨w,b⟩,seen,same⟩ := support_mem.mp bad
        change w = v at same
        subst w
        exact BoundedPivot.outside_notMem (g,v) (CNF.mem_vars.mpr ⟨x,outside,b,seen⟩)
      exact ⟨orig,fun h => no (h.symm ▸ (Finset.mem_inter.mp pivot).1),
        fun h => no (h.symm ▸ (Finset.mem_inter.mp pivot).2)⟩
    let attach (x : Clause Nat) (used : x ∈ reduce g) : Origin f x :=
      if tie : x = r then tie.symm ▸ originR else trace.origin x (survivors x used tie).1
    have separates (x : Clause Nat) (used : x ∈ reduce g) (ne : x ≠ r) :
        Disjoint originR.parents (trace.origin x (survivors x used ne).1).parents := by
      let hx := survivors x used ne
      have left := trace.isolated c hc x hx.1 hx.2.1.symm
      have right := trace.isolated d hd x hx.1 hx.2.2.symm
      rw [parentsC] at left
      rw [parentsD] at right
      apply Finset.disjoint_left.mpr
      intro u added other
      change u ∈ ({c,d} : Finset (Clause Nat)) at added
      simp only [Finset.mem_insert,Finset.mem_singleton] at added
      rcases added with rfl | rfl
      · exact Finset.disjoint_left.mp left (by simp) other
      · exact Finset.disjoint_left.mp right (by simp) other
    refine ⟨⟨attach,?_⟩⟩
    intro x hx y hy different
    by_cases atX : x = r
    · subst x
      have away : y ≠ r := different.symm
      simpa only [attach,dite_eq_left rfl,dite_eq_right away] using separates y hy away
    · by_cases atY : y = r
      · subst y
        simpa only [attach,dite_eq_left rfl,dite_eq_right atX] using (separates x hx atX).symm
      · simpa only [attach,dite_eq_right atX,dite_eq_right atY] using
          trace.isolated x (survivors x hx atX).1 y (survivors y hy atY).1 different

theorem prepare_traced {f : CNF Nat} (linear : HornPair.LinearThree f) (quiet : NoTriangle f) :
    Nonempty (Traced f (prepare f)) := by
  have all (n : Nat) : Nonempty (Traced f (reduce^[n] f)) := by
    induction n with
    | zero => exact original_traced f
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨trace⟩ := ih
      exact trace_after_reduce linear quiet trace
  exact all f.length

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier

