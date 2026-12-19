import ResidualPairThreeBoundaryProfile
import ResidualPairTwoBoundarySweep

namespace CanonicalResidual.PairProjection.ThreeBoundary

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.RelativeBorder
  (Border Phase Distinct names phases mem_phases phaseOf patch patch_self phase_patch)

set_option maxHeartbeats 1500000

def positive (p : Input) (e : Border) : List Phase :=
  phases.filter fun s => OneBoundary.canExtend p (assignment e s)

theorem mem_positive {p : Input} {e : Border} {s : Phase} :
    s ∈ positive p e ↔ OneBoundary.canExtend p (assignment e s) = true := by
  simp [positive,mem_phases]

theorem boundary_distinct {p : Input} {e : Border} (shape : OneBoundary.boundary p = names e) : Distinct e := by
  have hd : (OneBoundary.boundary p).Nodup := (CNF.nodup_distinctVars (localRows p)).filter _
  rw [shape] at hd
  simpa [names,Distinct,and_assoc] using hd

theorem compile_projection {p : Input} {e : Border} (shape : OneBoundary.boundary p = names e)
    (a : Nat → Bool) : (compile e (positive p e)).eval a = OneBoundary.canExtend p a := by
  have agreement : OneBoundary.canExtend p (assignment e (phaseOf e a)) = OneBoundary.canExtend p a := by
    apply OneBoundary.canExtend_agrees p
    intro v hv
    simp only [shape,names,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases boundary_distinct shape with ⟨xy,xz,yz⟩
    rcases hv with rfl | rfl | rfl <;>
      simp [assignment,patch,phaseOf,Function.update_of_ne xy.symm,
        Function.update_of_ne xz.symm,Function.update_of_ne yz.symm]
  rw [Bool.eq_iff_iff,compile_eval,mem_positive,agreement]

def summaryOn (p : Input) (outer : List Nat) : Option (CNF Nat) :=
  match outer with
  | [u,v,w] => some (compile (u,v,w) (positive p (u,v,w)))
  | _ => TwoBoundary.summaryOn p outer

def summary (p : Input) : Option (CNF Nat) := summaryOn p (OneBoundary.boundary p)

theorem summary_exists (p : Input) (few : (OneBoundary.boundary p).length ≤ 3) :
    ∃ out,summary p = some out := by
  rcases h : OneBoundary.boundary p with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,rest⟩⟩⟩⟩
  · simpa [summary,summaryOn,TwoBoundary.summary,h] using
      (TwoBoundary.summary_exists p (by simp [h]))
  · simpa [summary,summaryOn,TwoBoundary.summary,h] using
      (TwoBoundary.summary_exists p (by simp [h]))
  · simpa [summary,summaryOn,TwoBoundary.summary,h] using
      (TwoBoundary.summary_exists p (by simp [h]))
  · exact ⟨compile (u,v,w) (positive p (u,v,w)),by simp [summary,summaryOn,h]⟩
  · simp [h] at few
    omega

theorem summary_shape {p : Input} {out : CNF Nat} (h : summary p = some out) :
    TwoBoundary.summary p = some out ∨
    ∃ e : Border,OneBoundary.boundary p = names e ∧ out = compile e (positive p e) := by
  rcases hb : OneBoundary.boundary p with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,rest⟩⟩⟩⟩
  · exact .inl (by simpa [summary,summaryOn,TwoBoundary.summary,hb] using h)
  · exact .inl (by simpa [summary,summaryOn,TwoBoundary.summary,hb] using h)
  · exact .inl (by simpa [summary,summaryOn,TwoBoundary.summary,hb] using h)
  · exact .inr ⟨(u,v,w),rfl,(by simpa [summary,summaryOn,hb] using h.symm)⟩
  · simp [summary,summaryOn,TwoBoundary.summaryOn,OneBoundary.summaryOn,hb] at h

theorem summary_eval {p : Input} {out : CNF Nat} (hit : summary p = some out) (a : Nat → Bool) :
    out.eval a = OneBoundary.canExtend p a := by
  rcases summary_shape hit with h | ⟨_,shape,rfl⟩
  · exact TwoBoundary.summary_eval h a
  · exact compile_projection shape a

theorem summary_row_width {p : Input} {out : CNF Nat} {c : Clause Nat}
    (hit : summary p = some out) (hc : c ∈ out) : c.length ≤ 3 := by
  rcases summary_shape hit with old | ⟨_,_,rfl⟩
  · exact (TwoBoundary.summary_row_width old hc).trans (by decide)
  · exact (compile_shape hc).1

theorem summary_names {p : Input} {out : CNF Nat} (hit : summary p = some out) :
    out.vars ⊆ OneBoundary.boundary p := by
  rcases summary_shape hit with old | ⟨_,shape,rfl⟩
  · exact TwoBoundary.summary_names old
  · intro v hv
    obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp hv
    rw [shape]
    exact (compile_shape hc).2 (v,b) hb

def contract (p : Input) : Option (CNF Nat) :=
  (summary p).map (fun out => outsideRows p ++ out)

theorem contract_projection {p : Input} {out : CNF Nat} (found : contract p = some out)
    (a : Nat → Bool) : out.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨reduced,checked,rfl⟩ := Option.map_eq_some_iff.mp found
  rw [CNF.eval_append,Bool.and_eq_true,summary_eval checked,OneBoundary.canExtend_exact,
    ← Bool.and_eq_true,← CNF.eval_append]
  exact project_exact p a

theorem contract_sat {p : Input} {out : CNF Nat} (found : contract p = some out) :
    out.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,good⟩ := (contract_projection found a).mp yes
    exact ⟨b,good⟩
  · rintro ⟨b,good⟩
    exact ⟨b,(contract_projection found b).mpr ⟨b,fun _ _ _ => rfl,good⟩⟩

theorem contract_scope {p : Input} {out : CNF Nat} (found : contract p = some out) :
    ∀ v ∈ out.vars,v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨tableRows,checked,rfl⟩ := Option.map_eq_some_iff.mp found
  intro v used
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hc with ho | hn
  · obtain ⟨old,h⟩ := List.mem_filter.mp ho
    refine ⟨CNF.mem_vars.mpr ⟨c,old,b,hb⟩,?_⟩
    have avoid : touches p.2 c = false := by cases ht : touches p.2 c <;> simp_all
    have each := List.any_eq_false.mp avoid (v,b) hb
    simpa [Bool.or_eq_false_iff] using each
  · obtain ⟨hv,first,second⟩ := OneBoundary.mem_boundary.mp
      (summary_names checked (CNF.mem_vars.mpr ⟨c,hn,b,hb⟩))
    obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp hv
    exact ⟨CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,s,hs⟩,first,second⟩

theorem contract_width {p : Input} {out : CNF Nat} (found : contract p = some out)
    (width : ∀ c ∈ p.1,c.length ≤ 3) : ∀ c ∈ out,c.length ≤ 3 := by
  obtain ⟨tableRows,checked,rfl⟩ := Option.map_eq_some_iff.mp found
  intro c hc
  rcases List.mem_append.mp hc with old | new
  · exact width c (List.mem_filter.mp old).1
  · exact summary_row_width checked new


end CanonicalResidual.PairProjection.ThreeBoundary
