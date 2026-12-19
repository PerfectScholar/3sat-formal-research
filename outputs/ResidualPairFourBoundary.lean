import ResidualPairFourBoundaryProfile
import ResidualPairThreeBoundarySweep

namespace CanonicalResidual.PairProjection.FourBoundary

open Cslib.Logic.PL

set_option maxHeartbeats 1800000

def visible (p : Input) (e : Border) : CNF Nat :=
  (outsideRows p).filter fun r => r.all fun l => (names e).contains l.1

theorem visible_of_outside {p : Input} {e : Border} {a : Nat → Bool}
    (ok : (outsideRows p).eval a = true) : (visible p e).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp ok r (List.mem_filter.mp hr).1

abbrev Observed := List (Phase × Bool)

def observe (p : Input) (e : Border) : Observed :=
  (phases.filter fun s => (visible p e).eval (assignment e s)).map
    fun s => (s,OneBoundary.canExtend p (assignment e s))

def tagged (seen : Observed) (value : Bool) : List Phase :=
  (seen.filter fun s => s.2 == value).map Prod.fst

theorem tagged_spec {p : Input} {e : Border} {s : Phase} {b : Bool} :
    s ∈ tagged (observe p e) b ↔
      (visible p e).eval (assignment e s) = true ∧ OneBoundary.canExtend p (assignment e s) = b := by
  constructor
  · intro h
    obtain ⟨item,hitem,rfl⟩ := List.mem_map.mp h
    obtain ⟨inside,hit⟩ := List.mem_filter.mp hitem
    obtain ⟨s,live,rfl⟩ := List.mem_map.mp inside
    exact ⟨(List.mem_filter.mp live).2,beq_iff_eq.mp hit⟩
  · rintro ⟨live,phase⟩
    have read : (s,OneBoundary.canExtend p (assignment e s)) ∈ observe p e :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_phases s,live⟩)
    have kept : (s,OneBoundary.canExtend p (assignment e s)) ∈
        (observe p e).filter (fun item => item.2 == b) :=
      List.mem_filter.mpr ⟨read,by simp [phase]⟩
    exact List.mem_map_of_mem (f := Prod.fst) kept

def tryFour (p : Input) (e : Border) : Option (CNF Nat) :=
  let seen := observe p e
  compile e (tagged seen true) (tagged seen false)

private theorem agrees_on_names {e : Border} (distinct : (names e).Nodup) (a : Nat → Bool) :
    ∀ v ∈ names e, assignment e (phaseOf e a) v = a v := by
  intro v hv
  rw [names_axes] at hv
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  rw [assignment_coordinate distinct,coordinate_phaseOf]

theorem tagged_eval {p : Input} {e : Border} (shape : OneBoundary.boundary p = names e)
    (a : Nat → Bool) (b : Bool) :
    phaseOf e a ∈ tagged (observe p e) b ↔
      (visible p e).eval a = true ∧ OneBoundary.canExtend p a = b := by
  have distinct : (names e).Nodup := shape ▸ (show (OneBoundary.boundary p).Nodup from
    (CNF.nodup_distinctVars (localRows p)).filter _)
  have agree := agrees_on_names distinct a
  have coreSame : (visible p e).eval (assignment e (phaseOf e a)) = (visible p e).eval a := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨r,hr,t,hl⟩ := CNF.mem_vars.mp hv
    apply agree
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp hr).2 (v,t) hl)
  have innerSame := OneBoundary.canExtend_agrees p (by simpa [shape] using agree)
  rw [tagged_spec,coreSame,innerSame]

theorem tryFour_exact {p : Input} {e : Border} {out : CNF Nat}
    (shape : OneBoundary.boundary p = names e) (found : tryFour p e = some out)
    {a : Nat → Bool} (live : (visible p e).eval a = true) :
    out.eval a = OneBoundary.canExtend p a := by
  have sound := compile_good_and_bad found a
  cases h : OneBoundary.canExtend p a
  · exact sound.2 ((tagged_eval shape a false).mpr ⟨live,h⟩)
  · exact sound.1 ((tagged_eval shape a true).mpr ⟨live,h⟩)

theorem tryFour_decline {p : Input} {e : Border} (shape : OneBoundary.boundary p = names e)
    (declined : tryFour p e = none) :
    ¬ ∃ out : CNF Nat, (∀ r ∈ out,r.length ≤ 3) ∧
      ∀ a, (visible p e).eval a = true → out.eval a = OneBoundary.canExtend p a := by
  have different : (names e).Nodup := shape ▸ (show (OneBoundary.boundary p).Nodup from
    (CNF.nodup_distinctVars (localRows p)).filter _)
  have disjoint : ∀ s ∈ tagged (observe p e) false,s ∉ tagged (observe p e) true := by
    intro s bad good
    have no := (tagged_spec.mp bad).2
    have yes := (tagged_spec.mp good).2
    simp [no] at yes
  obtain ⟨s,bad,adjacent⟩ := decline_has_witness disjoint declined
  rintro ⟨out,width,exactProof⟩
  have kept (a : Nat → Bool) (h : phaseOf e a ∈ tagged (observe p e) true) : out.eval a = true := by
    obtain ⟨live,yes⟩ := (tagged_eval shape a true).mp h
    exact (exactProof a live).trans yes
  exact obstruction different bad adjacent width kept (fun a h => by
    obtain ⟨live,no⟩ := (tagged_eval shape a false).mp h
    exact (exactProof a live).trans no)

def summaryOn (p : Input) (outer : List Nat) : Option (CNF Nat) :=
  match outer with
  | [u,v,w,x] => tryFour p (u,v,w,x)
  | _ => ThreeBoundary.summaryOn p outer

def summary (p : Input) : Option (CNF Nat) := summaryOn p (OneBoundary.boundary p)

theorem summary_shape {p : Input} {out : CNF Nat} (h : summary p = some out) :
    ThreeBoundary.summary p = some out ∨
    ∃ e : Border,OneBoundary.boundary p = names e ∧ tryFour p e = some out := by
  rcases hb : OneBoundary.boundary p with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,_ | ⟨y,rest⟩⟩⟩⟩⟩
  · exact .inl (by simpa [summary,summaryOn,ThreeBoundary.summary,hb] using h)
  · exact .inl (by simpa [summary,summaryOn,ThreeBoundary.summary,hb] using h)
  · exact .inl (by simpa [summary,summaryOn,ThreeBoundary.summary,hb] using h)
  · exact .inl (by simpa [summary,summaryOn,ThreeBoundary.summary,hb] using h)
  · exact .inr ⟨(u,v,w,x),rfl,(by simpa [summary,summaryOn,hb] using h)⟩
  · simp [summary,summaryOn,ThreeBoundary.summaryOn,TwoBoundary.summaryOn,OneBoundary.summaryOn,hb] at h

theorem summary_exists (p : Input) (few : (OneBoundary.boundary p).length ≤ 3) :
    ∃ out,summary p = some out := by
  obtain ⟨out,found⟩ := ThreeBoundary.summary_exists p few
  refine ⟨out,?_⟩
  rcases hb : OneBoundary.boundary p with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,rest⟩⟩⟩⟩
  · simpa [summary,summaryOn,ThreeBoundary.summary,hb] using found
  · simpa [summary,summaryOn,ThreeBoundary.summary,hb] using found
  · simpa [summary,summaryOn,ThreeBoundary.summary,hb] using found
  · simpa [summary,summaryOn,ThreeBoundary.summary,hb] using found
  · simp [hb] at few
    omega

theorem summary_row_width {p : Input} {out : CNF Nat} {c : Clause Nat}
    (hit : summary p = some out) (hc : c ∈ out) : c.length ≤ 3 := by
  rcases summary_shape hit with old | ⟨e,_,found⟩
  · exact ThreeBoundary.summary_row_width old hc
  · exact ((compile_shape found).2 c hc).1.le

theorem summary_names {p : Input} {out : CNF Nat} (hit : summary p = some out) :
    out.vars ⊆ OneBoundary.boundary p := by
  rcases summary_shape hit with old | ⟨e,shape,found⟩
  · exact ThreeBoundary.summary_names old
  · intro v hv
    obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp hv
    rw [shape]
    exact ((compile_shape found).2 c hc).2 (v,b) hb

theorem summary_eval {p : Input} {out : CNF Nat} (hit : summary p = some out) {a : Nat → Bool}
    (outside : (outsideRows p).eval a = true) : out.eval a = OneBoundary.canExtend p a := by
  rcases summary_shape hit with old | ⟨_,shape,found⟩
  · exact ThreeBoundary.summary_eval old a
  · exact tryFour_exact shape found (visible_of_outside outside)

def contract (p : Input) : Option (CNF Nat) :=
  (summary p).map (fun out => outsideRows p ++ out)

theorem contract_projection {p : Input} {out : CNF Nat} (found : contract p = some out)
    (a : Nat → Bool) : out.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨reduced,checked,rfl⟩ := Option.map_eq_some_iff.mp found
  rw [← project_exact,project,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true]
  exact and_congr_right (fun h => by rw [summary_eval checked h,OneBoundary.canExtend_exact])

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



end CanonicalResidual.PairProjection.FourBoundary
