import ResidualConditionalHornRegionalDecision

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 19500
set_option maxHeartbeats 2850000

def WidthThree (f : Rows) : Prop := ∀ r ∈ f,r.length ≤ 3

theorem restrict_width {f : Rows} (width : WidthThree f) (v : Nat) (b : Bool) :
    WidthThree (f.restrict v b) := by
  intro r hit
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hit
  exact (List.length_filter_le ..).trans (width s hs)

theorem restrict_list_width {f : Rows} (width : WidthThree f) (pins : List Lit) :
    WidthThree (f.restrictList pins) := by
  induction pins generalizing f with
  | nil => exact width
  | cons l pins ih =>
    change WidthThree ((f.restrict l.1 l.2).restrictList pins)
    exact ih (restrict_width width l.1 l.2)

private theorem checks_restrict {f : Rows} (width : WidthThree f) (v : Nat) (b : Bool) :
    Orientation.checks (f.restrict v b) ⊆ Orientation.checks f := by
  intro r used
  have live := (live_mem width v b r).mpr used
  obtain ⟨p,kept,rfl⟩ := List.mem_map.mp live
  obtain ⟨s,source,hit⟩ := List.mem_flatMap.mp (List.mem_filter.mp kept).1
  apply List.mem_flatMap.mpr
  refine ⟨s,source,?_⟩
  rw [← emit_checks s (width s source)]
  exact List.mem_map_of_mem hit

theorem renamable_restrict {f : Rows} (width : WidthThree f) (v : Nat) (b : Bool)
    (horn : Orientation.Renamable f) : Orientation.Renamable (f.restrict v b) := by
  obtain ⟨m,horn⟩ := horn
  have base := (Orientation.checks_exact m f).mpr horn
  refine ⟨m,(Orientation.checks_exact ..).mp ((CNF.eval_eq_true_iff ..).mpr ?_)⟩
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp base r (checks_restrict width v b hr)

/-- Adaptive splitting height, with a separately chosen pivot on each side. -/
def Fits : Nat → Rows → Prop
  | 0,f => Orientation.Renamable f
  | d+1,f => Orientation.Renamable f ∨ ∃ v,Fits d (f.restrict v false) ∧ Fits d (f.restrict v true)

theorem fits_raise (d : Nat) {f : Rows} (fit : Fits d f) : Fits (d+1) f := by
  induction d generalizing f with
  | zero => exact .inl fit
  | succ d ih =>
    rcases fit with direct | ⟨v,lo,hi⟩
    · exact .inl direct
    · exact .inr ⟨v,ih lo,ih hi⟩

theorem fits_restrict (d : Nat) {f : Rows} (width : WidthThree f) (v : Nat) (b : Bool)
    (fit : Fits d f) : Fits d (f.restrict v b) := by
  induction d generalizing f with
  | zero => exact renamable_restrict width v b fit
  | succ d ih =>
    rcases fit with direct | ⟨w,lo,hi⟩
    · exact .inl (renamable_restrict width v b direct)
    · by_cases same : w = v
      · subst w
        cases b
        · exact fits_raise d lo
        · exact fits_raise d hi
      · refine .inr ⟨w,?_,?_⟩
        · rw [Probe.restrict_comm f (Ne.symm same)]
          exact ih (restrict_width width w false) lo
        · rw [Probe.restrict_comm f (Ne.symm same)]
          exact ih (restrict_width width w true) hi

theorem fits_restrict_list (d : Nat) {f : Rows} (width : WidthThree f)
    (pins : List Lit) (fit : Fits d f) : Fits d (f.restrictList pins) := by
  induction pins generalizing f with
  | nil => exact fit
  | cons l pins ih =>
    change Fits d ((f.restrict l.1 l.2).restrictList pins)
    exact ih (restrict_width width l.1 l.2) (fits_restrict d width l.1 l.2 fit)

private theorem direct_decides {f : Rows} (horn : Orientation.Renamable f) :
    (decideRegion f).isSome = true := by
  simp [decideRegion,Orientation.decideHorn,(Orientation.solve_checks f).mpr horn]

private theorem root_decides {f : Rows} (width : WidthThree f) (v : Nat)
    (present : v ∈ f.distinctVars) (lo : Fits 1 (f.restrict v false)) (hi : Fits 1 (f.restrict v true)) :
    (decideRegion f).isSome = true := by
  have accepted := TwoPins.search_detects width ⟨v,present,lo,hi⟩
  cases direct : Orientation.decideHorn f <;> simp [decideRegion,direct,accepted]

theorem region_decides_of_fits {f : Rows} (width : WidthThree f) (fit : Fits 2 f) :
    (decideRegion f).isSome = true := by
  rcases fit with horn | ⟨v,lo,hi⟩
  · exact direct_decides horn
  by_cases used : v ∈ f.distinctVars
  · exact root_decides width v used lo hi
  have off : v ∉ f.vars := fun h => used (CNF.mem_distinctVars.mpr h)
  have simpler : Fits 1 f := by
    rw [← CNF.restrict_eq_self_of_notMem_vars (b := false) off]
    exact lo
  rcases simpler with horn | ⟨w,left,right⟩
  · exact direct_decides horn
  by_cases present : w ∈ f.distinctVars
  · exact root_decides width w present (.inl left) (.inl right)
  · apply direct_decides
    have offW : w ∉ f.vars := fun h => present (CNF.mem_distinctVars.mpr h)
    rwa [← CNF.restrict_eq_self_of_notMem_vars (b := false) offW]

theorem all_port_queries_decide {f : Rows} (width : WidthThree f) (fit : Fits 2 f) (pins : List Lit) :
    (decideRegion (f.restrictList pins)).isSome = true :=
  region_decides_of_fits (restrict_list_width width pins) (fits_restrict_list 2 width pins fit)

#print axioms renamable_restrict
#print axioms fits_restrict_list
#print axioms region_decides_of_fits
#print axioms all_port_queries_decide

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts
