import ResidualWidePairIndexedClosure

/-! The precise stopping condition of the singleton closure before portfolio fallback. -/
namespace CanonicalResidual.WidePairSupport.IndexedProbing.Closure

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Reification.Conditioning (inspectBranch)
open Reification.Conditioning.UnitIndex (cache inspectWith inspectWith_exact)
open TwoWideBinaryClosure.Cached (Lit)

set_option maxHeartbeats 1500000

theorem catalogue_mem_lit {f : CNF Nat} {l : Lit} :
    [l] ∈ catalogue f ↔ l.1 ∈ f.vars := by
  simp only [catalogue,List.mem_map,List.cons.injEq,and_true]
  exact ⟨fun ⟨p,used,same⟩ => (GuardImplicationTable.vertices_mem f l).mp (same ▸ used),
    fun named => ⟨l,(GuardImplicationTable.vertices_mem f l).mpr named,rfl⟩⟩

theorem no_singleton_verdict_iff (f : CNF Nat) :
    (hasModel (report f) = false ∧ (pins (report f)).isEmpty = true) ↔
      ∀ l : Lit, l.1 ∈ f.vars → inspectWith (cache f) (f,[l]) = none := by
  have query (r : Report) (used : r ∈ report f) :
      ∃ l : Lit, l.1 ∈ f.vars ∧ r.1 = [l] := by
    obtain ⟨l,_,same⟩ := List.mem_map.mp (report_exact.mp used).1
    exact ⟨l,catalogue_mem_lit.mp (same.symm ▸ (report_exact.mp used).1),same.symm⟩
  constructor
  · rintro ⟨noSat,noPins⟩ l named
    rw [inspectWith_exact]
    cases verdict : inspectBranch (f,[l]) with
    | none => rfl
    | some b =>
      have seen : ([l],some b) ∈ report f := report_exact.mpr ⟨catalogue_mem_lit.mpr named,verdict⟩
      cases b
      · have unit : [l] ∈ units (report f) :=
          List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨seen,rfl⟩,rfl⟩
        have pin : l ∈ pins (report f) := List.mem_map.mpr ⟨_,unit,rfl⟩
        rw [List.isEmpty_iff.mp noPins] at pin
        exact (List.not_mem_nil pin).elim
      · have positive : hasModel (report f) = true := List.any_eq_true.mpr ⟨_,seen,rfl⟩
        simp [noSat] at positive
  · intro silent
    have undecided (r : Report) (used : r ∈ report f) : r.2 = none := by
      obtain ⟨l,named,shape⟩ := query r used
      rw [← (report_exact.mp used).2,shape,← inspectWith_exact]
      exact silent l named
    refine ⟨Bool.eq_false_iff.mpr ?_,List.isEmpty_iff.mpr ?_⟩
    · intro yes
      obtain ⟨r,used,positive⟩ := List.any_eq_true.mp yes
      simp [undecided r used] at positive
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro l used
      obtain ⟨q,qUnit,_⟩ := List.mem_map.mp used
      obtain ⟨r,inFilter,_⟩ := List.mem_map.mp qUnit
      have ⟨seen,negative⟩ := List.mem_filter.mp inFilter
      simp [undecided r seen] at negative

theorem round_stalls_iff (f : CNF Nat) :
    round f = (true,none,f) ↔ Capacity.inspect f = none ∧
      ∀ l : Lit, l.1 ∈ f.vars → inspectWith (cache f) (f,[l]) = none := by
  rw [← no_singleton_verdict_iff]
  cases direct : Capacity.inspect f with
  | some b => simp [round,direct]
  | none =>
    cases positive : hasModel (report f) with
    | true => simp [round,direct,afterScan,scan_exact,positive]
    | false =>
      rw [round,direct,scan_exact,firstPrefix_all positive]
      cases empty : (pins (report f)).isEmpty <;> simp [afterScan,positive,empty]

theorem run_after_halt {f : CNF Nat} {s : State} (first : round f = s) (done : s.1 = true) (i : Nat) :
    run f (i + 1) = s := by
  induction i with
  | zero => simpa [run,start,tick] using first
  | succ i ih =>
    change (tick^[i + 1 + 1]) (start f) = _
    rw [Function.iterate_succ_apply']
    change tick (run f (i + 1)) = _
    simp [ih,tick,done]

theorem finish_stalls_iff (f : CNF Nat) :
    finish f = (true,none,f) ↔ round f = (true,none,f) := by
  refine ⟨?_,fun stalled => run_after_halt stalled rfl f.numVars⟩
  intro final
  rcases round_cases f with ⟨b,solved,_⟩ | stalled | ⟨progress,unitsFound⟩
  · have ends := run_after_halt solved rfl f.numVars
    rw [← finish,final] at ends
    simp at ends
  · exact stalled
  · have monotone (s : State) : (tick s).2.2.numVars ≤ s.2.2.numVars := by
      by_cases done : s.1 = true
      · simp [tick,done]
      · rw [tick,ite_eq_right done]
        rcases round_cases s.2.2 with ⟨_,yes,_⟩ | openCase | ⟨advanced,_⟩
        · simp [yes]
        · simp [openCase]
        · have decrease := round_shrinks (by rw [advanced])
          exact Nat.le_of_lt decrease
    have rank (i : Nat) : (run f (i + 1)).2.2.numVars < f.numVars := by
      induction i with
      | zero =>
        change (round f).2.2.numVars < f.numVars
        apply round_shrinks
        rw [progress]
      | succ i ih =>
        change ((tick^[i + 1 + 1]) (start f)).2.2.numVars < _
        rw [Function.iterate_succ_apply']
        exact (monotone (run f (i + 1))).trans_lt ih
    have decrease := rank f.numVars
    rw [← finish,final] at decrease
    exact (Nat.lt_irrefl _ decrease).elim

end CanonicalResidual.WidePairSupport.IndexedProbing.Closure

