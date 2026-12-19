import ResidualColourNeighbourhoodBoundaryNAEThreeBoundaryRun
import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarky

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local)
open PhaseJoin.Cofactor
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources)
open TwoTerminal (mem_outside)
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (discover_mem seed_hit)
open CanonicalResidual.NAE.LowOccurrence.PrefixAutarky (mix_congr)

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

private theorem local_in_union {q : Query} {s : Names} (chosen : s ∈ selected q) {r : Row}
    (used : r ∈ localRows q.1 s) : r ∈ localRows q.1 (selected q).flatten := by
  obtain ⟨found,l,hit,touch⟩ := mem_local.mp used
  exact mem_local.mpr ⟨found,l,hit,List.mem_flatten.mpr ⟨s,chosen,touch⟩⟩

private theorem local_from_union {q : Query} {r : Row}
    (used : r ∈ localRows q.1 (selected q).flatten) : ∃ s ∈ selected q, r ∈ localRows q.1 s := by
  obtain ⟨found,l,hit,touch⟩ := mem_local.mp used
  obtain ⟨s,chosen,inside⟩ := List.mem_flatten.mp touch
  exact ⟨s,chosen,mem_local.mpr ⟨found,l,hit,inside⟩⟩

private theorem removed_nonempty {q : Query} (hasArms : selected q ≠ []) :
    localRows q.1 (selected q).flatten ≠ [] := by
  obtain ⟨s,chosen⟩ := List.exists_mem_of_ne_nil _ hasArms
  obtain ⟨v,active,rfl⟩ := Blocks.block_cases (discover_mem.mp (selection_fits chosen).1)
  have live := CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1
  obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp live
  have chosenRow := local_in_union chosen (mem_local.mpr ⟨used,(v,b),hit,seed_hit active⟩)
  exact fun empty => List.not_mem_nil (empty ▸ chosenRow)

private theorem mix_extends {r : Row} {s : Names} {old : Nat → Bool} (model : Mix old r)
    (touch : ∃ l ∈ r,l.1 ∈ s) (ref : Nat → Bool) :
    ∃ a : Nat → Bool, (∀ v ∉ s, a v = ref v) ∧ Mix a r := by
  classical
  by_cases crosses : ∃ l ∈ r,l.1 ∉ s
  · obtain ⟨⟨u,b⟩,li,inside⟩ := touch
    obtain ⟨⟨v,c⟩,lo,outside⟩ := crosses
    have distinct : v ≠ u := fun eq => outside (eq ▸ inside)
    let a (x : Nat) := if x = u then (if ref v = c then !b else b) else ref x
    refine ⟨a,fun x off => ite_eq_right (fun (eq : x = u) => off (eq.symm ▸ inside)),?_⟩
    by_cases held : ref v = c
    · refine ⟨(Clause.eval_eq_true_iff ..).mpr ⟨(v,c),lo,?_⟩,
        (Clause.eval_eq_true_iff ..).mpr ⟨(u,b),li,?_⟩⟩
      · simp [a,distinct,held]
      · simp [a,held]
    · have opp : (!(ref v)) = c := by cases hv : ref v <;> cases c <;> simp_all
      refine ⟨(Clause.eval_eq_true_iff ..).mpr ⟨(u,b),li,?_⟩,
        (Clause.eval_eq_true_iff ..).mpr ⟨(v,c),lo,?_⟩⟩
      · simp [a,held]
      · change (!(a v)) = c
        simpa only [a,distinct,ite_false] using opp
  · let a (v : Nat) := if v ∈ s then old v else ref v
    refine ⟨a,fun _ h => ite_eq_right h,(mix_congr (a := old) (b := a) (fun l hit => ?_)).mp model⟩
    have inside : l.1 ∈ s := by by_contra off; exact crosses ⟨l,hit,off⟩
    simp [a,inside]

private theorem phase_reference {q : Query} (sorted : ordered q.2 = true) (b : Bits) :
    ∃ ref : Nat → Bool, phase q.2 ref = b := by
  have h : q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by simpa [ordered] using sorted
  have yx : q.2.2.1 ≠ q.2.1 := Nat.ne_of_gt h.1
  have zx : q.2.2.2 ≠ q.2.1 := Nat.ne_of_gt (h.1.trans h.2)
  have zy : q.2.2.2 ≠ q.2.2.1 := Nat.ne_of_gt h.2
  exact ⟨assignment q.2 [] b [],by simp [phase,assignment,beq_iff_eq,yx,zx,zy]⟩

theorem singleton_erasure_free {q : Query} (sorted : ordered q.2 = true)
    {r : Row} (only : localRows q.1 (selected q).flatten = [r])
    (anyPhase : ∃ b, permits q (selected q) b = true) (b : Bits) :
    permits q (selected q) b = true := by
  obtain ⟨old,previous⟩ := anyPhase
  obtain ⟨ref,refPhase⟩ := phase_reference sorted b
  apply (permits_exact sorted b).mpr
  intro s chosen
  have each {t : Row} (used : t ∈ localRows q.1 s) : t = r := by
    have all := local_in_union chosen used
    rwa [only,List.mem_singleton] at all
  by_cases present : r ∈ localRows q.1 s
  · obtain ⟨w,valid,_⟩ := (permits_exact sorted old).mp previous s chosen
    obtain ⟨a,off,model⟩ := mix_extends ((models_iff ..).mp valid r present) (mem_local.mp present).2 ref
    have pins {v : Nat} (h : v ∈ names q.2) : a v = ref v :=
      off v (fun inside => region_excludes (selection_fits chosen).1 inside h)
    have hx := pins (v := q.2.1) (by simp [names])
    have hy := pins (v := q.2.2.1) (by simp [names])
    have hz := pins (v := q.2.2.2) (by simp [names])
    refine ⟨a,(models_iff ..).mpr (fun t used => each used ▸ model),?_⟩
    simpa [phase,hx,hy,hz] using refPhase
  · exact ⟨ref,(models_iff ..).mpr (fun t used => (present (each used ▸ used)).elim),refPhase⟩

private theorem width_sum (f : Formula) (wide : ∀ r ∈ f, 2 ≤ r.length) : 2 * f.length ≤ f.vars.length := by
  induction f with
  | nil => decide
  | cons r tail ih =>
    have row := wide r List.mem_cons_self
    have more := ih (fun t used => wide t (List.mem_cons_of_mem r used))
    simp only [vars_cons,List.length_append,List.length_map,List.length_cons]
    omega

theorem budget_automatic {q : Query} (sorted : ordered q.2 = true) (hasArms : selected q ≠ []) :
    fitsBudget q.1 (replace q (selected q)) = true := by
  let ns := (selected q).flatten
  let erased := localRows q.1 ns
  let kept := outsideRows q.1 ns
  let patch := boundaryRows q.2 (mask q (selected q))
  have split : (erased ++ kept).Perm q.1 := List.filter_append_perm (TwoTerminal.touches ns) q.1
  have rowTotal : erased.length + kept.length = q.1.length := by simpa using split.length_eq
  have literalTotal : erased.vars.length + kept.vars.length = q.1.vars.length := by
    have total : (erased ++ kept).vars.length = q.1.vars.length := (split.flatten.map Prod.fst).length_eq
    simpa only [vars_append,List.length_append] using total
  have eraseSome : 1 ≤ erased.length := by
    have nonempty : erased ≠ [] := removed_nonempty hasArms
    exact List.length_pos_iff.mpr nonempty
  have patchCost : patch.length ≤ erased.length ∧ patch.vars.length ≤ erased.vars.length := by
    by_cases phaseExists : ∃ b, permits q (selected q) b = true
    · by_cases room : 2 ≤ erased.length
      · obtain ⟨b,phaseOk⟩ := phaseExists
        have wide (r : Row) (used : r ∈ erased) : 2 ≤ r.length := by
          obtain ⟨s,chosen,there⟩ := local_from_union used
          obtain ⟨a,good,_⟩ := (permits_exact sorted b).mp phaseOk s chosen
          by_contra short
          have bad : smallRow (localRows q.1 s) = true :=
            List.any_eq_true.mpr ⟨r,there,decide_eq_true (by omega)⟩
          exact small_unsat bad ⟨a,good⟩
        have literals := width_sum erased wide
        have cap : patch.length ≤ 2 ∧ patch.vars.length ≤ 4 := boundary_size _ _
        omega
      · obtain ⟨r,only⟩ := List.length_eq_one_iff.mp (show erased.length = 1 by omega)
        have all := singleton_erasure_free sorted only phaseExists
        have profile : mask q (selected q) = ((true,true),(true,true)) := by simp [mask,all]
        simp [patch,profile,boundaryRows,template,CNF.relabel,vars_nil]
    · have miss (b : Bits) : permits q (selected q) b = false := by
        cases result : permits q (selected q) b
        · rfl
        · exact (phaseExists ⟨b,result⟩).elim
      have profile : mask q (selected q) = ((false,false),(false,false)) := by simp [mask,miss]
      have one : patch.length = 1 := by simp [patch,profile,boundaryRows,template,CNF.relabel]
      have zero : patch.vars.length = 0 := by simp [patch,profile,boundaryRows,template,CNF.relabel,vars_cons,vars_nil]
      omega
  simp only [fitsBudget,Bool.and_eq_true,decide_eq_true_eq]
  change (patch ++ kept).length ≤ q.1.length ∧ (patch ++ kept).vars.length ≤ q.1.vars.length
  simp only [List.length_append,vars_append]
  omega

theorem inspect_accepts_all {q : Query} (sorted : ordered q.2 = true) (hasArms : selected q ≠ []) :
    inspect q = some (replace q (selected q)) := by
  have accepted : admissible q (selected q) = true := by
    simp [admissible,sorted,hasArms]
  simp [inspect,accepted]

theorem inspect_resources {q : Query} {g : Formula} (done : inspect q = some g)
    (live : names q.2 ⊆ q.1.vars) : Resources q.1 g := by
  obtain ⟨sorted,hasArms,rfl⟩ := inspect_data done
  have safe := budget_automatic sorted hasArms
  have counts : (replace q (selected q)).length ≤ q.1.length ∧
      (replace q (selected q)).vars.length ≤ q.1.vars.length := by simpa [fitsBudget] using safe
  refine ⟨counts.1,counts.2,?_⟩
  intro x used
  rw [replace,vars_append] at used
  rcases List.mem_append.mp used with fromBoundary | outside
  · exact live (boundary_names _ _ fromBoundary)
  · obtain ⟨r,kept,b,found⟩ := CNF.mem_vars.mp outside
    exact CNF.mem_vars.mpr ⟨r,(mem_outside.mp kept).1,b,found⟩

theorem inspect_strict {q : Query} {g : Formula} (done : inspect q = some g)
    (live : names q.2 ⊆ q.1.vars) : ParityClosure.measure g < ParityClosure.measure q.1 := by
  have resources := inspect_resources done live
  obtain ⟨_,nonempty,rfl⟩ := inspect_data done
  obtain ⟨s,chosen⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨v,active,rfl⟩ := Blocks.block_cases (discover_mem.mp (selection_fits chosen).1)
  have used := CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1
  have inS := seed_hit active
  have away : v ∉ (replace q (selected q)).vars := by
    intro after
    rw [replace,vars_append] at after
    rcases List.mem_append.mp after with fromBoundary | outside
    · exact region_excludes (selection_fits chosen).1 inS (boundary_names _ _ fromBoundary)
    · obtain ⟨r,kept,b,found⟩ := CNF.mem_vars.mp outside
      exact (mem_outside.mp kept).2 (v,b) found (List.mem_flatten.mpr ⟨_,chosen,inS⟩)
  have namesDecrease : (replace q (selected q)).numVars < q.1.numVars := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hit => List.mem_toFinset.mpr (resources.names (List.mem_toFinset.mp hit)),?_⟩
    intro eq
    exact away (List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr used))
  have rows := resources.rows
  unfold ParityClosure.measure
  omega

#print axioms singleton_erasure_free
#print axioms budget_automatic
#print axioms inspect_accepts_all
#print axioms inspect_resources
#print axioms inspect_strict

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary
