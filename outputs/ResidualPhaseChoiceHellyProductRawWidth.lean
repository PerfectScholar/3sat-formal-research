import ResidualPhaseChoiceHellyProductDistinctEntry
import ResidualBinaryBankDemandRadiusFrame
import ResidualBinaryBankDemandRadiusTernaryDenialProduct

/-! The raw frame supplies only ternary affine equations. Neither residual
initialization nor factored closure can open the wide coverage branch. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Domain State)
open Anchored (Data Triple)
open BinaryBankHull.LearnedFrame.ScopedDenial.Affine
open BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
open ChoicePair.TernaryDenial.JointClosure.Absorption
open ChoicePair.TernaryDenial.JointClosure.Absorption.Factored
open DemandRadius (Job)

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def TernaryRows (sys : XORSAT.System) : Prop := ∀ e ∈ sys, e.vars.length ≤ 3

def TernaryDomains (s : State) : Prop := ∀ r ∈ s.1, r.1.length ≤ 3

theorem raw_equation_length (f : CNF Nat) (ends : Nat × Nat) {e : AffineEquation Nat}
    (used : e ∈ exteriorSystem (book f).2 ends) : e.vars.length = 3 := by
  have found := List.mem_filter.mp used |>.1
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp found
  rfl

theorem raw_ternary (f : CNF Nat) (ends : Nat × Nat) :
    TernaryRows (exteriorSystem (book f).2 ends) :=
  fun _ he => (raw_equation_length f ends he).le

attribute [local irreducible] book exteriorSystem in
theorem padded_job_outside_raw (raw f : CNF Nat) (ends : Nat × Nat) (base : CNF Nat) :
    (exteriorSystem (book raw).2 ends,base) ≠
      ProductCoverage.Barrier.DistinctEntry.job (ProductCoverage.Barrier.padded f) := by
  intro equal
  let input := ProductCoverage.Barrier.padded f
  let pivot := ProductCoverage.Barrier.pivot input
  let e := ProductCoverage.Barrier.DistinctEntry.demand pivot
  have present : e ∈ (ProductCoverage.Barrier.DistinctEntry.job input).1 :=
    List.mem_map_of_mem (f := ProductCoverage.Barrier.DistinctEntry.demand) List.mem_cons_self
  have same : exteriorSystem (book raw).2 ends = (ProductCoverage.Barrier.DistinctEntry.job input).1 :=
    congrArg Prod.fst equal
  have narrow := raw_equation_length raw ends (same.symm ▸ present : e ∈ exteriorSystem (book raw).2 ends)
  have length : e.vars.length = 9 + 3 * input.length := by
    simp [e, pivot, ProductCoverage.Barrier.DistinctEntry.demand,
      ProductCoverage.Barrier.pivot, ProductCoverage.Barrier.privateVals, ProductCoverage.Barrier.clauseVals,
      ProductCoverage.Barrier.DistinctEntry.words, ProductCoverage.Barrier.DistinctEntry.copies,
      ProductCoverage.Barrier.DistinctEntry.offsets, List.length_flatMap, Function.comp_def,
      List.map_const', Nat.mul_comm]
    omega
  omega

private theorem exact_width {e : AffineEquation Nat} (bound : e.vars.length ≤ 3) {r : Clause Nat}
    (used : r ∈ DemandRadius.exactRows e) : r.length ≤ 3 := by
  by_cases rhs : e.rhs = true
  · simp only [DemandRadius.exactRows, ite_eq_left rhs, List.mem_cons] at used
    rcases used with rfl | pair
    · simpa only [AffineHallDemands.positiveDemand,List.length_map] using bound
    · obtain ⟨v,_,inPair⟩ := List.mem_flatMap.mp pair
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp inPair
      exact Nat.le_succ 2
  · simp only [DemandRadius.exactRows,ite_eq_right rhs] at used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    have smaller : (DemandRadius.others e.vars v).length < e.vars.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨v,hv,by simp⟩
    simpa only [List.length_cons,List.length_map] using Nat.le_trans smaller bound

theorem compiled_width {job : Job} (small : TernaryRows job.1) (table : CNF Nat) :
    ∀ r ∈ DemandRadius.rows job table, r.length ≤ 3 := by
  intro r used
  obtain ⟨e,he,translated⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  by_cases pass : DemandRadius.ready table e = true
  · exact exact_width (small e he) (by simpa only [DemandRadius.compileRow,ite_eq_left pass] using translated)
  · by_cases rhs : e.rhs = true
    · have eq : r = AffineHallDemands.positiveDemand e := by
        simpa only [DemandRadius.compileRow,ite_eq_right pass,ite_eq_left rhs,
          List.mem_singleton] using translated
      simpa only [eq,AffineHallDemands.positiveDemand,List.length_map] using small e he
    · simp only [DemandRadius.compileRow,ite_eq_right pass,ite_eq_right rhs,List.not_mem_nil] at translated

theorem start_width {rows : CNF Nat} (bound : ∀ r ∈ rows, r.length ≤ 3) (table : CNF Nat) :
    TernaryDomains (ChoicePair.start table rows) := by
  intro d hd
  have found := List.fst_mem_of_mem_zipIdx hd
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp found
  rw [← eq]
  exact (List.length_filter_le _ _).trans (bound r hr)

private theorem factored_width {s : State} (bound : TernaryDomains s) (xs : List ChoicePair.Ternary.Entry) :
    TernaryDomains (ChoicePair.TernaryDenial.Factoring.compileFactored s xs) := by
  intro r hr
  rcases List.mem_append.mp hr with old | fresh
  · exact bound r old
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp fresh
    exact Nat.le_refl 3

theorem prepare_width {s : State} (bound : TernaryDomains s) :
    TernaryDomains (Factored.prepare s) := by
  intro r used
  simp only [Factored.prepare,Factored.pairStage,ChoicePair.MatchingRefutationStore.sweep_rows] at used
  exact factored_width (fun d hd => bound d (by
    simpa only [ChoicePair.TernaryDenial.JointClosure.original,
      ChoicePair.MatchingRefutationStore.sweep_rows] using hd)) _ r used

theorem project_width {s : State} (bound : TernaryDomains s) (r : Domain) :
    TernaryDomains (ChoiceHelly.project s r) := by
  intro d used
  obtain ⟨before,found,rfl⟩ := List.mem_map.mp used
  exact (ChoicePair.restrict_sublist s.2 r before).length_le.trans (bound before (List.mem_filter.mp found).1)

theorem compact_width {d : Data} (bound : d.1.2.1.length ≤ 3) (t : Triple) (z : Witnesses) :
    (MaximalSupports.compress (narrow d t z)).1.2.1.length ≤ 3 :=
  (MaximalSupports.retained_length_le _).trans ((List.length_filter_le _ _).trans bound)

theorem resolves_eq_edge {d : Data} (bound : d.1.2.1.length ≤ 3) (t : Triple) (z : Witnesses) :
    ProductCoverage.resolves d t z = EdgeNeighborhood.resolves d t z := by
  simp only [ProductCoverage.resolves,EdgeNeighborhood.resolves,ite_eq_left (compact_width bound t z)]

private theorem check_eq_edge {d : Data} (bound : d.1.2.1.length ≤ 3) :
    checkWith ProductCoverage.resolves d = checkWith EdgeNeighborhood.resolves d := by
  have agree (t : Triple) (z : Witnesses) :
      ProductCoverage.resolves (trim d) t z = EdgeNeighborhood.resolves (trim d) t z :=
    resolves_eq_edge (d := trim d) bound t z
  simp only [checkWith,checkActiveWith,checkTripleWith,agree]

theorem advance_eq_edge {s : State} (bound : TernaryDomains s) :
    ProductCoverage.advance s = EdgeNeighborhood.advance s := by
  have picks : ProductCoverage.pick s = EdgeNeighborhood.pick s := by
    unfold ProductCoverage.pick EdgeNeighborhood.pick
    apply List.find?_congr
    intro r used
    simp only [ProductCoverage.eligible,EdgeNeighborhood.eligible,ProductCoverage.refined,
      EdgeNeighborhood.refined,refinedWith,check_eq_edge (d := ((s.2,r),_,_)) (bound r used)]
  simp only [ProductCoverage.advance,EdgeNeighborhood.advance,picks]

theorem advance_width {s : State} (bound : TernaryDomains s) :
    TernaryDomains (ProductCoverage.advance s) := by
  unfold ProductCoverage.advance
  split
  · exact bound
  · cases ProductCoverage.pick s with
    | none => exact bound
    | some r => exact project_width bound r

theorem finish_eq_edge {s : State} (bound : TernaryDomains s) :
    ProductCoverage.finish s = EdgeNeighborhood.finish s := by
  have run (n : Nat) (s : State) (small : TernaryDomains s) :
      ProductCoverage.advance^[n] s = EdgeNeighborhood.advance^[n] s := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
        ih _ (advance_width small),advance_eq_edge small]
  simp only [ProductCoverage.finish,EdgeNeighborhood.finish,ProductCoverage.sweep,EdgeNeighborhood.sweep,
    run s.1.length s bound]

theorem simplify_eq_edge {s : State} (bound : TernaryDomains s) :
    DemandRadius.TernaryDenialProduct.simplify s = DemandRadius.TernaryDenialEdgeNeighborhood.simplify s := by
  unfold DemandRadius.TernaryDenialProduct.simplify
  rw [finish_eq_edge bound]
  unfold DemandRadius.TernaryDenialEdgeNeighborhood.simplify
  cases EdgeNeighborhood.finish s <;> rfl

open DemandRadius

theorem follow_eq_edge {s : State} (bound : TernaryDomains s) :
    ShortTailEntry.followWith TernaryDenialProduct.simplify s =
      ShortTailEntry.followWith TernaryDenialEdgeNeighborhood.simplify s := by
  simp only [ShortTailEntry.followWith,simplify_eq_edge bound,simplify_eq_edge (prepare_width bound)]

theorem run_eq_edge {rows : CNF Nat} (width : ∀ r ∈ rows, r.length ≤ 3) (table : CNF Nat) :
    TernaryDenialProduct.run table rows = TernaryDenialEdgeNeighborhood.run table rows := by
  simp only [TernaryDenialProduct.run,TernaryDenialEdgeNeighborhood.run,ShortTailEntry.runWith,
    follow_eq_edge (start_width width table)]

theorem probe_eq_edge {job : Job} (small : TernaryRows job.1) :
    TernaryDenialProduct.probe job = TernaryDenialEdgeNeighborhood.probe job := by
  unfold TernaryDenialProduct.probe TernaryDenialEdgeNeighborhood.probe
  simp only [Functional.probeUsing,Functional.replyUsing,Functional.applyResidual]
  let table := BinaryAffine.summary job.2 (DemandRadius.names job)
  have remaining : ∀ r ∈ ChoicePath.remaining (DemandRadius.rows job table), r.length ≤ 3 :=
    fun r hr => compiled_width small table r (List.mem_filter.mp hr).1
  rw [run_eq_edge remaining]

/-- This is a comparison of two possible residual callbacks on the system
actually supplied by the raw frame, for any accompanying query clauses. -/
theorem raw_probe_eq_edge (f base : CNF Nat) (ends : Nat × Nat) :
    TernaryDenialProduct.probe (exteriorSystem (book f).2 ends,base) =
      TernaryDenialEdgeNeighborhood.probe (exteriorSystem (book f).2 ends,base) :=
  probe_eq_edge (raw_ternary f ends)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth

