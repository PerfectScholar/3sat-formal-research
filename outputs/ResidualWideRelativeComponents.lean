import ResidualWideRelativeSharedPivotNative
import ResidualJointParityComponentsNative

/-! Factor observed tables before searching for a common pivot in each region. -/
namespace CanonicalResidual.WideRelativeCompletion.Components

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineAbsorption (State)
open SameScopeTrim (Names)
open Entry.Exterior (Batch Report Model Ready stamp collect collect_spec)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_cover region_closed region_agree regions_poly)
open TwoTerminal (localRows mem_local)

namespace Answers
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (mergeAnswers)
end Answers

def shape (ns : Names) : Clause Nat := ns.map fun v => (v,true)

def scaffold (batch : Batch) : CNF Nat := batch.1 ++ batch.2.map (fun r => shape r.1)

def blocks (batch : Batch) : List Names := [] :: regions (scaffold batch)

def placed (ns scope : Names) : Bool :=
  (scope.isEmpty == ns.isEmpty) && scope.all ns.contains

def piece (batch : Batch) (ns : Names) : Batch :=
  (batch.1.filter (fun c => placed ns (c.map Prod.fst)),batch.2.filter (fun r => placed ns r.1))

def solveWith (rankCap : Nat) (batch : Batch) (parts : List Names) : Option Bool :=
  if TwoSAT.solve batch.1 then
    Answers.mergeAnswers (parts.map fun ns => SharedPivot.decide rankCap (piece batch ns))
  else some false

def solveParts (rankCap : Nat) (batch : Batch) : Option Bool :=
  solveWith rankCap batch (blocks batch)

def decide (rankCap : Nat) (batch : Batch) : Option Bool :=
  (solveParts rankCap batch).orElse fun _ => SharedPivot.decide rankCap batch

def attempt (rankCap phaseCap : Nat) (s : State) : Option Bool :=
  (collect rankCap phaseCap s).bind (decide rankCap)

set_option maxHeartbeats 1550000

theorem placed_exact (ns scope : Names) :
    placed ns scope = true ↔ (scope = [] ↔ ns = []) ∧ scope ⊆ ns := by
  rw [placed,Bool.and_eq_true,beq_iff_eq]
  exact and_congr (Bool.eq_iff_iff.trans (iff_congr List.isEmpty_iff List.isEmpty_iff))
    (by simp only [List.all_eq_true,List.contains_iff_mem,List.subset_def])

theorem area_unique {batch : Batch} {ns ms : Names} (left : ns ∈ blocks batch)
    (right : ms ∈ blocks batch) {v : Nat} (h : v ∈ ns) (k : v ∈ ms) : ns = ms := by
  rcases List.mem_cons.mp left with rfl | hl
  · exact (List.not_mem_nil h).elim
  rcases List.mem_cons.mp right with rfl | hr
  · exact (List.not_mem_nil k).elim
  exact region_agree hl hr h k

theorem blocks_count (batch : Batch) : (blocks batch).length ≤ (scaffold batch).numVars + 1 := by
  let f := scaffold batch
  let query := CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.componentQuery f
  have active : PhaseJoin.Cofactor.Blocks.active query = f.distinctVars := by
    apply List.filter_eq_self.mpr
    intro v used
    exact List.contains_iff_mem.mpr used
  have bound := TwoTerminal.SignedIncidence.Components.discover_count query
  rw [active,CNF.length_distinctVars] at bound
  exact Nat.succ_le_succ bound

private theorem mem_clause {batch : Batch} {ns : Names} {c : Clause Nat} :
    c ∈ (piece batch ns).1 ↔ c ∈ batch.1 ∧ placed ns (c.map Prod.fst) = true :=
  List.mem_filter

private theorem mem_report {batch : Batch} {ns : Names} {r : Report} :
    r ∈ (piece batch ns).2 ↔ r ∈ batch.2 ∧ placed ns r.1 = true :=
  List.mem_filter

private theorem clause_subset {batch : Batch} {ns : Names} {c : Clause Nat}
    (inside : c ∈ (piece batch ns).1) : ∀ l ∈ c, l.1 ∈ ns :=
  fun _ used => ((placed_exact ..).mp (mem_clause.mp inside).2).2 (List.mem_map_of_mem used)

private theorem report_subset {batch : Batch} {ns : Names} {r : Report}
    (inside : r ∈ (piece batch ns).2) : r.1 ⊆ ns :=
  ((placed_exact ..).mp (mem_report.mp inside).2).2

private theorem scope_area {batch : Batch} {c : Clause Nat} (row : c ∈ scaffold batch) :
    ∃ ns ∈ blocks batch,placed ns (c.map Prod.fst) = true := by
  cases c with
  | nil => exact ⟨[],List.mem_cons_self,rfl⟩
  | cons l tail =>
    have hv : l.1 ∈ (scaffold batch).vars := CNF.mem_vars.mpr ⟨l::tail,row,l.2,List.mem_cons_self⟩
    obtain ⟨ns,listed,inside⟩ := region_cover hv
    refine ⟨ns,List.mem_cons_of_mem _ listed,(placed_exact ..).mpr ⟨?_,?_⟩⟩
    · simp [List.ne_nil_of_mem inside]
    · intro v hit
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
      have loc : l::tail ∈ localRows (scaffold batch) ns :=
        mem_local.mpr ⟨row,l,List.mem_cons_self,inside⟩
      exact region_closed listed loc hr

theorem clause_area {batch : Batch} {c : Clause Nat} (row : c ∈ batch.1) :
    ∃ ns ∈ blocks batch,c ∈ (piece batch ns).1 := by
  obtain ⟨ns,listed,fit⟩ := scope_area (batch := batch) (List.mem_append_left _ row)
  exact ⟨ns,listed,mem_clause.mpr ⟨row,fit⟩⟩

theorem report_area {batch : Batch} {r : Report} (seen : r ∈ batch.2) :
    ∃ ns ∈ blocks batch,r ∈ (piece batch ns).2 := by
  have row : shape r.1 ∈ scaffold batch := List.mem_append_right _ (List.mem_map_of_mem seen)
  obtain ⟨ns,listed,fit⟩ := scope_area row
  exact ⟨ns,listed,mem_report.mpr ⟨seen,by simpa [shape,List.map_map,Function.comp_def] using fit⟩⟩

structure Layout (batch : Batch) (parts : List Names) : Prop where
  unique : ∀ {ns ms v}, ns ∈ parts → ms ∈ parts → v ∈ ns → v ∈ ms → ns = ms
  clause : ∀ c ∈ batch.1, ∃ ns ∈ parts, c ∈ (piece batch ns).1
  report : ∀ r ∈ batch.2, ∃ ns ∈ parts, r ∈ (piece batch ns).2

theorem blocks_layout (batch : Batch) : Layout batch (blocks batch) :=
  ⟨fun hs ht hv hw => area_unique hs ht hv hw,fun _ => clause_area,fun _ => report_area⟩

theorem model_local {batch : Batch} {a : Nat → Bool} (model : Model batch a) (ns : Names) :
    Model (piece batch ns) a :=
  ⟨(CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp model.1 c (mem_clause.mp hc).1,
    fun r used => model.2 r (mem_report.mp used).1⟩

theorem layout_factor {batch : Batch} {parts : List Names} (layout : Layout batch parts) :
    (∃ a,Model batch a) ↔ ∀ ns ∈ parts,∃ a,Model (piece batch ns) a := by
  constructor
  · rintro ⟨a,model⟩ ns _
    exact ⟨a,model_local model ns⟩
  · intro solved
    classical
    choose model good using solved
    let a (v : Nat) := if h : ∃ ns ∈ parts,v ∈ ns then
      model (Classical.choose h) (Classical.choose_spec h).1 v else false
    have agrees {ns : Names} (found : ns ∈ parts) {v : Nat} (present : v ∈ ns) :
        a v = model ns found v := by
      have picked : ∃ ns ∈ parts,v ∈ ns := ⟨ns,found,present⟩
      have same := layout.unique (Classical.choose_spec picked).1 found (Classical.choose_spec picked).2 present
      unfold a
      rw [dite_eq_left picked]
      cases same
      rfl
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro c used
      obtain ⟨ns,found,local_⟩ := layout.clause c used
      exact (Clause.eval_congr (fun l hl => agrees found (clause_subset local_ l hl))).trans
        ((CNF.eval_eq_true_iff ..).mp (good ns found).1 c local_)
    · intro r used
      obtain ⟨ns,found,local_⟩ := layout.report r used
      have same : stamp r.1 a = stamp r.1 (model ns found) :=
        List.map_congr_left (fun v hv => congrArg (v,·) (agrees found (report_subset local_ hv)))
      rw [same]
      exact (good ns found).2 r local_

theorem factor_exact (batch : Batch) : (∃ a,Model batch a) ↔
    ∀ ns ∈ blocks batch,∃ a,Model (piece batch ns) a :=
  layout_factor (blocks_layout batch)

private theorem patch_model {batch : Batch} {parts : List Names} (layout : Layout batch parts)
    {ns : Names} (part : ns ∈ parts)
    {a g : Nat → Bool} (local_ : (piece batch ns).1.eval a = true) (global : batch.1.eval g = true) :
    batch.1.eval (fun v => if v ∈ ns then a v else g v) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨ms,found,inside⟩ := layout.clause c used
  by_cases same : ms = ns
  · subst ms
    exact (Clause.eval_congr (fun l hl => ite_eq_left (clause_subset inside l hl))).trans
      ((CNF.eval_eq_true_iff ..).mp local_ c inside)
  · exact (Clause.eval_congr (fun l hl =>
      ite_eq_right (fun hit => same (layout.unique found part (clause_subset inside l hl) hit)))).trans
      ((CNF.eval_eq_true_iff ..).mp global c used)

theorem layout_piece_ready {batch : Batch} {parts : List Names} (layout : Layout batch parts)
    (ready : Ready batch) (sat : batch.1.Satisfiable)
    {ns : Names} (part : ns ∈ parts) : Ready (piece batch ns) := by
  have thin : ProjectedPins.Binary (piece batch ns).1 :=
    fun c used => ready.1 c (mem_clause.mp used).1
  refine ⟨thin,?_⟩
  intro r used
  have global := ready.2 r (mem_report.mp used).1
  refine ⟨fun pins => (global.1 pins).trans ?_,global.2⟩
  rw [ProjectedPins.projection_exact ready.1,ProjectedPins.projection_exact thin]
  constructor
  · rintro ⟨a,h,eq⟩
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,eq⟩
    exact fun c hc => (CNF.eval_eq_true_iff ..).mp h c (mem_clause.mp hc).1
  · rintro ⟨a,h,rfl⟩
    obtain ⟨g,model⟩ := sat
    refine ⟨_,patch_model layout part h model,?_⟩
    exact List.map_congr_left (fun v hv => congrArg (v,·) ((ite_eq_left (report_subset used hv)).symm))

theorem piece_ready {batch : Batch} (ready : Ready batch) (sat : batch.1.Satisfiable)
    {ns : Names} (part : ns ∈ blocks batch) : Ready (piece batch ns) :=
  layout_piece_ready (blocks_layout batch) ready sat part

theorem layout_replies_exact {batch : Batch} {parts : List Names} (layout : Layout batch parts)
    {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (sat : batch.1.Satisfiable)
    (hit : Answers.mergeAnswers (parts.map fun ns => SharedPivot.decide rankCap (piece batch ns))
      = some b) : b = true ↔ ∃ a,Model batch a := by
  let rs := parts.map fun ns => SharedPivot.decide rankCap (piece batch ns)
  change Answers.mergeAnswers rs = some b at hit
  unfold Answers.mergeAnswers at hit
  split at hit
  · rename_i rejects
    obtain rfl := Option.some.inj hit
    obtain ⟨ns,seen,no⟩ := List.mem_map.mp (List.contains_iff_mem.mp rejects)
    refine iff_of_false (by decide) (fun all => ?_)
    have wrong := (SharedPivot.decide_exact (layout_piece_ready layout ready sat seen) no).mpr
      ((layout_factor layout).mp all ns seen)
    contradiction
  · split at hit
    · rename_i accepts
      obtain rfl := Option.some.inj hit
      refine ⟨fun _ => (layout_factor layout).mpr ?_,fun _ => rfl⟩
      intro ns seen
      have yes := beq_iff_eq.mp (List.all_eq_true.mp accepts _ (List.mem_map_of_mem seen))
      exact (SharedPivot.decide_exact (layout_piece_ready layout ready sat seen) yes).mp rfl
    · contradiction

theorem replies_exact {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (sat : batch.1.Satisfiable)
    (hit : Answers.mergeAnswers ((blocks batch).map fun ns => SharedPivot.decide rankCap (piece batch ns))
      = some b) : b = true ↔ ∃ a,Model batch a :=
  layout_replies_exact (blocks_layout batch) ready sat hit

theorem solve_with_exact {batch : Batch} {parts : List Names} (layout : Layout batch parts)
    {rankCap : Nat} {b : Bool} (ready : Ready batch) (hit : solveWith rankCap batch parts = some b) :
    b = true ↔ ∃ a,Model batch a := by
  by_cases ext : TwoSAT.solve batch.1 = true
  · have sat := ((TwoSAT.solve_eq_true_iff _).mp ext).2
    exact layout_replies_exact layout ready sat (by simpa only [solveWith,ext,ite_true] using hit)
  · have no := Bool.eq_false_iff.mpr ext
    obtain rfl : false = b := by simpa only [solveWith,no,Bool.false_eq_true,ite_false,Option.some.injEq] using hit
    exact iff_of_false (by decide) (fun ⟨a,h⟩ =>
      ext ((TwoSAT.solve_eq_true_iff _).mpr ⟨ready.1,⟨a,h.1⟩⟩))

theorem solve_parts_exact {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (hit : solveParts rankCap batch = some b) : b = true ↔ ∃ a,Model batch a :=
  solve_with_exact (blocks_layout batch) ready hit

theorem solve_parts_total {batch : Batch} {rankCap : Nat}
    (local_ : ∀ ns ∈ blocks batch,(SharedPivot.decide rankCap (piece batch ns)).isSome = true) :
    (solveParts rankCap batch).isSome = true := by
  unfold solveParts solveWith
  split
  · let rs := (blocks batch).map fun ns => SharedPivot.decide rankCap (piece batch ns)
    change (Answers.mergeAnswers rs).isSome = true
    unfold Answers.mergeAnswers
    split
    · rfl
    · rename_i no
      have yes : rs.all (· == some true) = true := by
        apply List.all_eq_true.mpr
        intro r used
        obtain ⟨ns,seen,rfl⟩ := List.mem_map.mp used
        obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (local_ ns seen)
        cases b
        · have rejected : some false ∈ rs := List.mem_map.mpr ⟨ns,seen,h⟩
          exact (no (List.contains_iff_mem.mpr rejected)).elim
        · exact beq_iff_eq.mpr h
      rw [ite_eq_left yes]
      rfl
  · rfl

theorem decide_exact {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (hit : decide rankCap batch = some b) : b = true ↔ ∃ a,Model batch a := by
  cases h : solveParts rankCap batch with
  | none => exact SharedPivot.decide_exact ready (by simpa only [decide,h,Option.orElse_none] using hit)
  | some v =>
    have eq : v = b := by simpa only [decide,h,Option.orElse_some,Option.some.injEq] using hit
    subst v
    exact solve_parts_exact ready h

theorem decide_preserves {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (before : SharedPivot.decide rankCap batch = some b) :
    decide rankCap batch = some b := by
  cases h : solveParts rankCap batch with
  | none => simpa only [decide,h,Option.orElse_none] using before
  | some v =>
    have equal := Bool.eq_iff_iff.mpr ((solve_parts_exact ready h).trans (SharedPivot.decide_exact ready before).symm)
    simp only [decide,h,Option.orElse_some,equal]

theorem attempt_exact {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (hit : attempt rankCap phaseCap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,observed,result⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ready,models⟩ := collect_spec observed
  exact (decide_exact ready result).trans models

theorem preserves {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (before : SharedPivot.attempt rankCap phaseCap s = some b) :
    attempt rankCap phaseCap s = some b := by
  obtain ⟨batch,observed,result⟩ := Option.bind_eq_some_iff.mp before
  exact Option.bind_eq_some_iff.mpr ⟨batch,observed,decide_preserves (collect_spec observed).1 result⟩

end CanonicalResidual.WideRelativeCompletion.Components
