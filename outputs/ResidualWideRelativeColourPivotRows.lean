import ResidualWideRelativeColourUnconditioned
import ResidualWideRelativePivotRestriction

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph adjacent)
open Entry.Exterior (Batch Report Ready stamp)
open SharedPivot (pivotReport)
open SharedPivot.Condition (condition condition_exact condition_binary keep)
open PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)
open PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 950000

def PivotAllows (g : Graph) (x : Nat) (i : Color) (value : Bool) (v : Nat) (c : Color) : Prop :=
  (v = x → (i == c) = value) ∧ (v ≠ x → value = true → adjacent g v x = true → c ≠ i)

def pivotKey (code : Nat ↪ Nat) (x : Nat) (i : Color) : Nat := code (key x i)

private theorem stampAt_pin (code : Nat ↪ Nat) {b : Names} {n : Nat} (hn : n ∈ b) (v : Nat) (c : Color) :
    (code n,one v c n) ∈ stampAt code b v c :=
  List.mem_map.mpr ⟨(n,one v c n),List.mem_map_of_mem hn,rfl⟩

theorem pivot_choice_viable {code : Nat ↪ Nat} {g : Graph} (good : Frame g) {b a : Names} {v x : Nat}
    (shape : SameNames b v) (pivotShape : SameNames a x) (i c : Color) (value : Bool) :
    ProjectedPins.viable (condition ((exterior g).relabel code) [(pivotKey code x i,value)])
      (stampAt code b v c) = true ↔ PivotAllows g x i value v c := by
  have thin := relabel_thin code (outside_thin g)
  rw [ProjectedPins.viable_exact (condition_binary thin _)]
  constructor
  · rintro ⟨w,model,agrees⟩
    obtain ⟨outside,held⟩ := (condition_exact ..).mp model
    have fixed : w (pivotKey code x i) = value := held _ List.mem_cons_self
    have read (d : Color) : w (code (key v d)) = one v c (key v d) :=
      agrees _ (stampAt_pin code ((shape _).mpr (in_scope v d)) v c)
    refine ⟨?_,?_⟩
    · rintro rfl
      have eq : one v c (key v i) = (i == c) := Bool.eq_iff_iff.mpr (by simp [one,key_eq])
      exact eq.symm.trans ((read i).symm.trans fixed)
    · intro _ trueValue adjacent_ clash
      subst c
      have on : w (code (key v i)) = true := by simp [read,one]
      have on' : w (code (key x i)) = true := fixed.trans trueValue
      have failure {e : Edge} (he : e ∈ g.2)
          (oneOn : w (code (key e.1 i)) = true) (otherOn : w (code (key e.2 i)) = true) : False := by
        have row := (CNF.eval_eq_true_iff ..).mp outside (Clause.relabel code (forbid e i))
          (List.mem_map_of_mem (outside_used he i))
        simp [forbid,mutexRow,Clause.relabel,Clause.eval_cons,Literal.eval,oneOn,otherOn] at row
      rcases (adjacent_iff ..).mp adjacent_ with hvx | hxv
      · exact failure hvx on on'
      · exact failure hxv on' on
  · intro allowed
    by_cases combined : v ≠ x ∧ value = true
    · obtain ⟨apart,on⟩ := combined
      have permitted : legal g v x c i := ⟨fun eq => (apart eq).elim,fun edge => allowed.2 apart on edge⟩
      have yes := (compiled_pair_at (code := code) good shape pivotShape c i).mpr permitted
      rw [ProjectedPins.Shared.pairwise_extend thin,ProjectedPins.viable_exact thin] at yes
      obtain ⟨w,base,agrees⟩ := yes
      have turnOn : (pivotKey code x i,true) ∈ stampAt code a x i := by
        simpa [pivotKey,one] using stampAt_pin code ((pivotShape _).mpr (in_scope x i)) x i
      refine ⟨w,(condition_exact ..).mpr ⟨base,?_⟩,fun l h => agrees l (List.mem_append_left _ h)⟩
      intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact (agrees _ (List.mem_append_right _ turnOn)).trans on.symm
    · let w := Function.extend code (one v c) (fun _ => false)
      have pullback : w ∘ code = one v c := Function.extend_comp code.injective _ _
      have base : ((exterior g).relabel code).eval w = true := by
        rw [CNF.eval_relabel,pullback]
        have both := CNFInput.single_binary good v c
        rw [CNFInput.binaryPart,CNF.eval_append] at both
        exact (Bool.and_eq_true_iff.mp both).2
      have held : one v c (key x i) = value := by
        by_cases h : v = x
        · subst x
          exact (Bool.eq_iff_iff.mpr (by simp [one,key_eq]) : one v c (key v i) = (i == c)).trans (allowed.1 rfl)
        · have off : value = false := Bool.eq_false_iff.mpr fun on => combined ⟨h,on⟩
          simp [one,key_eq,Ne.symm h,off]
      refine ⟨w,(condition_exact ..).mpr ⟨base,?_⟩,?_⟩
      · intro l hl
        obtain rfl := List.mem_singleton.mp hl
        exact (code.injective.extend_apply (one v c) _ (key x i)).trans held
      · intro l hl
        obtain ⟨old,prior,rfl⟩ := List.mem_map.mp hl
        obtain ⟨n,_,rfl⟩ := List.mem_map.mp prior
        exact code.injective.extend_apply (one v c) _ n

theorem pivot_positive_exact {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hr : r ∈ batch.2)
    {v x : Nat} {b a : Names} (shape : DataAt code r.2.2 v b) (pivotShape : SameNames a x)
    (i : Color) (value : Bool) (p : Clause Nat) :
    p ∈ (pivotReport batch (pivotKey code x i) value r).2.2 ↔
      ∃ c : Color, PivotAllows g x i value v c ∧ p = keep [pivotKey code x i] (stampAt code b v c) := by
  constructor
  · intro seen
    obtain ⟨former,filtered,rfl⟩ := List.mem_map.mp seen
    obtain ⟨viable_,on⟩ := List.mem_filter.mp filtered
    obtain ⟨_,still⟩ := List.mem_filter.mp viable_
    obtain ⟨c,rfl⟩ := (shape.2 _).mp (List.contains_iff_mem.mp on)
    rw [reports.frame] at still
    exact ⟨c,(pivot_choice_viable good shape.1 pivotShape i c value).mp still,rfl⟩
  · rintro ⟨c,allowed,rfl⟩
    have positive := data_at_row shape c
    have still := (pivot_choice_viable (code := code) good shape.1 pivotShape i c value).mpr allowed
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨(ready.2 r hr).2 positive,reports.frame.symm ▸ still⟩,
        List.contains_iff_mem.mpr positive⟩,rfl⟩

theorem pivot_allows_same {g : Graph} {x : Nat} {i c : Color} {value : Bool} :
    PivotAllows g x i value x c ↔ (i == c) = value := by simp [PivotAllows]

theorem pivot_allows_other_false {g : Graph} {x v : Nat} {i c : Color} (away : v ≠ x) :
    PivotAllows g x i false v c := by simp [PivotAllows,away]

theorem pivot_allows_other_true {g : Graph} {x v : Nat} {i c : Color} (away : v ≠ x) :
    PivotAllows g x i true v c ↔ (adjacent g v x = true → c ≠ i) := by simp [PivotAllows,away]

theorem pivot_unaffected_data {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hr : r ∈ batch.2)
    {v x : Nat} {b a : Names} (shape : DataAt code r.2.2 v b) (pivotShape : SameNames a x)
    (i : Color) (value : Bool) (away : v ≠ x) (unchanged : value = false ∨ adjacent g v x = false) :
    DataAt code (pivotReport batch (pivotKey code x i) value r).2.2 v b := by
  have kept (c : Color) : keep [pivotKey code x i] (stampAt code b v c) = stampAt code b v c := by
    apply List.filter_eq_self.mpr
    intro l hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
    have ne : code n ≠ pivotKey code x i := by
      intro clash
      exact away (scope_disjoint ((shape.1 _).mp hn) (code.injective clash ▸ in_scope x i))
    simp [ne]
  have allows (c : Color) : PivotAllows g x i value v c := by
    refine ⟨fun eq => (away eq).elim,fun _ on edge => ?_⟩
    rcases unchanged with off | distant
    · simp [off] at on
    · simp [distant] at edge
  refine ⟨shape.1,fun p => ?_⟩
  rw [pivot_positive_exact good ready reports hr shape pivotShape]
  simp only [kept,allows,true_and]

theorem pivot_unaffected_affine {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hr : r ∈ batch.2)
    {v x : Nat} {b a : Names} (shape : DataAt code r.2.2 v b) (pivotShape : SameNames a x)
    (i : Color) (value : Bool) (away : v ≠ x) (unchanged : value = false ∨ adjacent g v x = false) :
    let t := pivotReport batch (pivotKey code x i) value r
    ∃ s,Entry.compileReport t = some s ∧ ∀ w,s.1.Holds w ↔ (taggedEquation code v).Holds w := by
  dsimp only
  let n := pivotKey code x i
  let t := pivotReport batch n value r
  have live := SharedPivot.phase_ready ready n value
  have used : t ∈ (SharedPivot.phase batch n value).2 := by
    rw [SharedPivot.pivot_reports_are_mapped ready]
    exact List.mem_map_of_mem hr
  have assembled := SharedPivot.assemble_phase_total ready
    (Option.isSome_iff_exists.mpr (colour_assemble_total good ready reports)) n value
  have represent := (Entry.assemble_domain _ live).mp assembled t used
  obtain ⟨s,compiled⟩ := Option.isSome_iff_exists.mp
    ((Entry.report_domain live.1 (live.2 t used).1 (live.2 t used).2).mpr represent)
  refine ⟨s,compiled,fun w => ?_⟩
  have eq := congrArg Prod.fst (WideRelativeCompletion.compile_fits compiled).1
  rw [eq]
  exact report_affine_exact live used (pivot_unaffected_data good ready reports hr shape pivotShape i value away unchanged) w

theorem tagged_parity_requires_wide {code : Nat ↪ Nat} {v : Nat} {rows : XORSAT.System}
    (exact_ : ∀ a,rows.Holds a ↔ (taggedEquation code v).Holds a) : ∃ e ∈ rows,2 < e.vars.length := by
  by_contra no
  have all (e : AffineEquation Nat) (he : e ∈ rows) : e.vars.length ≤ 2 := by
    exact Nat.le_of_not_gt (fun wide => no ⟨e,he,wide⟩)
  have null : rows.Holds (fun _ => false) := by
    intro e he
    apply parity_has_no_narrow_constraint (code := code) (g := ([v],[])) (all e he)
    intro a h
    exact (exact_ a).mpr (h _ List.mem_cons_self) e he
  have falseOdd := (exact_ _).mp null
  change ([false,false,false] : List Bool).sum = true at falseOdd
  contradiction

namespace CNFInput

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

theorem observed_large_component_uses_first_pivot (f : CNF Nat) {k : Nat} (large : max k 6 < f.numVars) :
    ∃ ns ∈ regions (Components.scaffold (observedRaw f)),
      let piece := Components.piece (observedRaw f) ns
      SharedPivot.decide k piece = (SharedPivot.pickFirst piece).bind (SharedPivot.fromPair k) := by
  obtain ⟨ns,part,equivalent⟩ := observed_large_component_uses_pivot f large
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have good := attack_graph_frame f
  have ready := (LocalRank.Tables.collect_spec hit).1
  have detail := raw_collected_reports good hit
  have exteriorLive : (observedRaw f).1.Satisfiable := by
    refine ⟨fun _ => false,?_⟩
    rw [detail.frame,CNF.eval_relabel]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨_,_,_,rfl⟩ := outside_data hr
    simp [forbid,mutexRow,Clause.eval_cons,Literal.eval]
  have pieceReady := Components.piece_ready ready exteriorLive (List.mem_cons_of_mem [] part)
  obtain ⟨s,found,_,_⟩ := component_assembly_rank good ready detail part
  exact ⟨ns,part,equivalent.trans (congrArg (·.bind (SharedPivot.fromPair k))
    (SharedPivot.pick_first_exact pieceReady (by simp [found])))⟩

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
