import ModThreeCoordinateRawPacking
import ModThreeMixedDemandRelabel

/-! Realize the entire fixed occurrence-demand image in the actual raw
mixed solver. The only constraints at the raw entry are affine equations. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRawImage

open Cslib.Logic.PL Cslib.Complexity
open CoordinateMasks (coordinates)
open CoordinateMasks.RawPacking (pack pack_width)
open CoordinateMasks.RawLift (pad input prepared)
open ExclusiveChoice (Scope Demands Hits ports)
open ConflictTransversal (Vertex block blocks)
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open Signatures (trace)
open PairMasks (seed)
open DemandFixedImage (label edges)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences (basis)

set_option maxHeartbeats 5850000
set_option maxRecDepth 22500

def bound (f : CNF Nat) : Nat := (f.length+3)*(f.length+3)

def endpoints (e : Vertex × Vertex) : Scope :=
  [min (label e.1) (label e.2),max (label e.1) (label e.2)]

def guardReadings (f : CNF Nat) : System := (edges f).map (fun e => pack (bound f) (endpoints e) 0)

def demandReadings (f : CNF Nat) : System :=
  (DemandFixedImage.demands f).map (fun xs => pack (bound f) xs 1)

def readings (f : CNF Nat) : System := guardReadings f ++ demandReadings f

abbrev offset (f : CNF Nat) : Nat := (readings f).length

def raw (f : CNF Nat) : Problem := (input (bound f) (readings f),[])

def reduceRaw (f : CNF Nat) : Problem := raw (SupportBlindReduction.reduceThreeSAT f)

def normal (f : CNF Nat) : System := prepared (bound f) (readings f)

def guardClause (shift : Nat) (e : Vertex × Vertex) : Clause Nat :=
  [(shift+min (label e.1) (label e.2),false),(shift+max (label e.1) (label e.2),false)]

def guardFrame (f : CNF Nat) : CNF Nat := (edges f).map (guardClause (offset f))

def wide (f : CNF Nat) : System := (demandReadings f).map (pad (offset f))

def shiftedDemands (f : CNF Nat) : Demands := DemandRelabel.scopes (offset f) (DemandFixedImage.demands f)

private theorem vertex_bound {f : CNF Nat} (shape : f.IsExactThreeDistinct) {v : Vertex}
    (seen : v ∈ (blocks f).flatten) : label v < bound f := by
  obtain ⟨bs,used,inBlock⟩ := List.mem_flatten.mp seen
  obtain ⟨r,i,atRow,rfl⟩ := DemandFixedImage.from_block used
  obtain ⟨row,slot⟩ := ConflictTransversal.block_iff.mp inBlock
  have len := (shape r (List.mem_of_getElem? atRow)).1
  have inside : i < f.length := (List.getElem?_eq_some_iff.mp atRow).1
  change v.1 = i at row
  change v.2 < r.length at slot
  have smaller : max v.1 v.2 + 1 ≤ f.length + 3 := by omega
  apply (Nat.pair_lt_max_add_one_sq v.1 v.2).trans_le
  simpa only [bound,pow_two] using Nat.mul_le_mul smaller smaller

private theorem edge_sites {f : CNF Nat} {e : Vertex × Vertex} (h : e ∈ edges f) :
    e.1 ∈ (blocks f).flatten ∧ e.2 ∈ (blocks f).flatten := by
  rcases List.mem_append.mp h with contrast | inside
  · obtain ⟨l,m,left,right,_,_,_⟩ := ConflictTransversal.edge_iff.mp contrast
    exact ⟨ConflictTransversal.site_in_blocks (ConflictTransversal.site_iff.mpr left),
      ConflictTransversal.site_in_blocks (ConflictTransversal.site_iff.mpr right)⟩
  · obtain ⟨B,hB,near⟩ := List.mem_flatMap.mp inside
    obtain ⟨l,r,_⟩ := DemandFixedImage.within_iff.mp near
    exact ⟨List.mem_flatten.mpr ⟨B,hB,l⟩,List.mem_flatten.mpr ⟨B,hB,r⟩⟩

private theorem labels_distinct {f : CNF Nat} {e : Vertex × Vertex} (h : e ∈ edges f) :
    label e.1 ≠ label e.2 := by
  rintro eq
  obtain ⟨x,y⟩ := e
  have same : x = y := DemandFixedImage.label_injective eq
  subst y
  exact DemandFixedImage.loopless f x h

private theorem demand_shape {f : CNF Nat} (shape : f.IsExactThreeDistinct) {xs : Scope}
    (h : xs ∈ DemandFixedImage.demands f) :
    xs.length = 3 ∧ xs.Pairwise (· < ·) ∧ ∀ i ∈ xs,i < bound f := by
  have length := DemandFixedImage.demands_width shape xs h
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
  refine ⟨length,?_,?_⟩
  · obtain ⟨r,j,_,rfl⟩ := DemandFixedImage.from_block hB
    change (((List.range r.length).map (fun k => (j,k))).map label).Pairwise (· < ·)
    rw [List.map_map]
    exact List.pairwise_lt_range.map _ (fun x y h => Nat.pair_lt_pair_right j h)
  · intro i used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact vertex_bound shape (List.mem_flatten.mpr ⟨B,hB,hv⟩)

theorem readings_width (f : CNF Nat) : Width (bound f) (readings f) := by
  intro r h
  rcases List.mem_append.mp h with left | right
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp left
    exact pack_width _ _ _
  · obtain ⟨xs,_,rfl⟩ := List.mem_map.mp right
    exact pack_width _ _ _

private theorem guard_layout {f : CNF Nat} (shape : f.IsExactThreeDistinct) {e : Vertex × Vertex}
    (he : e ∈ edges f) :
    PairMasks.available (pad (offset f) (pack (bound f) (endpoints e) 0)) = true ∧
    PairMasks.rowsFor (pad (offset f) (pack (bound f) (endpoints e) 0)) = [guardClause (offset f) e] := by
  have distinct := labels_distinct he
  have order : min (label e.1) (label e.2) < max (label e.1) (label e.2) := by omega
  obtain ⟨v,w⟩ := edge_sites he
  have lv := vertex_bound shape v
  have lw := vertex_bound shape w
  have width : max (label e.1) (label e.2) < bound f := by omega
  exact CoordinateMasks.RawPacking.pair_row order width

private theorem demand_layout {f : CNF Nat} (shape : f.IsExactThreeDistinct) {xs : Scope}
    (hx : xs ∈ DemandFixedImage.demands f) :
    PairMasks.available (pad (offset f) (pack (bound f) xs 1)) = false ∧
    PairMasks.rowsFor (pad (offset f) (pack (bound f) xs 1)) = [] ∧
    ExclusiveRows.compileRow (pad (offset f) (pack (bound f) xs 1)) =
      [ExclusiveRows.positive (xs.map (offset f+·))] := by
  obtain ⟨len,sorted,small⟩ := demand_shape shape hx
  exact CoordinateMasks.RawPacking.demand_row len sorted small

private theorem normal_split (f : CNF Nat) :
    normal f =
      (guardReadings f).map (pad (offset f)) ++ wide f ++
        (List.range (bound f)).map (fun i => pad (offset f) (basis (bound f) i)) := by
  simp [normal,prepared,readings,offset,wide,List.map_append]

private theorem flatMap_singletons {A B : Type} (f : A → B) (xs : List A) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem normal_core {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    PairMasks.Contract.core (normal f) = guardFrame f := by
  unfold PairMasks.Contract.core
  simp only [normal_split,List.flatMap_append]
  have head :
      ((guardReadings f).map (pad (offset f))).flatMap PairMasks.rowsFor = guardFrame f := by
    simp only [guardReadings,List.map_map,List.flatMap_map,Function.comp_def]
    calc
      _ = (edges f).flatMap (fun e => [guardClause (offset f) e]) :=
        List.flatMap_congr (fun e he => (guard_layout shape he).2)
      _ = _ := flatMap_singletons _ _
  have middle : (wide f).flatMap PairMasks.rowsFor = [] := by
    simp only [wide,demandReadings,List.map_map,List.flatMap_map,Function.comp_def]
    exact List.flatMap_eq_nil_iff.mpr (fun _ hx => (demand_layout shape hx).2.1)
  have tail : ((List.range (bound f)).map (fun i => pad (offset f) (basis (bound f) i))).flatMap PairMasks.rowsFor = [] := by
    simp only [List.flatMap_map]
    exact List.flatMap_eq_nil_iff.mpr
      (fun _ hi => (CoordinateMasks.RawPacking.unit_row (m := offset f) (List.mem_range.mp hi)).2)
  simp [head,middle,tail]

theorem normal_residual {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ExclusiveRows.residual (normal f) = wide f := by
  unfold ExclusiveRows.residual
  rw [normal_split,List.filter_append,List.filter_append]
  have head : ((guardReadings f).map (pad (offset f))).filter (fun r => !PairMasks.available r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    simp [(guard_layout shape he).1]
  have middle : (wide f).filter (fun r => !PairMasks.available r) = wide f := by
    apply List.filter_eq_self.mpr
    intro r h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hr
    simp only [(demand_layout shape hx).1,Bool.not_false]
  have tail : ((List.range (bound f)).map (fun i => pad (offset f) (basis (bound f) i))).filter
      (fun r => !PairMasks.available r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    simp [(CoordinateMasks.RawPacking.unit_row (m := offset f) (List.mem_range.mp hi)).1]
  simp [head,middle,tail]

theorem compiled_wide {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ExclusiveRows.compiled (wide f) = (shiftedDemands f).map ExclusiveRows.positive := by
  simp only [ExclusiveRows.compiled,wide,demandReadings,shiftedDemands,DemandRelabel.scopes,List.map_map,
    List.flatMap_map,Function.comp_def]
  calc
    _ = (DemandFixedImage.demands f).flatMap (fun xs => [ExclusiveRows.positive (xs.map (offset f+·))]) :=
      List.flatMap_congr (fun _ hx => (demand_layout shape hx).2.2)
    _ = _ := flatMap_singletons _ _

theorem compiled_shape {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ExclusiveRows.binary (ExclusiveRows.compiled (wide f)) = [] ∧
    ExclusiveRows.demands (ExclusiveRows.compiled (wide f)) = shiftedDemands f := by
  rw [compiled_wide shape]
  have long {d : Clause Nat} (hd : d ∈ (shiftedDemands f).map ExclusiveRows.positive) :
      ExclusiveRows.short d = false := by
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hd
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hy
    simp [ExclusiveRows.short,ExclusiveRows.positive,(demand_shape shape hx).1]
  constructor
  · exact List.filter_eq_nil_iff.mpr (fun _ hd => by simp [long hd])
  · unfold ExclusiveRows.demands
    rw [List.filter_eq_self.mpr (fun _ hd => by simp [long hd]),List.map_map]
    have reads (ys : Scope) : (ExclusiveRows.positive ys).map Prod.fst = ys := by
      simp [ExclusiveRows.positive,List.map_map,Function.comp_def,List.map_id']
    exact (List.map_congr_left (fun ys (_ : ys ∈ shiftedDemands f) => reads ys)).trans (List.map_id _)

theorem guard_view (f : CNF Nat) (a : Nat → Bool) :
    (guardFrame f).eval a = (DemandFixedImage.frame f).eval (fun i => a (offset f+i)) := by
  have every (e : Vertex × Vertex) : (guardClause (offset f) e).eval a =
      (DemandFixedImage.forbids e).eval (fun i => a (offset f+i)) := by
    rcases Nat.le_total (label e.1) (label e.2) with left | right
    · simp [guardClause,DemandFixedImage.forbids,min_eq_left left,max_eq_right left]
    · simp [guardClause,DemandFixedImage.forbids,min_eq_right right,max_eq_left right,Clause.eval_cons,Bool.or_comm]
  simp only [guardFrame,DemandFixedImage.frame,CNF.eval,List.all_map,Function.comp_def,every]

theorem normalized_raw (f : CNF Nat) :
    MixedMasks.forms (raw f).1.width (trace (raw f).1.width (raw f).1.rows) (raw f).2 = normal f := by
  show coordinates (input (bound f) (readings f)).width
    (trace (input (bound f) (readings f)).width (input (bound f) (readings f)).rows) ++ [] = normal f
  rw [List.append_nil,CoordinateMasks.RawLift.prepares (readings_width f),normal]

theorem raw_prepares (f : CNF Nat) :
    Signatures.prepare (raw f).1 = some (trace (raw f).1.width (raw f).1.rows) :=
  CoordinateMasks.RawLift.input_prepares (readings_width f)

theorem fixed_job {f : CNF Nat} (shape : f.IsExactThreeDistinct) (many : 2 ≤ f.length) :
    DemandFixedImage.Fixed (guardFrame f,shiftedDemands f) := by
  have frameWidth : ∀ d ∈ guardFrame f,d.length ≤ 2 := by
    rw [← normal_core shape]
    exact PairMasks.Contract.core_width (normal f)
  exact DemandRelabel.fixed_transport frameWidth (guard_view f) (DemandFixedImage.fixed_of_shape shape many)

theorem certificate_ready {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (wide f).all (fun r => ExclusiveChoice.check (build (guardFrame f)) (ports r)) = true := by
  apply List.all_eq_true.mpr
  intro r used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨_,sorted,bound⟩ := demand_shape shape hx
  have narrow : ∀ d ∈ guardFrame f,d.length ≤ 2 := by
    rw [← normal_core shape]
    exact PairMasks.Contract.core_width (normal f)
  rw [CoordinateMasks.RawPacking.ports_pack sorted bound,
    DemandRelabel.check_transport (DemandFixedImage.frame_width f) narrow (guard_view f)]
  exact (ExclusiveChoice.check_exact (DemandFixedImage.frame_width f) xs).mpr
    (DemandFixedImage.exclusive_demands hx)

private theorem compile_at_entry {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (ending : CNF Nat → Demands → Option Bool) :
    ExclusiveRows.runWith ending
      (MixedMasks.forms (raw f).1.width (trace (raw f).1.width (raw f).1.rows) (raw f).2) =
        ending (guardFrame f) (shiftedDemands f) := by
  rw [normalized_raw]
  unfold ExclusiveRows.runWith ExclusiveRows.finishWith
  rw [normal_core shape,normal_residual shape]
  have okay := certificate_ready shape
  obtain ⟨short,long⟩ := compiled_shape shape
  simp only [okay,ite_true,short,long,List.append_nil]

theorem raw_prepass_refuses {f : CNF Nat} (shape : f.IsExactThreeDistinct) (many : 2 ≤ f.length) :
    DemandFunction.run (MixedMasks.forms (raw f).1.width (trace (raw f).1.width (raw f).1.rows) (raw f).2) = none :=
  (compile_at_entry shape DemandFunction.settle).trans (fixed_job shape many).2.2.2.2

theorem raw_earlier_passes_refuse {f : CNF Nat} (shape : f.IsExactThreeDistinct) (many : 2 ≤ f.length) :
    let rs := MixedMasks.forms (raw f).1.width (trace (raw f).1.width (raw f).1.rows) (raw f).2
    DemandSupport.run rs = none ∧ ExclusiveRows.run rs = none := by
  obtain ⟨_,wide,support,func,declines⟩ := fixed_job shape many
  have terminal := (DemandRelabel.settle_of_fixed support func).symm.trans declines
  change DemandSupport.terminal (guardFrame f) (shiftedDemands f) = none at terminal
  have supportRefuses : DemandSupport.settle (guardFrame f) (shiftedDemands f) = none := by
    change DemandSupport.step (build (guardFrame f)) (shiftedDemands f) = shiftedDemands f at support
    rw [DemandSupport.settle,DemandSupport.close,Function.iterate_fixed support]
    exact terminal
  have allShort : (shiftedDemands f).all DemandSupport.shortScope = false := by
    have length : (shiftedDemands f).length = f.length := by
      simp [shiftedDemands,DemandRelabel.scopes,DemandFixedImage.demands,blocks]
    have nonempty : shiftedDemands f ≠ [] := by
      intro nil
      rw [nil] at length
      simp at length
      omega
    obtain ⟨xs,rest,eq⟩ := List.exists_cons_of_ne_nil nonempty
    have here : xs ∈ shiftedDemands f := by simp [eq]
    have len : xs.length = 3 := (wide _ here).1
    apply Bool.eq_false_iff.mpr
    intro okay
    have short := List.all_eq_true.mp okay _ here
    simp [DemandSupport.shortScope,len] at short
  have exclusiveRefuses : ExclusiveRows.settle (guardFrame f) (shiftedDemands f) = none := by
    simpa only [DemandSupport.terminal,allShort,Bool.false_eq_true,ite_false] using terminal
  exact ⟨(compile_at_entry shape DemandSupport.settle).trans supportRefuses,
    (compile_at_entry shape ExclusiveRows.settle).trans exclusiveRefuses⟩

private theorem partition_values {n : Nat} {rs : System} (w : Width n rs)
    (checked : (ExclusiveRows.residual rs).all (fun r =>
      ExclusiveChoice.check (build (PairMasks.Contract.core rs)) (ports r)) = true)
    (a : Nat → Bool) :
    (∀ r ∈ rs,value r (seed n a) ≠ 2) ↔
      (PairMasks.Contract.core rs).eval a = true ∧
        (ExclusiveRows.compiled (ExclusiveRows.residual rs)).eval a = true := by
  let core := PairMasks.Contract.core rs
  let rem := ExclusiveRows.residual rs
  have small := PairMasks.Contract.core_width rs
  have row_ok {r : Row} (hr : r ∈ rem) (context : core.eval a = true) :=
    ExclusiveRows.compileRow_exact (w r (List.mem_filter.mp hr).1) a
      ((ExclusiveChoice.check_exact small _).mp (List.all_eq_true.mp checked r hr) a context)
  constructor
  · intro all
    have context := PairMasks.Contract.core_model w all
    exact ⟨context,(CNF.eval_flatMap_eq_true_iff ..).mpr
      (fun r hr => (row_ok hr context).mpr (all r (List.mem_filter.mp hr).1))⟩
  · rintro ⟨context,compiled⟩ r hr
    by_cases b : PairMasks.available r = true
    · change (PairMasks.Contract.core rs).eval a = true at context
      rw [PairMasks.Contract.core,CNF.eval_flatMap_eq_true_iff] at context
      have activeRow := context r hr
      exact (PairMasks.rowsFor_eval (w r hr) b a).mp activeRow
    · have more : r ∈ rem := List.mem_filter.mpr ⟨hr,by simp [Bool.eq_false_iff.mpr b]⟩
      exact (row_ok more context).mp ((CNF.eval_flatMap_eq_true_iff ..).mp compiled r more)

theorem raw_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    Sat (raw f) ↔ DemandFixedImage.Satisfiable (DemandFixedImage.encode f) := by
  have w : Width (raw f).1.width (raw f).1.rows := CoordinateMasks.RawLift.raw_width (readings_width f)
  have feasible := CoordinateMasks.RawLift.input_feasible (readings_width f)
  have eq := MixedMasks.forms_exact (q := raw f) w feasible (by simp [raw,Eligible])
  rw [← eq,normalized_raw]
  have normalizedWidth : Width (raw f).1.width (normal f) := by
    rw [← normalized_raw]
    exact MixedMasks.forms_width (raw f).1.width (raw f).1.rows (raw f).2
  have ready : (ExclusiveRows.residual (normal f)).all (fun r =>
      ExclusiveChoice.check (build (PairMasks.Contract.core (normal f))) (ports r)) = true := by
    rw [normal_residual shape,normal_core shape]
    exact certificate_ready shape
  have pre : (∃ a : Nat → Bool,∀ r ∈ normal f,value r (seed (raw f).1.width a) ≠ 2) ↔
      DemandFixedImage.Satisfiable (guardFrame f,shiftedDemands f) := by
    apply exists_congr
    intro a
    refine (partition_values normalizedWidth ready a).trans ?_
    rw [normal_core shape,normal_residual shape]
    rw [ExclusiveRows.compiled_eval,(compiled_shape shape).1,(compiled_shape shape).2]
    simp [DemandFixedImage.Models]
  exact pre.trans (DemandRelabel.satisfiable_transport (guard_view f))

private theorem dispatch (p : Problem) {t : Signatures.Trace}
    (checked : (ModThreeDense.checks p.1 && checkSide p.1.width p.2) = true)
    (ready : Signatures.prepare p.1 = some t)
    (refused : DemandFunction.run (MixedMasks.forms p.1.width t p.2) = none) :
    DemandFunction.solve p = DemandSupport.verdict p.1.width t p.2 := by
  simp only [DemandFunction.solve,ExclusiveRows.solveWith,checked,ite_true,ready,Option.elim_some,
    DemandFunction.verdict,refused,Option.orElse_none]

theorem raw_dispatch {f : CNF Nat} (shape : f.IsExactThreeDistinct) (many : 2 ≤ f.length) :
    DemandFunction.solve (raw f) =
      DemandSupport.verdict (raw f).1.width (trace (raw f).1.width (raw f).1.rows) (raw f).2 := by
  have width : Width (raw f).1.width (raw f).1.rows := CoordinateMasks.RawLift.raw_width (readings_width f)
  have good : ModThreeDense.checks (raw f).1 = true := by
    simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using width
  have checked : (ModThreeDense.checks (raw f).1 && checkSide (raw f).1.width (raw f).2) = true :=
    Bool.and_eq_true_iff.mpr ⟨good,rfl⟩
  exact dispatch (raw f) checked (raw_prepares f) (raw_prepass_refuses shape many)

theorem reduceRaw_exact (f : CNF Nat) : Sat (reduceRaw f) ↔ f ∈ ThreeSAT :=
  (raw_exact (DemandFixedImage.normalized_shape f)).trans (DemandFixedImage.reduce_exact f)

theorem reduceRaw_dispatch (f : CNF Nat) :
    DemandFunction.solve (reduceRaw f) =
      DemandSupport.verdict (reduceRaw f).1.width (trace (reduceRaw f).1.width (reduceRaw f).1.rows) (reduceRaw f).2 :=
  raw_dispatch (DemandFixedImage.normalized_shape f) (DemandFixedImage.normalized_size f)

theorem reduceRaw_exclusive_choice_dispatch (f : CNF Nat) :
    DemandFunction.solve (reduceRaw f) =
      ExclusiveChoice.verdict (reduceRaw f).1.width (trace (reduceRaw f).1.width (reduceRaw f).1.rows)
        (reduceRaw f).2 := by
  rw [reduceRaw_dispatch,DemandSupport.verdict,ExclusiveRows.verdict]
  obtain ⟨support,plain⟩ := raw_earlier_passes_refuse (DemandFixedImage.normalized_shape f)
    (DemandFixedImage.normalized_size f)
  change DemandSupport.run (MixedMasks.forms _ _ _) = none at support
  change ExclusiveRows.run (MixedMasks.forms _ _ _) = none at plain
  rw [reduceRaw,support,Option.orElse_none,plain,Option.orElse_none]

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRawImage
