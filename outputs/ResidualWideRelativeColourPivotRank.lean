import ResidualWideRelativeColourPivotRows
import ResidualWideRelativeColourParitySlice

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph adjacent)
open Entry.Exterior (Batch Report Ready stamp)
open SharedPivot (phase pivotReport)
open SharedPivot.Condition (keep)
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)
open PhaseJoin
open AffineAbsorption (State)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1450000

def unaffected (g : Graph) (x : Nat) (b : Bool) : Names :=
  g.1.filter fun v => (v != x) && (!b || !adjacent g v x)

theorem mem_unaffected {g : Graph} {x v : Nat} {b : Bool} :
    v ∈ unaffected g x b ↔ v ∈ g.1 ∧ v ≠ x ∧ (b = false ∨ adjacent g v x = false) := by
  cases b <;> simp [unaffected]

private theorem chosen_colours (g : Graph) (x : Nat) (i : Color) (value : Bool) :
    ∃ choose : Nat → Color,∀ v,PivotAllows g x i value v (choose v) := by
  obtain ⟨c,hc⟩ : ∃ c : Color,c ≠ i := by
    by_cases off : (0 : Color) = i
    · exact ⟨1,by rw [← off]; decide⟩
    · exact ⟨0,off⟩
  refine ⟨fun v => if v = x ∧ value = true then i else c,fun v => ?_⟩
  by_cases eq : v = x
  · subst v
    cases value <;> simp [pivot_allows_same,Ne.symm hc]
  · cases value
    · simpa [eq] using (pivot_allows_other_false (g := g) (i := i) (c := c) eq)
    · simpa [eq,pivot_allows_other_true eq] using (fun _ : adjacent g v x = true => hc)

private theorem pivot_report_scope {code : Nat ↪ Nat} {batch : Batch} {r : Report} {v : Nat} {b : Names}
    (ready : Ready batch) (hr : r ∈ batch.2) (shape : DataAt code r.2.2 v b) (n : Nat) (value : Bool) :
    (pivotReport batch n value r).1 ⊆ (scope v).map code := by
  intro y hy
  have old : y ∈ r.1 := (List.mem_filter.mp hy).1
  rw [report_scope ready hr shape] at old
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp old
  exact List.mem_map_of_mem ((shape.1 z).mp hz)

private theorem compiled_at_stamp {r : Report} {s : State} (hit : Entry.compileReport r = some s)
    {a : Nat → Bool} (yes : stamp r.1 a ∈ r.2.2) : s.1.Holds a := by
  have fits := WideRelativeCompletion.compile_fits hit
  have test := fits.2.2.1 (Entry.word (stamp r.1 a)) (List.mem_map_of_mem yes)
  have model := (WideRelativeCompletion.check_exact ..).mp test
  intro e he
  refine (equation_agrees (a := SameScopeTrim.value r.1 (Entry.word (stamp r.1 a))) (b := a) ?_).mp (model.1 e he)
  intro n hn
  have used : n ∈ r.1 := fits.2.1.1 e he hn
  have atIndex := List.getElem?_idxOf used
  simp [stamp,Entry.word,List.map_map,SameScopeTrim.value,List.getElem?_map,atIndex]

private theorem pivot_parts {batch : Batch} (ready : Ready batch) (n : Nat) (value : Bool) {s : State}
    (hit : Entry.assemble (phase batch n value) = some s) (a : Nat → Bool) :
    s.1.Holds a ↔ ∀ r ∈ batch.2,∀ p, Entry.compileReport (pivotReport batch n value r) = some p → p.1.Holds a := by
  obtain ⟨_,rfl⟩ := assemble_parts hit
  change AffineSystem.Holds (((phase batch n value).2.filterMap Entry.compileReport).flatMap Prod.fst) a ↔ _
  rw [SharedPivot.pivot_reports_are_mapped ready,List.filterMap_map]
  constructor
  · intro all r hr p wrote e he
    exact all e (List.mem_flatMap.mpr ⟨p,List.mem_filterMap.mpr ⟨r,hr,wrote⟩,he⟩)
  · intro all e he
    obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp he
    obtain ⟨r,hr,wrote⟩ := List.mem_filterMap.mp hp
    exact all r hr p wrote e used

private theorem stamp_conditioned {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hr : r ∈ batch.2)
    {v x : Nat} {b d : Names} (shape : DataAt code r.2.2 v b) (pivotShape : SameNames d x)
    {i c : Color} {value : Bool} (allowed : PivotAllows g x i value v c) {a : Nat → Bool}
    (read : ∀ e : Color,a (code (key v e)) = (e == c)) :
    let t := pivotReport batch (pivotKey code x i) value r
    stamp t.1 a ∈ t.2.2 := by
  have original : stamp r.1 a = stampAt code b v c := by
    rw [report_scope ready hr shape]
    simp only [stamp,stampAt,Clause.relabel,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro n hn
    obtain ⟨e,rfl⟩ := scope_mem.mp ((shape.1 n).mp hn)
    apply congrArg (code (key v e),·)
    rw [read e]
    simp [one,key_eq]
  dsimp only
  apply (pivot_positive_exact good ready reports hr shape pivotShape i value _).mpr
  refine ⟨c,allowed,?_⟩
  rw [← original]
  simp [pivotReport,SharedPivot.Condition.trimmed,keep,stamp,List.filter_map,Function.comp_def]

theorem assembled_pivot_slice {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    (i : Color) (value : Bool) {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s) :
    ∃ base : Nat → Bool, ParitySlice code (unaffected g x value) base s.1 ∧
      ∀ a,s.1.Holds a → (parityBoard code (unaffected g x value,[])).Holds a := by
  let n := pivotKey code x i
  let vertices := unaffected g x value
  obtain ⟨d,_,b,pivot⟩ := reports.covers x hx
  obtain ⟨choose,allowed⟩ := chosen_colours g x i value
  obtain ⟨base,read,_⟩ := lift_bits code (fun v c => c == choose v) (fun _ => false)
  have affineAt {v : Nat} (hv : v ∈ vertices) {r : Report} (hr : r ∈ batch.2) {names : Names}
      (shape : DataAt code r.2.2 v names) {p : State} (wrote : Entry.compileReport (pivotReport batch n value r) = some p)
      (a : Nat → Bool) : p.1.Holds a ↔ (taggedEquation code v).Holds a := by
    obtain ⟨_,apart,still⟩ := mem_unaffected.mp hv
    obtain ⟨q,compiled,exact_⟩ := pivot_unaffected_affine good ready reports hr shape pivot.1 i value apart still
    cases Option.some.inj (wrote.symm.trans compiled)
    exact exact_ a
  have fromBoard (a : Nat → Bool) (whole : s.1.Holds a) : (parityBoard code (vertices,[])).Holds a := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨chosen,hd,names,shape⟩ := reports.covers v (mem_unaffected.mp hv).1
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hd
    have present : pivotReport batch n value r ∈ (phase batch n value).2 := by
      rw [SharedPivot.pivot_reports_are_mapped ready]
      exact List.mem_map_of_mem hr
    have compiled := (assemble_parts hit).1
    obtain ⟨p,wrote⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp compiled _ (List.mem_map_of_mem present))
    exact (affineAt hv hr (eq.symm ▸ shape) wrote a).mp ((pivot_parts ready n value hit a).mp whole r hr p wrote)
  refine ⟨base,?_,fromBoard⟩
  intro a
  let w := splice (colourSites code vertices) base a
  have compare : (parityBoard code (vertices,[])).Holds w ↔ (parityBoard code (vertices,[])).Holds a :=
    board_agrees (fun y used => by simp [w,splice,used])
  refine ⟨fun all => compare.mp (fromBoard w all),fun correct => ?_⟩
  apply (pivot_parts ready n value hit w).mpr
  intro r hr p wrote
  obtain ⟨v,_,names,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
  by_cases hv : v ∈ vertices
  · exact (affineAt hv hr shape wrote w).mpr ((compare.mpr correct) _ (List.mem_map_of_mem hv))
  · have baseFits : p.1.Holds base := compiled_at_stamp wrote
      (stamp_conditioned good ready reports hr shape pivot.1 (allowed v) (read v))
    intro e he
    apply (equation_agrees (a := base) (b := w) ?_).mp (baseFits e he)
    intro y hy
    have local_ := (WideRelativeCompletion.compile_fits wrote).2.1.1 e he hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (pivot_report_scope ready hr shape n value local_)
    obtain ⟨c,rfl⟩ := scope_mem.mp hz
    have off : code (key v c) ∉ colourSites code vertices := fun seen => hv ((colour_sites_key ..).mp seen)
    simp [w,splice,off]

theorem pivot_exterior_key {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {v x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hv : v ∈ g.1)
    (i c : Color) (value : Bool) (notHeld : code (key v c) ≠ pivotKey code x i) :
    code (key v c) ∈ (phase batch (pivotKey code x i) value).1.vars := by
  let n := pivotKey code x i
  obtain ⟨u,_,w,_,z,_,different,_,_,vu,vw,_⟩ := good.neighbors v hv
  have other : ∃ y,y ≠ x ∧ adjacent g v y = true := by
    by_cases h : u = x
    · exact ⟨w,fun eq => different (h.trans eq.symm),vw⟩
    · exact ⟨u,h,vu⟩
  obtain ⟨y,apart,vy⟩ := other
  have notThere : code (key y c) ≠ n := fun h => apart (key_eq.mp (code.injective h)).1
  rw [SharedPivot.phase_to_restriction ready]
  change code (key v c) ∈ (batch.1.restrict n value).vars
  have take {e : Edge} (he : e ∈ g.2) (h₁ : code (key e.1 c) ≠ n) (h₂ : code (key e.2 c) ≠ n)
      (contains : (code (key v c),false) ∈ Clause.relabel code (forbid e c)) :
      code (key v c) ∈ (batch.1.restrict n value).vars := by
    let row := Clause.relabel code (forbid e c)
    have before : row ∈ batch.1 := reports.frame.symm ▸ List.mem_map_of_mem (outside_used he c)
    have excluded (b : Bool) : (n,b) ∉ row := by
      intro seen
      change (n,b) ∈ [(code (key e.1 c),false),(code (key e.2 c),false)] at seen
      rcases List.mem_pair.mp seen with left | right
      · exact h₁ (congrArg Prod.fst left).symm
      · exact h₂ (congrArg Prod.fst right).symm
    have fixed : row.filter (· ≠ (n,!value)) = row :=
      List.filter_eq_self.mpr (fun l hl => decide_eq_true (fun eq => excluded _ (eq ▸ hl)))
    exact CNF.mem_vars.mpr ⟨row,CNF.mem_restrict.mpr ⟨row,before,excluded _,fixed⟩,false,contains⟩
  rcases (adjacent_iff ..).mp vy with h | h
  · exact take h notHeld notThere List.mem_cons_self
  · exact take h notThere notHeld (List.mem_cons_of_mem _ List.mem_cons_self)

theorem assembled_pivot_project_slice {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    (i : Color) (value : Bool) {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s) :
    ∃ base : Nat → Bool, ParitySlice code (unaffected g x value) base (AffineRelativeBasis.project s).1 := by
  obtain ⟨base,slice,implied⟩ := assembled_pivot_slice good ready reports hx i value hit
  refine ⟨base,slice_project slice ?_ implied⟩
  intro n hn
  obtain ⟨v,hv,site⟩ := List.mem_flatMap.mp hn
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp site
  obtain ⟨c,rfl⟩ := scope_mem.mp hp
  obtain ⟨used,away,_⟩ := mem_unaffected.mp hv
  have seen := pivot_exterior_key good ready reports used i c value (fun eq => away (key_eq.mp (code.injective eq)).1)
  obtain ⟨row,hr,b,hl⟩ := CNF.mem_vars.mp seen
  exact CNF.mem_vars.mpr ⟨row,assembled_exterior_subset hit hr,b,hl⟩

theorem assembled_pivot_rank_lower {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    (i : Color) (value : Bool) {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s) :
    (unaffected g x value).length ≤ s.1.length ∧
    (unaffected g x value).length ≤ (Packets.separate (AffineRelativeBasis.project s)).1.length := by
  have unique : (unaffected g x value).Nodup := good.vertices_unique.filter _
  obtain ⟨_,original,_⟩ := assembled_pivot_slice good ready reports hx i value hit
  obtain ⟨_,projected⟩ := assembled_pivot_project_slice good ready reports hx i value hit
  exact ⟨parity_slice_rank unique original,parity_slice_rank unique (separate_preserves_slice projected)⟩

theorem assembled_pivot_budget_rejects {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x k : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    (i : Color) (value : Bool) {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s)
    (over : k < (unaffected g x value).length) : AffineRelativeBasis.solveBudget k s = none ∧
    AffineRelativeBasis.solveBudget k (Packets.separate (AffineRelativeBasis.project s)) = none := by
  have refuse (p : State) (rows : k < p.1.length) : AffineRelativeBasis.solveBudget k p = none := by
    cases h : AffineRelativeBasis.solveBudget k p with
    | none => rfl
    | some _ => exact (Nat.not_le_of_lt rows ((AffineRelativeBasis.solveBudget_domain k p).mp (by simp [h])).1).elim
  obtain ⟨before,after⟩ := assembled_pivot_rank_lower good ready reports hx i value hit
  exact ⟨refuse _ (over.trans_le before),refuse _ (over.trans_le after)⟩

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
