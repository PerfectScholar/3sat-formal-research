import ResidualWideRelativeColourPaddedPivotRank

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph adjacent)
open Entry.Exterior (Batch Report Ready)
open SharedPivot (phase pivotReport)
open SharedPivot.Condition (keep)
open AffineAbsorption (State)
open PhaseJoin PhaseJoin.Cofactor
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1400000

private theorem site_tag {code : Nat ↪ Nat} {v y : Nat} (h : y ∈ (scope v).map code) :
    ∃ c : Color,y = code (key v c) := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  obtain ⟨c,rfl⟩ := scope_mem.mp hw
  exact ⟨c,rfl⟩

private theorem phase_report_site {code : Nat ↪ Nat} {g : Graph} {batch : Batch} (ready : Ready batch)
    (reports : ReportsAt code g batch) {n : Nat} {b : Bool} {t : Report} (used : t ∈ (phase batch n b).2) :
    ∃ v ∈ g.1,t.1 ⊆ (scope v).map code ∧ n ∉ t.1 := by
  rw [SharedPivot.pivot_reports_are_mapped ready] at used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨v,hv,names,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
  refine ⟨v,hv,?_,?_⟩
  · intro y hy
    have before : y ∈ r.1 := (List.mem_filter.mp hy).1
    rw [report_scope ready hr shape] at before
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp before
    exact List.mem_map_of_mem ((shape.1 z).mp hz)
  · simp [pivotReport,SharedPivot.Condition.trimmed]

private theorem phase_affine_site {code : Nat ↪ Nat} {g : Graph} {batch : Batch} (ready : Ready batch)
    (reports : ReportsAt code g batch) {n : Nat} {b : Bool} {s : State}
    (hit : Entry.assemble (phase batch n b) = some s) {e : AffineEquation Nat} (he : e ∈ s.1) :
    ∃ v ∈ g.1,e.vars ⊆ (scope v).map code ∧ n ∉ e.vars := by
  obtain ⟨_,rfl⟩ := assemble_parts hit
  obtain ⟨piece,hp,row⟩ := List.mem_flatMap.mp he
  obtain ⟨t,ht,wrote⟩ := List.mem_filterMap.mp hp
  obtain ⟨v,hv,with_,apart⟩ := phase_report_site ready reports ht
  have local_ := (WideRelativeCompletion.compile_fits wrote).2.1.1 e row
  exact ⟨v,hv,fun _ h => with_ (local_ h),fun h => apart (local_ h)⟩

theorem phase_labels_in_binary {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) {i : Color} {b : Bool} {s : State}
    (hit : Entry.assemble (phase batch (pivotKey code x i) b) = some s) : XORSAT.labels s.1 ⊆ s.2.vars := by
  intro y used
  obtain ⟨e,he,hy⟩ := XORSAT.mem_labels.mp used
  obtain ⟨v,hv,site,apart⟩ := phase_affine_site ready reports hit he
  have notHeld : y ≠ pivotKey code x i := fun eq => apart (eq ▸ hy)
  obtain ⟨c,rfl⟩ := site_tag (site hy)
  obtain ⟨r,hr,d,hl⟩ := CNF.mem_vars.mp (pivot_exterior_key good ready reports hv i c b notHeld)
  exact CNF.mem_vars.mpr ⟨r,assembled_exterior_subset hit hr,d,hl⟩

theorem phase_project_no_hidden {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) {i : Color} {b : Bool} {s : State}
    (hit : Entry.assemble (phase batch (pivotKey code x i) b) = some s) : AffineAbsorption.hidden (s,[]) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro y hy
  have live := phase_labels_in_binary good ready reports hit hy
  simp [live]

private theorem coefficient_zero {ns : Names} {n : Nat} (out : n ∉ ns) : XORSAT.coefficient ns n = false := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    have other : x ≠ n := fun eq => out (eq ▸ List.mem_cons_self)
    have absent : n ∉ xs := fun h => out (List.mem_cons_of_mem _ h)
    change Decidable.decide (x = n) + XORSAT.coefficient xs n = false
    simp only [other,decide_false,ih absent]
    rfl

theorem exposed_phase_affine_site {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) {i : Color} {b : Bool} {s : State}
    (hit : Entry.assemble (phase batch (pivotKey code x i) b) = some s)
    {e : AffineEquation Nat} (he : e ∈ (Repair.expose s).1) :
    ∃ v ∈ g.1,e.vars ⊆ (scope v).map code ∧ pivotKey code x i ∉ e.vars := by
  change e ∈ AffineRows.project s.1 (AffineAbsorption.hidden (s,[])) at he
  rw [phase_project_no_hidden good ready reports hit] at he
  change e ∈ AffineRows.normalize (XORSAT.labels s.1) s.1 at he
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_dedup.mp he)).1
  obtain ⟨v,hv,site,apart⟩ := phase_affine_site ready reports hit used
  have sub : (List.filter (fun n => XORSAT.coefficient old.vars n) (XORSAT.labels s.1)) ⊆ old.vars := by
    intro n hn
    by_contra off
    exact Bool.false_ne_true ((coefficient_zero off).symm.trans (List.mem_filter.mp hn).2)
  exact ⟨v,hv,fun _ h => site (sub h),fun h => apart (sub h)⟩

private theorem oriented_colour_names {code : Nat ↪ Nat} {g : Graph} (good : Frame g) {r : Clause Nat}
    (used : r ∈ (exterior g).relabel code) {l : Literal Nat} (hl : l ∈ r) : ∃ v ∈ g.1,∃ c : Color,l.1 = code (key v c) := by
  obtain ⟨old,prior,rfl⟩ := List.mem_map.mp used
  obtain ⟨e,he,c,rfl⟩ := outside_data prior
  obtain ⟨left,right⟩ := good.edges_scoped e he
  change l ∈ [(code (key e.1 c),false),(code (key e.2 c),false)] at hl
  rcases List.mem_pair.mp hl with rfl | rfl
  · exact ⟨e.1,left,c,rfl⟩
  · exact ⟨e.2,right,c,rfl⟩

theorem exposed_phase_names {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) {i : Color} {b : Bool} {s : State}
    (hit : Entry.assemble (phase batch (pivotKey code x i) b) = some s) {n : Nat}
    (used : n ∈ (MixedComponents.scaffold (Repair.expose s)).vars) :
    ∃ v ∈ g.1,∃ c : Color,n = code (key v c) ∧ n ≠ pivotKey code x i := by
  obtain ⟨r,hr,d,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with binary | affine
  · obtain ⟨_,equality⟩ := assemble_parts hit
    rw [equality] at binary
    rcases List.mem_append.mp binary with outside | inside
    · rw [SharedPivot.phase_to_restriction ready] at outside
      change r ∈ batch.1.restrict (pivotKey code x i) b at outside
      have notHeld : n ≠ pivotKey code x i := CNF.fst_ne_of_mem_restrict outside hl
      obtain ⟨old,seen,_,rfl⟩ := CNF.mem_restrict.mp outside
      obtain ⟨v,hv,c,tag⟩ := oriented_colour_names good (reports.frame ▸ seen) (List.mem_filter.mp hl).1
      exact ⟨v,hv,c,tag,notHeld⟩
    · obtain ⟨local_,printed,row⟩ := List.mem_flatMap.mp inside
      obtain ⟨t,ht,wrote⟩ := List.mem_filterMap.mp printed
      obtain ⟨v,hv,scope_,apart⟩ := phase_report_site ready reports ht
      have live : n ∈ t.1 := ((WideRelativeCompletion.compile_fits wrote).2.1.2 r row).2 _ hl
      obtain ⟨c,tag⟩ := site_tag (scope_ live)
      exact ⟨v,hv,c,tag,fun eq => apart (eq ▸ live)⟩
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp affine
    obtain ⟨v,hv,site,apart⟩ := exposed_phase_affine_site good ready reports hit he
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hl
    have named : y = n := congrArg Prod.fst eq
    have live : n ∈ e.vars := named ▸ hy
    obtain ⟨c,tag⟩ := site_tag (site live)
    exact ⟨v,hv,c,tag,fun eq => apart (eq ▸ live)⟩

theorem exposed_phase_together_old {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x u v : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) {i : Color} {value : Bool} {s : State}
    (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s)
    (paired : Together (MixedComponents.scaffold (Repair.expose s)) u v) : Together (Components.scaffold batch) u v := by
  have old := scaffold_colour_data good ready reports
  have within {w : Nat} (hw : w ∈ g.1) (l : u ∈ (scope w).map code) (r : v ∈ (scope w).map code) :
      Together (Components.scaffold batch) u v := by
    obtain ⟨a,rfl⟩ := site_tag l
    obtain ⟨b,rfl⟩ := site_tag r
    exact old.within w hw a b
  obtain ⟨r,hr,⟨a,ha⟩,⟨b,hb⟩⟩ := paired
  rcases List.mem_append.mp hr with binary | affine
  · obtain ⟨_,equality⟩ := assemble_parts hit
    rw [equality] at binary
    rcases List.mem_append.mp binary with outside | inside
    · rw [SharedPivot.phase_to_restriction ready] at outside
      change r ∈ batch.1.restrict (pivotKey code x i) value at outside
      obtain ⟨base,prior,_,rfl⟩ := CNF.mem_restrict.mp outside
      exact ⟨base,List.mem_append_left _ prior,⟨a,(List.mem_filter.mp ha).1⟩,⟨b,(List.mem_filter.mp hb).1⟩⟩
    · obtain ⟨local_,printed,row⟩ := List.mem_flatMap.mp inside
      obtain ⟨t,ht,wrote⟩ := List.mem_filterMap.mp printed
      obtain ⟨w,hw,scope_,_⟩ := phase_report_site ready reports ht
      have scopedRow := ((WideRelativeCompletion.compile_fits wrote).2.1.2 r row).2
      exact within hw (scope_ (scopedRow _ ha)) (scope_ (scopedRow _ hb))
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp affine
    obtain ⟨w,hw,site,_⟩ := exposed_phase_affine_site good ready reports hit he
    obtain ⟨left,hl,ea⟩ := List.mem_map.mp ha
    obtain ⟨right,hr,eb⟩ := List.mem_map.mp hb
    have eqL : left = u := congrArg Prod.fst ea
    have eqR : right = v := congrArg Prod.fst eb
    exact within hw (site (eqL ▸ hl)) (site (eqR ▸ hr))

theorem phase_cross_colour {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x u v : Nat}
    (ready : Ready batch) (reports : ReportsAt code g batch) {i c : Color} {b : Bool} {s : State}
    (hit : Entry.assemble (phase batch (pivotKey code x i) b) = some s) (adjacent_ : adjacent g u v = true)
    (left : code (key u c) ≠ pivotKey code x i) (right : code (key v c) ≠ pivotKey code x i) :
    Together (MixedComponents.scaffold (Repair.expose s)) (code (key u c)) (code (key v c)) := by
  let n := pivotKey code x i
  have keepRow {e : Edge} (used : e ∈ g.2) (h₁ : code (key e.1 c) ≠ n) (h₂ : code (key e.2 c) ≠ n) :
      Clause.relabel code (forbid e c) ∈ MixedComponents.scaffold (Repair.expose s) := by
    apply List.mem_append_left
    apply assembled_exterior_subset hit
    rw [SharedPivot.phase_to_restriction ready]
    change Clause.relabel code (forbid e c) ∈ batch.1.restrict n b
    let row := Clause.relabel code (forbid e c)
    have before : row ∈ batch.1 := reports.frame.symm ▸ List.mem_map_of_mem (outside_used used c)
    have absent (d : Bool) : (n,d) ∉ row := by
      intro seen
      change (n,d) ∈ [(code (key e.1 c),false),(code (key e.2 c),false)] at seen
      rcases List.mem_pair.mp seen with a | a
      · exact h₁ (congrArg Prod.fst a).symm
      · exact h₂ (congrArg Prod.fst a).symm
    have fixed : row.filter (· ≠ (n,!b)) = row :=
      List.filter_eq_self.mpr (fun l hl => decide_eq_true (fun eq => absent _ (eq ▸ hl)))
    exact CNF.mem_restrict.mpr ⟨row,before,absent _,fixed⟩
  rcases (adjacent_iff ..).mp adjacent_ with h | h
  · exact ⟨_,keepRow h left right,⟨false,List.mem_cons_self⟩,⟨false,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  · exact ⟨_,keepRow h right left,⟨false,List.mem_cons_of_mem _ List.mem_cons_self⟩,⟨false,List.mem_cons_self⟩⟩

theorem parity_flip_witness (code : Nat ↪ Nat) (vertices : Names) (v : Nat) :
    ∃ a b : Nat → Bool,(parityBoard code (vertices,[])).Holds a ∧ ¬ (taggedEquation code v).Holds b ∧
      ∀ n ≠ code (key v 0), a n = b n := by
  let bits (_ : Nat) (c : Color) := c == 0
  let changed (u : Nat) (c : Color) := (u != v) && bits u c
  obtain ⟨a,read,outside⟩ := lift_bits code bits (fun _ => false)
  obtain ⟨b,badRead,badOutside⟩ := lift_bits code changed (fun _ => false)
  refine ⟨a,b,?_,?_,?_⟩
  · intro e he
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp he
    change ([a (code (key w 0)),a (code (key w 1)),a (code (key w 2))] : List Bool).sum = true
    rw [read,read,read]
    decide
  · change ([b (code (key v 0)),b (code (key v 1)),b (code (key v 2))] : List Bool).sum ≠ true
    simp [badRead,changed,Bool.zero_eq_false]
  · intro n off
    by_cases named : ∃ w d,n = code (key w d)
    · obtain ⟨w,d,rfl⟩ := named
      by_cases equal : w = v
      · subst w
        have other : d ≠ 0 := fun h => off (congrArg (fun c : Color => code (key v c)) h)
        simp [read,badRead,changed,bits,other]
      · simp [read,badRead,changed,bits,equal]
    · rw [outside _ named,badOutside _ named]

theorem parity_slice_labels_lower {code : Nat ↪ Nat} {vertices : Names} {base : Nat → Bool} {rows : XORSAT.System}
    (unique : vertices.Nodup) (slice : ParitySlice code vertices base rows) : vertices.length ≤ (XORSAT.labels rows).length := by
  let tag (v : Nat) := code (key v 0)
  have inj : Function.Injective tag := fun _ _ eq => (key_eq.mp (code.injective eq)).1
  have sub : vertices.map tag ⊆ XORSAT.labels rows := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
    by_contra absent
    obtain ⟨a,b,valid,fault,agrees⟩ := parity_flip_witness code vertices v
    apply fault
    have fit : rows.Holds (splice (colourSites code vertices) base b) := by
      intro e he
      have old := (slice a).mpr valid e he
      refine (equation_agrees (a := splice (colourSites code vertices) base a) ?_).mp old
      intro y hy
      have away : y ≠ tag v := fun eq => absent (XORSAT.mem_labels.mpr ⟨e,he,eq ▸ hy⟩)
      by_cases inside : y ∈ colourSites code vertices <;> simp [splice,inside,agrees y away]
    exact (slice b).mp fit _ (List.mem_map_of_mem (f := taggedEquation code) hv)
  simpa only [List.length_map] using (unique.map inj).length_le_of_subset sub

theorem parity_slice_has_wide {code : Nat ↪ Nat} {vertices : Names} {base : Nat → Bool} {rows : XORSAT.System}
    (present : vertices ≠ []) (slice : ParitySlice code vertices base rows) : ∃ e ∈ rows, 2 < e.vars.length := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ present
  obtain ⟨_,b,_,fault,_⟩ := parity_flip_witness code vertices v
  by_contra no
  apply fault
  have fit : rows.Holds (splice (colourSites code vertices) base b) := by
    intro e he
    have small : e.vars.length ≤ 2 := Nat.le_of_not_gt (fun wide => no ⟨e,he,wide⟩)
    obtain ⟨w,holds,agrees⟩ := parity_board_extends_two code (vertices,[]) small b
    refine (equation_agrees (a := splice (colourSites code vertices) base w) ?_).mp ((slice w).mpr holds e he)
    intro y hy
    by_cases inside : y ∈ colourSites code vertices <;> simp [splice,inside,agrees y hy]
  exact (slice b).mp fit _ (List.mem_map_of_mem (f := taggedEquation code) hv)

theorem exposed_phase_full_site {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    {i : Color} {b : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) b) = some s)
    {v : Nat} (hv : v ∈ unaffected g x b) : ∃ e ∈ (Repair.expose s).1,(scope v).map code ⊆ e.vars := by
  classical
  let vertices := unaffected g x b
  obtain ⟨base,slice⟩ := assembled_pivot_project_slice good ready reports hx i b hit
  obtain ⟨a,fault,valid,violates,agrees⟩ := parity_flip_witness code vertices v
  have rejecting : ¬ (Repair.expose s).1.Holds (splice (colourSites code vertices) base fault) :=
    fun hf => violates ((slice fault).mp hf _ (List.mem_map_of_mem (f := taggedEquation code) hv))
  obtain ⟨e,he,rejects⟩ : ∃ e ∈ (Repair.expose s).1,¬ e.Holds (splice (colourSites code vertices) base fault) := by
    by_contra missing
    exact rejecting (fun e he => Classical.byContradiction fun h => missing ⟨e,he,h⟩)
  obtain ⟨u,_,local_,_⟩ := exposed_phase_affine_site good ready reports hit he
  have same : u = v := by
    by_contra different
    apply rejects
    refine (equation_agrees (a := splice (colourSites code vertices) base a) ?_).mp ((slice a).mpr valid e he)
    intro n hn
    obtain ⟨c,rfl⟩ := site_tag (local_ hn)
    have ne : code (key u c) ≠ code (key v 0) := fun eq => different (key_eq.mp (code.injective eq)).1
    by_cases used : code (key u c) ∈ colourSites code vertices <;> simp [splice,used,agrees _ ne]
  subst u
  have wide : ¬ e.vars.length ≤ 2 := by
    intro small
    obtain ⟨w,fit,read⟩ := parity_board_extends_two code (vertices,[]) small fault
    apply rejects
    refine (equation_agrees (a := splice (colourSites code vertices) base w) ?_).mp ((slice w).mpr fit e he)
    intro n hn
    by_cases used : n ∈ colourSites code vertices <;> simp [splice,used,read n hn]
  have noDup : e.vars.Nodup :=
    (XORSAT.nodup_labels s.1).sublist (AffineRows.project_board s.1 (AffineAbsorption.hidden (s,[])) e he)
  refine ⟨e,he,fun n hn => ?_⟩
  by_contra absent
  have squeezed := (List.nodup_cons.mpr ⟨absent,noDup⟩).length_le_of_subset (l₂ := (scope v).map code)
    (fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq.symm ▸ hn) (fun h => local_ h))
  simp [scope] at squeezed
  omega

theorem exposed_phase_within {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    {i : Color} {b : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) b) = some s)
    {v : Nat} (hv : v ∈ unaffected g x b) (c d : Color) :
    Together (MixedComponents.scaffold (Repair.expose s)) (code (key v c)) (code (key v d)) := by
  obtain ⟨e,used,all⟩ := exposed_phase_full_site good ready reports hx hit hv
  exact ⟨MixedComponents.rowSupport e,List.mem_append_right _ (List.mem_map_of_mem used),
    ⟨true,List.mem_map_of_mem (all (List.mem_map_of_mem (in_scope v c)))⟩,
    ⟨true,List.mem_map_of_mem (all (List.mem_map_of_mem (in_scope v d)))⟩⟩

theorem phase_binary_within {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x v : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    {i : Color} {b : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) b) = some s)
    (hv : v ∈ g.1) (away : v ≠ x) (c d : Color) :
    Together (MixedComponents.scaffold (Repair.expose s)) (code (key v c)) (code (key v d)) := by
  let n := pivotKey code x i
  have notHeld (j : Color) : code (key v j) ≠ n := fun eq => away (key_eq.mp (code.injective eq)).1
  by_cases same : c = d
  · subst d
    obtain ⟨row,hr,bit,hl⟩ := CNF.mem_vars.mp (pivot_exterior_key good ready reports hv i c b (notHeld c))
    exact ⟨row,List.mem_append_left _ (assembled_exterior_subset hit hr),⟨bit,hl⟩,⟨bit,hl⟩⟩
  obtain ⟨_,_,_,pivot⟩ := reports.covers x hx
  obtain ⟨data,hd,names,shape⟩ := reports.covers v hv
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp hd
  have actual : DataAt code r.2.2 v names := eq.symm ▸ shape
  let t := pivotReport batch n b r
  have listed : t ∈ (phase batch n b).2 := by
    rw [SharedPivot.pivot_reports_are_mapped ready]
    exact List.mem_map_of_mem hr
  obtain ⟨compiled,merge⟩ := assemble_parts hit
  obtain ⟨piece,wrote⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp compiled _ (List.mem_map_of_mem listed))
  have absent (y : Nat) (hy : y ∈ names) : code y ≠ n := by
    obtain ⟨j,rfl⟩ := scope_mem.mp ((actual.1 _).mp hy)
    exact notHeld j
  have full : t.1 = names.map code := by
    change r.1.filter (fun y => !([n].contains y)) = _
    rw [report_scope ready hr actual]
    apply List.filter_eq_self.mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    simp [absent z hz]
  let row : Clause Nat := [(code (key v c),false),(code (key v d),false)]
  have inScope (j : Color) : code (key v j) ∈ t.1 := full.symm ▸
    List.mem_map_of_mem ((actual.1 _).mpr (in_scope v j))
  have canBuild : row.length ≤ 2 ∧ ∀ l ∈ row,l.1 ∈ t.1 := by
    refine ⟨by simp [row],fun l hl => ?_⟩
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact inScope c
    · exact inScope d
  have valid : row ∈ piece.2 := by
    rw [(WideRelativeCompletion.compile_fits wrote).1]
    apply (WideRelativeCompletion.binary_clause (t := reportTable t) canBuild).mpr
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    obtain ⟨j,_,rfl⟩ := (pivot_positive_exact good ready reports hr actual pivot.1 i b p).mp hp
    have kept : keep [n] (stampAt code names v j) = stampAt code names v j := by
      apply List.filter_eq_self.mpr
      intro l hl
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
      simp [absent y hy]
    have stampWord : Entry.word (stampAt code names v j) = (names.map code).map (fun y => y == code (key v j)) := by
      simp only [Entry.word,stampAt,Entry.Exterior.stamp,Clause.relabel,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro y _
      simp [one,code.injective.eq_iff]
    rw [kept,stampWord]
    have read (k : Color) : SameScopeTrim.value (reportTable t).1 ((names.map code).map (fun y => y == code (key v j)))
        (code (key v k)) = (k == j) := by
      change SameScopeTrim.value t.1 _ _ = _
      have atIndex := List.getElem?_idxOf (inScope k)
      rw [full] at atIndex ⊢
      simp only [SameScopeTrim.value,List.getElem?_map,atIndex,Option.map_some,Option.getD_some]
      apply Bool.eq_iff_iff.mpr
      simp [code.injective.eq_iff,key_eq]
    simp only [row,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,read]
    by_cases h : c = j
    · have off : d ≠ j := fun eq => same (h.trans eq.symm)
      simp [h,off]
    · simp [h]
  have inBinary : row ∈ s.2 := by
    rw [merge]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨piece,List.mem_filterMap.mpr ⟨t,listed,wrote⟩,valid⟩)
  exact ⟨row,List.mem_append_left _ inBinary,⟨false,List.mem_cons_self⟩,⟨false,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
