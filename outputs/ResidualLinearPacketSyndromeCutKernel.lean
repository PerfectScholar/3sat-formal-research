import ResidualLinearPacketSyndromeCutKernelCore
import ResidualLinearPacketSyndromeClosedShape
import AffineConditionalSyndromeShortDense

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome.SpanQuotient
open scoped BigOperators

set_option maxHeartbeats 2900000

structure MarkedRow where
  menu : Menu
  pair : DensePair.Pair

def endpoints (r : MarkedRow) : List Edge := [r.menu.1.1,r.menu.2.1]

def support (rs : List MarkedRow) : List Edge := rs.flatMap endpoints

def unmark (t : Bits) (rs : List MarkedRow) : Mixed := (t,rs.map MarkedRow.pair,[])

def tracksRow (t : Bits) (cols : Edge → Bits) (r : MarkedRow) : Prop :=
  (∀ w, w ∈ r.pair.1 ↔ w ∈ [zeroWord t,cols r.menu.1.1,cols r.menu.2.1]) ∧
    r.pair.2 = [zeroWord t]

structure Tracks (t : Bits) (rs : List MarkedRow) (cols : Edge → Bits) : Prop where
  distinct : (support rs).Nodup
  rows : ∀ r ∈ rs, tracksRow t cols r
  cut : Presents (support rs) (fun e => ofList t.length (cols e))

private theorem support_menus (rs : List MarkedRow) :
    support rs = allEdges (rs.map MarkedRow.menu) := by
  simp only [support,allEdges,List.flatMap_map]
  rfl

private theorem span_intro {m : Nat} {ws : Options} {s : Submodule Bool (BitString m)}
    (each : ∀ w ∈ ws, ofList m w ∈ s) : span m ws ≤ s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact each _ (List.getElem_mem i.isLt)

private theorem neutral_choices (t : Bits) {bs : Blocks} (neutral : ∀ b ∈ bs,zeroWord t ∈ b) :
    0 ∈ Closure.Algebra.choices t.length bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    refine ⟨zeroWord t,neutral b List.mem_cons_self,0,ih (fun a ha => neutral a (List.mem_cons_of_mem _ ha)),?_⟩
    rw [read_zero,zero_add]

private theorem single_choice (t : Bits) {bs : Blocks} (neutral : ∀ b ∈ bs,zeroWord t ∈ b)
    {w : Bits} (used : w ∈ bs.flatten) : ofList t.length w ∈ Closure.Algebra.choices t.length bs := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.flatten_cons,List.mem_append] at used
    have tail : ∀ a ∈ bs,zeroWord t ∈ a := fun a ha => neutral a (List.mem_cons_of_mem _ ha)
    rcases used with head | later
    · exact ⟨w,head,0,neutral_choices t tail,add_zero _⟩
    · exact ⟨zeroWord t,neutral b List.mem_cons_self,_,ih tail later,by rw [read_zero,zero_add]⟩

private theorem unpack_member {rs : List MarkedRow} {b : Options}
    (used : b ∈ DensePair.unpack (rs.map MarkedRow.pair)) :
    ∃ r ∈ rs, b = r.pair.1 ∨ b = r.pair.2 := by
  obtain ⟨p,hp,side⟩ := List.mem_flatMap.mp used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact ⟨r,hr,by simpa only [List.mem_cons,List.not_mem_nil,or_false] using side⟩

private theorem unpack_first {rs : List MarkedRow} {r : MarkedRow} (used : r ∈ rs) :
    r.pair.1 ∈ DensePair.unpack (rs.map MarkedRow.pair) :=
  List.mem_flatMap.mpr ⟨r.pair,List.mem_map_of_mem used,List.mem_cons_self⟩

private theorem unpack_neutral {t : Bits} {rs : List MarkedRow} {cols : Edge → Bits}
    (tracks : ∀ r ∈ rs, tracksRow t cols r) :
    ∀ b ∈ DensePair.unpack (rs.map MarkedRow.pair), zeroWord t ∈ b := by
  intro b used
  obtain ⟨r,hr,rfl | rfl⟩ := unpack_member used
  · exact ((tracks r hr).1 _).mpr List.mem_cons_self
  · rw [(tracks r hr).2]
    exact List.mem_singleton_self _

private theorem shift_in_span (t : Bits) (ps : List DensePair.Pair)
    (dense : ∀ p ∈ ps,DensePair.dense t.length p = true)
    (neutral : ∀ b ∈ DensePair.unpack ps,zeroWord t ∈ b) :
    ((DensePair.shifts t.length ps).map (ofList t.length)).sum ∈
      span t.length (DensePair.columns t.length ps) := by
  have tested := (DensePair.all_dense_exact (z := 0) dense).mp (neutral_choices t neutral)
  simpa only [zero_add] using tested

theorem selected_span (t : Bits) (rs : List MarkedRow) (cols : Edge → Bits)
    (tracks : ∀ r ∈ rs, tracksRow t cols r)
    (dense : ∀ r ∈ rs, DensePair.dense t.length r.pair = true) :
    span t.length (DensePair.columns t.length (rs.map MarkedRow.pair)) =
      span t.length ((support rs).map cols) := by
  let ps := rs.map MarkedRow.pair
  let bs := DensePair.unpack ps
  let shift := ((DensePair.shifts t.length ps).map (ofList t.length)).sum
  let hull := span t.length (DensePair.columns t.length ps)
  let edgespan := span t.length ((support rs).map cols)
  have allDense : ∀ p ∈ ps,DensePair.dense t.length p = true := by
    intro p used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    exact dense r hr
  have neutral : ∀ b ∈ bs,zeroWord t ∈ b := unpack_neutral tracks
  have chosen (z : BitString t.length) : z ∈ Closure.Algebra.choices t.length bs ↔ z + shift ∈ hull :=
    DensePair.all_dense_exact allDense
  have shiftIn : shift ∈ hull := shift_in_span t ps allDense neutral
  have exactHull (z : BitString t.length) : z ∈ Closure.Algebra.choices t.length bs ↔ z ∈ hull :=
    (chosen z).trans (hull.add_mem_iff_left shiftIn)
  apply le_antisymm
  · intro x hx
    have source := choices_span ((exactHull x).mpr hx)
    apply (span_intro (s := edgespan) ?_) source
    intro w used
    obtain ⟨block,hb,hw⟩ := List.mem_flatten.mp used
    obtain ⟨r,hr,side⟩ := unpack_member hb
    have seen : w = zeroWord t ∨ w ∈ (support rs).map cols := by
      rcases side with rfl | rfl
      · have membrane := ((tracks r hr).1 w).mp hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at membrane
        rcases membrane with eq | rfl | rfl
        · exact Or.inl eq
        · exact Or.inr (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩))
        · exact Or.inr (List.mem_map_of_mem (List.mem_flatMap.mpr
            ⟨r,hr,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))
      · exact Or.inl (List.mem_singleton.mp ((tracks r hr).2 ▸ hw))
    rcases seen with rfl | source
    · rw [read_zero]
      exact edgespan.zero_mem
    · exact own_span _ source
  · apply span_intro
    intro v used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    obtain ⟨r,hr,atRow⟩ := List.mem_flatMap.mp he
    have present : cols e ∈ r.pair.1 := by
      apply ((tracks r hr).1 _).mpr
      have here : cols e ∈ (endpoints r).map cols := List.mem_map_of_mem atRow
      exact List.mem_cons_of_mem _ here
    apply (exactHull _).mp
    exact single_choice t neutral (List.mem_flatten.mpr ⟨r.pair.1,unpack_first hr,present⟩)

def projectRows (m : Nat) (prog : Program) (rs : List MarkedRow) : List MarkedRow :=
  rs.map (fun r => ⟨r.menu,PairClosure.projectPair m prog r.pair⟩)

private theorem projectRows_support (m : Nat) (prog : Program) (rs : List MarkedRow) :
    support (projectRows m prog rs) = support rs := by
  simp only [support,projectRows,List.flatMap_map,endpoints]
  rfl

private theorem projectRows_pair (m : Nat) (prog : Program) (rs : List MarkedRow) :
    (projectRows m prog rs).map MarkedRow.pair =
      PairClosure.projectPairs m prog (rs.map MarkedRow.pair) := by
  simp only [projectRows,PairClosure.projectPairs,List.map_map,Function.comp_def]

private theorem projected_tracksRows {t u : Bits} (width : u.length = t.length)
    {rs : List MarkedRow} {cols : Edge → Bits} (prog : Program)
    (tracks : ∀ r ∈ rs, tracksRow t cols r) :
    ∀ r ∈ projectRows t.length prog rs, tracksRow u (fun e => applyProgram t.length prog (cols e)) r := by
  intro r used
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp used
  have h := tracks old ho
  let f := applyProgram t.length prog
  have z : f (zeroWord t) = zeroWord u := by
    simpa only [f,zeroWord,width] using (PairClosure.apply_zero t.length prog)
  constructor
  · intro w
    change w ∈ (old.pair.1.map f).eraseDupsBy (fun a b => decide (a = b)) ↔
      w ∈ [zeroWord u,f (cols old.menu.1.1),f (cols old.menu.2.1)]
    have listImage : [zeroWord u,f (cols old.menu.1.1),f (cols old.menu.2.1)] =
        [zeroWord t,cols old.menu.1.1,cols old.menu.2.1].map f := by simp only [List.map_cons,List.map_nil,z]
    rw [listImage,List.mem_eraseDupsBy_eq,List.mem_map,List.mem_map]
    exact exists_congr fun v => and_congr_left' (h.1 v)
  · change projectBlock t.length prog old.pair.2 = [zeroWord u]
    simp only [projectBlock,h.2,List.map_cons,List.map_nil]
    change ([f (zeroWord t)] : Options).eraseDupsBy (fun a b => decide (a = b)) = [zeroWord u]
    rw [z]
    rfl

private theorem regularize_tracks {t : Bits} {rs : List MarkedRow} {cols : Edge → Bits}
    (h : Tracks t rs cols) :
    Tracks t (projectRows t.length [] rs) (fun e => applyProgram t.length [] (cols e)) := by
  constructor
  · simpa only [projectRows_support] using h.distinct
  · exact projected_tracksRows rfl [] h.rows
  · simpa only [projectRows_support,apply_read,linear,LinearMap.id_apply] using h.cut

private def selectedRows (t : Bits) (rs : List MarkedRow) : List MarkedRow :=
  rs.filter (fun r => DensePair.dense t.length r.pair)

private def rejectedRows (t : Bits) (rs : List MarkedRow) : List MarkedRow :=
  rs.filter (fun r => !DensePair.dense t.length r.pair)

private theorem selected_pairs (t : Bits) (rs : List MarkedRow) :
    (selectedRows t rs).map MarkedRow.pair = selected t.length (rs.map MarkedRow.pair) := by
  simp only [selectedRows,selected,List.filter_map,Function.comp_def]

private theorem rejected_pairs (t : Bits) (rs : List MarkedRow) :
    (rejectedRows t rs).map MarkedRow.pair = PairClosure.rejected (unmark t rs) := by
  simp only [rejectedRows,PairClosure.rejected,unmark,List.filter_map,Function.comp_def]

private theorem support_split (t : Bits) (rs : List MarkedRow) :
    (support (selectedRows t rs) ++ support (rejectedRows t rs)).Perm (support rs) := by
  have h := (List.filter_append_perm (fun r : MarkedRow => DensePair.dense t.length r.pair) rs).flatMap_right endpoints
  simpa only [support,selectedRows,rejectedRows,List.flatMap_append] using h

private theorem round_tracks {t : Bits} {rs : List MarkedRow} {cols : Edge → Bits}
    (h : Tracks t rs cols) :
    let q := unmark t rs
    let u := (SpanQuotient.prepare q).1
    let code := loadProjection q
    Tracks u (projectRows t.length code (rejectedRows t rs))
      (fun e => applyProgram t.length code (cols e)) := by
  intro q u code
  have width : u.length = t.length := apply_length ..
  have nd := (List.Perm.nodup_iff (support_split t rs)).mpr h.distinct
  refine ⟨?_,?_ ,?_⟩
  · rw [projectRows_support]
    exact (List.nodup_append.mp nd).2.1
  · apply projected_tracksRows width code
    exact fun r hr => h.rows r (List.mem_filter.mp hr).1
  · have pivotSpan := selected_span t (selectedRows t rs) cols
      (fun r hr => h.rows r (List.mem_filter.mp hr).1) (fun r hr => (List.mem_filter.mp hr).2)
    rw [selected_pairs] at pivotSpan
    change Presents (support (projectRows t.length code (rejectedRows t rs)))
      (fun e => ofList u.length (applyProgram t.length code (cols e)))
    rw [projectRows_support,width]
    exact project_presents h.distinct (support_split t rs) cols _ pivotSpan h.cut

def TargetSum (t : Bits) (rs : List MarkedRow) (cols : Edge → Bits) : Prop :=
  ofList t.length t = total (support rs) (fun e => ofList t.length (cols e)) (fun _ => true)

private theorem regularize_target {t : Bits} {rs : List MarkedRow} {cols : Edge → Bits}
    (h : TargetSum t rs cols) :
    TargetSum t (projectRows t.length [] rs) (fun e => applyProgram t.length [] (cols e)) := by
  simpa only [TargetSum,projectRows_support,apply_read,linear,LinearMap.id_apply] using h

private theorem round_target {t : Bits} {rs : List MarkedRow} {cols : Edge → Bits}
    (h : Tracks t rs cols) (sum : TargetSum t rs cols) :
    let q := unmark t rs
    let u := (SpanQuotient.prepare q).1
    let code := loadProjection q
    TargetSum u (projectRows t.length code (rejectedRows t rs))
      (fun e => applyProgram t.length code (cols e)) := by
  intro q u code
  let picked := selectedRows t rs
  let removed := support picked
  let kept := support (rejectedRows t rs)
  let ps := picked.map MarkedRow.pair
  let pivot := DensePair.columns t.length ps
  let shift := ((DensePair.shifts t.length ps).map (ofList t.length)).sum
  let before := fun e => ofList t.length (cols e)
  let drop := total removed before (fun _ => true)
  let keep := total kept before (fun _ => true)
  let linearMap := linear t.length (build t.length pivot)
  have selectedTrack : ∀ r ∈ picked, tracksRow t cols r :=
    fun r hr => h.rows r (List.mem_filter.mp hr).1
  have dense : ∀ r ∈ picked,DensePair.dense t.length r.pair = true :=
    fun _ hr => (List.mem_filter.mp hr).2
  have allDense : ∀ p ∈ ps,DensePair.dense t.length p = true := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact dense r hr
  have nd : removed.Nodup :=
    (List.nodup_append.mp ((List.Perm.nodup_iff (support_split t rs)).mpr h.distinct)).1
  have dropped : drop ∈ span t.length pivot := by
    change total removed before (fun _ => true) ∈ _
    rw [selected_span t picked cols selectedTrack dense]
    exact (lspan_total nd cols _).mpr ⟨fun _ => true,rfl⟩
  have shifted : shift ∈ span t.length pivot := shift_in_span t ps allDense (unpack_neutral selectedTrack)
  have killsDrop : linearMap drop = 0 := (build_kernel ..).mpr dropped
  have killsShift : linearMap shift = 0 := (build_kernel ..).mpr shifted
  have split : ofList t.length t = drop + keep := by
    have same := ((support_split t rs).map (fun e => (true : Bool) • before e)).sum_eq
    exact sum.trans (by simpa only [total,List.map_append,List.sum_append,before,drop,keep,removed,kept] using same.symm)
  have width : u.length = t.length := apply_length ..
  have codeEq : code = build t.length pivot := by
    change build t.length (DensePair.columns t.length (selected t.length (rs.map MarkedRow.pair))) = _
    rw [← selected_pairs t rs]
  have raw : u = applyProgram t.length code (listXor t.length (t :: DensePair.shifts t.length ps)) := by
    change applyProgram t.length code
      (listXor t.length (t :: DensePair.shifts t.length (selected t.length (rs.map MarkedRow.pair)))) = _
    rw [← selected_pairs t rs]
  unfold TargetSum
  rw [projectRows_support,width]
  change ofList t.length u =
    total kept (fun e => ofList t.length (applyProgram t.length code (cols e))) (fun _ => true)
  rw [raw,apply_read,DensePair.xor_list_read,List.map_cons,List.sum_cons]
  simp only [apply_read,total_project,codeEq]
  change linearMap (ofList t.length t + shift) = linearMap keep
  rw [split,map_add,map_add,killsDrop,killsShift,zero_add,add_zero]

def mark (ms : Menus) : List MarkedRow :=
  ms.map fun menu => ⟨menu,Closure.pack (Batch.fullBoard ms) menu⟩

private theorem mark_menus (ms : Menus) : (mark ms).map MarkedRow.menu = ms := by
  rw [mark,List.map_map]
  exact List.map_id ms

theorem mark_tracks {ms : Menus} (distinct : (allEdges ms).Nodup) :
    let t := (Closure.staged ms).1
    let cols := fun e => charge (Batch.fullBoard ms) [Fundamental.key e]
    Tracks t (mark ms) cols := by
  intro t cols
  have width : t.length = (Batch.fullBoard ms).length := by
    simp [t,Closure.staged,target,xorWord,signature]
  have nil : charge (Batch.fullBoard ms) [] = zeroWord t := by
    have good : ofList t.length (charge (Batch.fullBoard ms) []) = ofList t.length (zeroWord t) := by
      rw [read_zero,width]
      exact charge_nil_zero _
    have leftWidth : (charge (Batch.fullBoard ms) []).length = t.length := by
      rw [width]
      simp [charge,signature]
    have rightWidth : (zeroWord t).length = t.length := by simp [zeroWord]
    exact (ofFn_ofList leftWidth).symm.trans
      ((congrArg List.ofFn good).trans (ofFn_ofList rightWidth))
  constructor
  · simpa only [support_menus,mark_menus] using distinct
  · intro r hr
    obtain ⟨menu,_,rfl⟩ := List.mem_map.mp hr
    simp only [tracksRow,Closure.pack,Closure.block,Syndrome.choices,List.map_cons,List.map_nil,nil,
      signedKey,cols]
    exact ⟨fun _ => True.intro,True.intro⟩
  · rw [support_menus,width]
    simpa only [mark_menus,cols,Batch.fullBoard] using
      (fundamental_presents distinct)

theorem staged_target_sum {ms : Menus} (distinct : (allEdges ms).Nodup) (positive : PositiveMenus ms) :
    TargetSum (Closure.staged ms).1 (mark ms) (fun e => charge (Batch.fullBoard ms) [Fundamental.key e]) := by
  let rows := Batch.fullBoard ms
  let t := target rows ms
  have width : t.length = rows.length := by simp [t,target,xorWord,signature]
  have allTrue : ∀ p ∈ Batch.catalogue ms,p.2.2 = true := by
    intro p hp
    obtain ⟨m,hm,side⟩ := List.mem_flatMap.mp hp
    have signs := positive m.1 (List.fst_mem_of_mem_zipIdx hm)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at side
    rcases side with rfl | rfl
    · simpa only [rowPick,ite_false,Bool.false_eq_true] using signs.1
    · simpa only [rowPick,ite_true] using signs.2
  have keys : trueKeys (Batch.catalogue ms) = (allEdges ms).map Fundamental.key := by
    rw [trueKeys,List.filter_eq_self.mpr allTrue,← Batch.catalogue_edges]
    simp only [edges,List.map_map,Function.comp_def]
    rfl
  have profileEq : profile (Batch.catalogue ms) = XORSAT.coefficient ((allEdges ms).map Fundamental.key) := by
    funext v
    rw [profile,keys,PhaseJoin.AffineRows.coefficient_mem _ (distinct.map Fundamental.key_injective)]
  have rhs : rows.map (·.rhs) = List.replicate rows.length false := by
    rw [← List.map_const']
    apply List.map_congr_left
    intro row hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    rfl
  have zip_zero (xs : Bits) : xorWord xs (List.replicate xs.length false) = xs := by
    induction xs with
    | nil => rfl
    | cons v rest ih =>
      change (v + false) :: xorWord rest (List.replicate rest.length false) = v :: rest
      rw [ih]
      simp [← Bool.zero_eq_false]
  have result : t = signature rows (profile (Batch.catalogue ms)) := by
    unfold t target
    rw [rhs,← show (signature rows (profile (Batch.catalogue ms))).length = rows.length by simp [signature]]
    exact zip_zero _
  unfold TargetSum
  change ofList t.length t = total (support (mark ms)) (fun e => ofList t.length (charge rows [Fundamental.key e]))
    (fun _ => true)
  rw [support_menus,mark_menus,width,total_charge,result,profileEq]
  simp [charge]

theorem close_tracks_with_sum {ms : Menus} (distinct : (allEdges ms).Nodup) :
    let out := PairClosure.close (Closure.staged ms)
    ∃ rs cols, out = unmark out.1 rs ∧ (rs.map MarkedRow.menu).Sublist ms ∧ Tracks out.1 rs cols ∧
      (PositiveMenus ms → TargetSum out.1 rs cols) := by
  let t := (Closure.staged ms).1
  let start := mark ms
  have stagedEq : Closure.staged ms = unmark t start := by
    simp only [Closure.staged,unmark,t,start,mark,List.map_map,Function.comp_def]
  have mapped (m : Nat) (code : Program) (rs : List MarkedRow) :
      (projectRows m code rs).map MarkedRow.menu = rs.map MarkedRow.menu := by
    simp only [projectRows,List.map_map,Function.comp_def]
  have loop (n : Nat) (u : Bits) (rs : List MarkedRow) (cols : Edge → Bits)
      (h : Tracks u rs cols) (origin : (rs.map MarkedRow.menu).Sublist ms)
      (sum : PositiveMenus ms → TargetSum u rs cols) :
      let out := (PairClosure.step^[n]) (unmark u rs)
      ∃ data family, out = unmark out.1 data ∧ (data.map MarkedRow.menu).Sublist ms ∧
        Tracks out.1 data family ∧ (PositiveMenus ms → TargetSum out.1 data family) := by
    induction n generalizing u rs cols with
    | zero => exact ⟨rs,cols,rfl,origin,h,sum⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      by_cases quiet : PairClosure.quiet (unmark u rs) = true
      · rw [show PairClosure.step (unmark u rs) = unmark u rs by simp [PairClosure.step,quiet]]
        exact ih u rs cols h origin sum
      · rw [show PairClosure.step (unmark u rs) = PairClosure.projectRound (unmark u rs) by simp [PairClosure.step,quiet]]
        let q := unmark u rs
        let code := loadProjection q
        let data := projectRows u.length code (rejectedRows u rs)
        have nextEq : PairClosure.projectRound q = unmark (SpanQuotient.prepare q).1 data := by
          simp only [PairClosure.projectRound,unmark,data,projectRows_pair,rejected_pairs,projectBlocks,
            code,q,List.map_nil]
        rw [nextEq]
        refine ih (SpanQuotient.prepare q).1 data (fun e => applyProgram u.length code (cols e))
          (round_tracks h) ?_ (fun pos => round_target h (sum pos))
        change ((projectRows u.length code (rejectedRows u rs)).map MarkedRow.menu).Sublist ms
        rw [mapped]
        exact ((List.filter_sublist : (rejectedRows u rs).Sublist rs).map MarkedRow.menu).trans origin
  unfold PairClosure.close
  rw [stagedEq]
  have initEq : PairClosure.regularize (unmark t start) =
      unmark t (projectRows t.length [] start) := by
    simp only [PairClosure.regularize,unmark,projectRows_pair,projectBlocks,List.map_nil]
  rw [initEq]
  refine loop _ _ _ _ (regularize_tracks (mark_tracks distinct)) ?_ ?_
  · rw [mapped,mark_menus]
  · exact fun pos => regularize_target (staged_target_sum distinct pos)

theorem close_tracks {ms : Menus} (distinct : (allEdges ms).Nodup) :
    let out := PairClosure.close (Closure.staged ms)
    ∃ rs cols, out = unmark out.1 rs ∧ (rs.map MarkedRow.menu).Sublist ms ∧ Tracks out.1 rs cols := by
  obtain ⟨rs,cols,eq,sub,tracks,_⟩ := close_tracks_with_sum distinct
  exact ⟨rs,cols,eq,sub,tracks⟩

theorem cnf_closed_cut_kernel (f : CNF Nat) :
    let out := PairClosure.close (Closure.staged (menusFor f))
    ∃ rs cols, Closure.closed (menusFor f) = PairClosure.asInstance (unmark out.1 rs) ∧
      (rs.map MarkedRow.menu).Sublist (menusFor f) ∧ Tracks out.1 rs cols := by
  have distinct := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  obtain ⟨rs,cols,eq,sub,tracks⟩ := close_tracks distinct
  exact ⟨rs,cols,congrArg PairClosure.asInstance eq,sub,tracks⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel
