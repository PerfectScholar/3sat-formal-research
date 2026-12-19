import ResidualChoiceSideProjectionNative

/-! Recognition of an oriented star directly from the raw input.
The condition uses only clauses and their row graph, never a solver result. -/
namespace CanonicalResidual.Coverage.SideProjectionStar

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.ChoiceBipartite
open ProjectionWidth.ChoiceBipartite.SideProjection (Oriented source shape)

abbrev Graph := ConflictTransversal.Instance Nat
abbrev Arcs := List ParityReach.Edge
abbrev Row := ProjectionWidth.ChoiceBipartite.Row

def rowOK (r : Row) : Bool := !r.isEmpty && decide (r.length ≤ 3)

def arcOK (a : ParityReach.Edge) : Bool := (a.1 == 0) && decide (0 < a.2.1) && a.2.2

def fans (p : Context) : Bool :=
  p.2.2.all arcOK &&
    (List.range p.1.tail.length).all (fun i => p.2.2.contains (0,i+1,true))

def sinkRows (es : Edges) (rs : Rows) : Bool :=
  rs.all (fun r => !SideProjection.starts (es.map Prod.snd) r)

def checkContext (p : Context) : Bool :=
  !(p.1.isEmpty) && p.1.all rowOK &&
    shape (p.2.1,[p.1.headD []],p.1.tail) && sinkRows p.2.1 p.1.tail && fans p

def checkAligned (g : Graph) (p : Context) : Bool :=
  (g.1 == p.1) && (g.2 == p.2.1) && checkContext p

def recognizes (f : CNF Nat) : Bool :=
  NAE.SharedSelectors.widthCheck f && (ConflictTransversal.decode (SideProjection.invert f)).elim
    false (fun g => checkAligned g (context f))

structure Star (f : CNF Nat) (center : Row) (leaves : Rows) (es : Edges) (arcs : Arcs) : Prop where
  raw : context f = (center::leaves,es,arcs)
  decoded : ConflictTransversal.decode (SideProjection.invert f) = some (center::leaves,es)
  width : NAE.SharedSelectors.widthCheck f = true
  rows : ∀ r ∈ center::leaves, r ≠ [] ∧ r.length ≤ 3
  oriented : Oriented (es,[center],leaves)
  sinks : ∀ r ∈ leaves, SideProjection.starts (es.map Prod.snd) r = false
  arcsShape : ∀ a ∈ arcs, a.1 = 0 ∧ 0 < a.2.1 ∧ a.2.2 = true
  spokes : ∀ i, 0 < i → i < (center::leaves).length → (0,i,true) ∈ arcs

def Family (f : CNF Nat) : Prop := ∃ c ls es arcs, Star f c ls es arcs

private theorem rowOK_iff (r : Row) : rowOK r = true ↔ r ≠ [] ∧ r.length ≤ 3 := by
  cases r <;> simp [rowOK]

private theorem arcOK_iff (a : ParityReach.Edge) :
    arcOK a = true ↔ a.1 = 0 ∧ 0 < a.2.1 ∧ a.2.2 = true := by
  simp only [arcOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

private theorem fans_iff (c : Row) (ls : Rows) (es : Edges) (arcs : Arcs) :
    fans (c::ls,es,arcs) = true ↔
      (∀ a ∈ arcs, a.1 = 0 ∧ 0 < a.2.1 ∧ a.2.2 = true) ∧
      (∀ i, 0 < i → i < (c::ls).length → (0,i,true) ∈ arcs) := by
  simp only [fans, Bool.and_eq_true, List.all_eq_true, arcOK_iff, List.tail_cons,
    List.mem_range, List.contains_iff_mem]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h i pos inside
    have hit := h (i-1) (by simp only [List.length_cons] at inside; omega)
    simpa only [Nat.sub_add_cancel pos] using hit
  · intro h i inside
    exact h (i+1) (by omega) (by simp only [List.length_cons]; omega)

theorem recognizes_exact (f : CNF Nat) : recognizes f = true ↔ Family f := by
  constructor
  · intro h
    obtain ⟨width, rest⟩ := (Bool.and_eq_true _ _).mp h
    cases read : ConflictTransversal.decode (SideProjection.invert f) with
    | none => simp only [read, Option.elim_none, Bool.false_eq_true] at rest
    | some g =>
      have aligned : checkAligned g (context f) = true := by simpa only [read, Option.elim_some] using rest
      rcases raw : context f with ⟨rs,es,arcs⟩
      rw [raw] at aligned
      obtain ⟨⟨rr,ee⟩, data⟩ := by
        simpa only [checkAligned, Bool.and_eq_true, beq_iff_eq] using aligned
      cases rs with
      | nil => simp [checkContext] at data
      | cons c ls =>
        have fields : ((((c::ls : Rows).isEmpty = false ∧ (∀ r ∈ c::ls, r ≠ [] ∧ r.length ≤ 3)) ∧
            shape (es,[c],ls) = true) ∧
            (∀ r ∈ ls, SideProjection.starts (es.map Prod.snd) r = false)) ∧
            fans (c::ls,es,arcs) = true := by
          simpa only [checkContext, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
            List.headD_cons, List.tail_cons, List.all_eq_true, rowOK_iff, sinkRows] using data
        have g_eq : g = (c::ls,es) := Prod.ext rr ee
        have fan := (fans_iff c ls es arcs).mp fields.2
        exact ⟨c,ls,es,arcs,raw,g_eq ▸ read,width,fields.1.1.1.2,SideProjection.shape_exact.mp fields.1.1.2,
          fields.1.2,fan.1,fan.2⟩
  · rintro ⟨c,ls,es,arcs,h⟩
    have rows : (c::ls).all rowOK = true :=
      List.all_eq_true.mpr (fun r hr => (rowOK_iff r).mpr (h.rows r hr))
    have sinks : sinkRows es ls = true := by
      simpa only [sinkRows,List.all_eq_true,Bool.not_eq_true'] using h.sinks
    have fan := (fans_iff c ls es arcs).mpr ⟨h.arcsShape,h.spokes⟩
    simp only [recognizes,h.width,Bool.true_and,h.decoded,Option.elim_some,h.raw,checkAligned,
      beq_self_eq_true,checkContext,List.isEmpty_cons,Bool.not_false,rows,List.headD_cons,
      List.tail_cons,SideProjection.shape_exact.mpr h.oriented,sinks,fan]

private theorem split_star {f c ls es arcs} (h : Star f c ls es arcs) :
    SideProjection.splitGraph (c::ls,es) = (es,[c],ls) := by
  have center : SideProjection.starts (es.map Prod.snd) c = true := by
    simp only [SideProjection.starts,List.all_eq_true,Bool.not_eq_true']
    intro x hx
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp found)
    exact h.oriented.disjoint e.2 (by simpa using hx) (h.oriented.cross e he).2
  have left : ls.filter (SideProjection.starts (es.map Prod.snd)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr yes
    exact Bool.false_ne_true ((h.sinks r hr).symm.trans yes)
  have right : ls.filter (fun r => !SideProjection.starts (es.map Prod.snd) r) = ls :=
    List.filter_eq_self.mpr (fun r hr => by simp only [h.sinks r hr, Bool.not_false])
  simp only [SideProjection.splitGraph,List.filter_cons,center,ite_true,Bool.not_true,
    Bool.false_eq_true,ite_false,left,right]

private theorem raw_eval {f c ls es arcs} (h : Star f c ls es arcs) (a : Nat → Bool) :
    f.eval a = true ↔
      ConflictTransversal.Meets a (c::ls) ∧ ConflictTransversal.Independent a es := by
  have round : (ConflictTransversal.formula (c::ls,es)).eval (fun v => !a v) = true ↔
      (SideProjection.invert f).eval (fun v => !a v) = true := by
    simp only [CNF.eval_eq_true_iff, ConflictTransversal.decoded_rows h.decoded]
  have r := (ConflictTransversal.formula_exact (c::ls,es) (fun v => !a v)).symm.trans round
  simpa only [SideProjection.invert_exact,Bool.not_not] using r.symm


private abbrev marksAt (arcs : Arcs) (i : Nat) : List ParityReach.Mark :=
  ParityReach.anchored (arcs,[(i,false)])

private theorem mem_marks {arcs : Arcs} {i : Nat} {a : ParityReach.Mark} :
    a ∈ marksAt arcs i ↔ ParityReach.Reach arcs [(i,false)] a := by
  exact ParityReach.closure_exact (p := (arcs,[(i,false)]))
    (fun _ used => ParityReach.anchor_live used _) a

private theorem root_sides {f c ls es arcs} (h : Star f c ls es arcs) :
    ProjectionWidth.ChoiceBipartite.side (marksAt arcs 0) (c::ls) false = [c] ∧
    ProjectionWidth.ChoiceBipartite.side (marksAt arcs 0) (c::ls) true = ls := by
  let color (n : Nat) : Bool := decide (0 < n)
  have model : ParityReach.Solves (arcs,[(0,false)]) color := by
    refine ⟨?_,?_⟩
    · rintro ⟨a,b,k⟩ used
      obtain ⟨a0,bpos,one⟩ := h.arcsShape (a,b,k) used
      change a = 0 at a0
      change 0 < b at bpos
      change k = true at one
      subst a
      subst k
      simp [color,bpos]
    · intro a used
      obtain rfl := List.mem_singleton.mp used
      rfl
  have root : (0,false) ∈ marksAt arcs 0 := mem_marks.mpr (.start (by simp))
  have rootNo : (0,true) ∉ marksAt arcs 0 := by
    intro used
    exact Bool.false_ne_true (ParityReach.anchored_forces model used)
  have tail (q : Row × Nat) (hq : q ∈ ls.zipIdx 1) :
      (q.2,true) ∈ marksAt arcs 0 ∧ (q.2,false) ∉ marksAt arcs 0 := by
    have pos : 0 < q.2 := List.le_snd_of_mem_zipIdx hq
    have hi := List.snd_lt_add_of_mem_zipIdx hq
    have edge := h.spokes q.2 pos (by simpa only [List.length_cons, Nat.add_comm] using hi)
    have arc : ParityReach.adjacent arcs (0,false) (q.2,true) = true :=
      (ParityReach.adjacent_iff ..).mpr (Or.inl edge)
    refine ⟨mem_marks.mpr (.step (mem_marks.mp root) arc),?_⟩
    intro hit
    have no := ParityReach.anchored_forces model hit
    simp [color,pos] at no
  have noFalse : (ls.zipIdx 1).filter (fun q => (marksAt arcs 0).contains (q.2,false)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    exact fun yes => (tail q hq).2 (List.contains_iff_mem.mp yes)
  have allTrue : (ls.zipIdx 1).filter (fun q => (marksAt arcs 0).contains (q.2,true)) = ls.zipIdx 1 :=
    List.filter_eq_self.mpr (fun q hq => List.contains_iff_mem.mpr (tail q hq).1)
  have rootFalse := List.contains_iff_mem.mpr root
  have rootTrue : (marksAt arcs 0).contains (0,true) = false :=
    Bool.eq_false_iff.mpr (fun yes => rootNo (List.contains_iff_mem.mp yes))
  constructor
  · simp only [ProjectionWidth.ChoiceBipartite.side,List.zipIdx_cons,List.filter_cons,rootFalse,ite_true,noFalse,List.map_cons,List.map_nil]
  · simp only [ProjectionWidth.ChoiceBipartite.side,List.zipIdx_cons,List.filter_cons,rootTrue,Bool.false_eq_true,ite_false,allTrue,
      List.zipIdx_map_fst]

private theorem only_root_visits {f c ls es arcs} (h : Star f c ls es arcs) :
    candidate f = choose (es,[c],ls) := by
  let p : Context := (c::ls,es,arcs)
  have rootCheck : atRoot (marksAt arcs 0) 0 = true := by simp [atRoot]
  have centerVisit : visit p 0 = choose (es,[c],ls) := by
    obtain ⟨left,right⟩ := root_sides h
    change (if atRoot (marksAt arcs 0) 0 then
      choose (es,ProjectionWidth.ChoiceBipartite.side (marksAt arcs 0) (c::ls) false,
        ProjectionWidth.ChoiceBipartite.side (marksAt arcs 0) (c::ls) true) else []) = _
    rw [ite_eq_left rootCheck,left,right]
  have tailVisit (q : Row × Nat) (hq : q ∈ ls.zipIdx 1) : visit p q.2 = [] := by
    have pos : 0 < q.2 := List.le_snd_of_mem_zipIdx hq
    have hi := List.snd_lt_add_of_mem_zipIdx hq
    have edge := h.spokes q.2 pos (by simpa only [List.length_cons, Nat.add_comm] using hi)
    have step : ParityReach.adjacent arcs (q.2,false) (0,true) = true :=
      (ParityReach.adjacent_iff ..).mpr (Or.inr edge)
    have root : (0,true) ∈ marksAt arcs q.2 := mem_marks.mpr (.step (.start (by simp)) step)
    have no : atRoot (marksAt arcs q.2) q.2 ≠ true := by
      intro yes
      have le := of_decide_eq_true (List.all_eq_true.mp yes (0,true) root)
      omega
    change (if atRoot (marksAt arcs q.2) q.2 then _ else []) = []
    rw [ite_eq_right no]
  have tailVisits : (ls.zipIdx 1).flatMap (fun q => visit p q.2) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    exact tailVisit
  unfold candidate
  rw [h.raw]
  change (c::ls).zipIdx.flatMap (fun q => visit p q.2) = _
  simp only [List.zipIdx_cons,List.flatMap_cons,centerVisit,tailVisits,List.append_nil]

private theorem lock_selection {rs : Rows} {j : Nat} (placed : coversPosition rs j = true) :
    Meets rs (lock rs j) ∧ lock rs j ⊆ rs.flatten := by
  have get (r : Row) (hr : r ∈ rs) : r.getD j 0 ∈ r := by
    have inside := of_decide_eq_true (List.all_eq_true.mp placed r hr)
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inside]
    exact List.getElem_mem inside
  constructor
  · intro r hr
    exact ⟨_,get r hr,List.mem_map_of_mem hr⟩
  · intro v used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    exact List.mem_flatten.mpr ⟨r,hr,get r hr⟩

private theorem trial_valid {es : Edges} {a b : Rows} {j : Nat} {xs : Row}
    (left : Independent es a.flatten) (right : Independent es b.flatten)
    (hit : trial es a b j = some xs) :
    Meets a xs ∧ Meets b xs ∧ Independent es xs := by
  by_cases placed : coversPosition a j = true
  · by_cases full : (greedy es (lock a j) b).length = b.length
    · have eq : lock a j ++ greedy es (lock a j) b = xs := by simpa only [trial,placed,ite_true,full,Option.some.injEq] using hit
      subst xs
      have got := lock_selection placed
      refine ⟨?_,?_,greedy_independent (fun e he h => left e he ⟨got.2 h.1,got.2 h.2⟩) right⟩
      · intro r hr
        obtain ⟨v,vr,vx⟩ := got.1 r hr
        exact ⟨v,vr,List.mem_append_left _ vx⟩
      · intro r hr
        obtain ⟨v,vr,vx⟩ := greedy_meets full r hr
        exact ⟨v,vr,List.mem_append_right _ vx⟩
    · simp only [trial,placed,ite_true,ite_eq_right full,reduceCtorEq] at hit
  · simp only [trial,ite_eq_right placed,reduceCtorEq] at hit

private theorem play_valid {c : Row} {ls : Rows} {es : Edges} {s : Schedule} {xs : Row}
    (sh : Oriented (es,[c],ls)) (hit : play (es,[c],ls) s = some xs) :
    Meets [c] xs ∧ Meets ls xs ∧ Independent es xs := by
  have left : Independent es [c].flatten := fun e he h =>
    sh.disjoint e.2 h.2 (sh.cross e he).2
  have right : Independent es ls.flatten := fun e he h =>
    sh.disjoint e.1 (sh.cross e he).1 h.1
  rcases s with ⟨_ | _,j⟩
  · exact trial_valid left right hit
  · obtain ⟨hitR,hitL,ok⟩ := trial_valid right left hit
    exact ⟨hitL,hitR,ok⟩

private theorem path_choice {c : Row} {ls : Rows} {es : Edges}
    (sh : Oriented (es,[c],ls)) {s : Schedule} {xs : Row}
    (listed : s ∈ schedules) (hit : play (es,[c],ls) s = some xs) :
    let chosen := choose (es,[c],ls)
    Meets [c] chosen ∧ Meets ls chosen ∧ Independent es chosen := by
  let p : Choices := (es,[c],ls)
  have existsHit : some xs ∈ schedules.map (play p) :=
    List.mem_map.mpr ⟨s,listed,hit⟩
  change Meets [c] (choose p) ∧ Meets ls (choose p) ∧ Independent es (choose p)
  cases result : (schedules.map (play p)).find? Option.isSome with
  | none =>
    have bad := List.find?_eq_none.mp result (some xs) existsHit
    simp at bad
  | some v =>
    have good : v.isSome = true := List.find?_some result
    cases v with
    | none => contradiction
    | some out =>
      have fromList := List.mem_of_find?_eq_some result
      obtain ⟨k,_,got⟩ := List.mem_map.mp fromList
      simpa only [choose,result,Option.getD_some] using play_valid sh got

private theorem chosen_is_model {f c ls es arcs} (h : Star f c ls es arcs) {xs : Row}
    (left : Meets [c] xs) (right : Meets ls xs) (indep : Independent es xs) :
    f.eval (xs.contains ·) = true := by
  apply (raw_eval h _).mpr
  constructor
  · intro r hr
    have got : ∃ v ∈ r, v ∈ xs := by
      rcases List.mem_cons.mp hr with rfl | tail
      · exact left _ (by simp)
      · exact right _ tail
    obtain ⟨v,vr,vx⟩ := got
    exact ⟨v,vr,List.contains_iff_mem.mpr vx⟩
  · intro e he sel
    exact Bool.eq_false_iff.mpr (fun other =>
      indep e he ⟨List.contains_iff_mem.mp sel,List.contains_iff_mem.mp other⟩)

/-- If no center option is a common blocker, committing any one center
position admits a completion. #399's existing schedule scan finds one. -/
private theorem no_units_answers {f c ls es arcs} (h : Star f c ls es arcs)
    (noUnits : SideProjection.units (es,[c],ls) = []) :
    SideProjection.solveCNF f = some true := by
  let p : Choices := (es,[c],ls)
  obtain ⟨v,rest,rfl⟩ := List.exists_cons_of_ne_nil (h.rows c List.mem_cons_self).1
  have place : coversPosition [v::rest] 0 = true := by simp [coversPosition]
  have locked : lock [v::rest] 0 = [v] := rfl
  have noCommon : SideProjection.common p v = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have mem : v ∈ SideProjection.units p := by
      exact List.mem_filter.mpr ⟨by simp [p],yes⟩
    rw [noUnits] at mem
    exact List.not_mem_nil mem
  have full : (greedy es [v] ls).length = ls.length := by
    apply greedy_full.mpr
    intro r hr
    have rowFree : (r.all fun y => es.contains (v,y)) = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      have common : SideProjection.common p v = true := List.any_eq_true.mpr ⟨r,hr,bad⟩
      rw [noCommon] at common
      contradiction
    obtain ⟨y,hy,noEdge⟩ := List.all_eq_false.mp rowFree
    have back : (y,v) ∉ es := by
      intro bad
      have split := h.oriented.cross (y,v) bad
      exact h.oriented.disjoint v (by simp) split.2
    refine ⟨y,hy,allowed_iff.mpr ?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨fun bad => noEdge (List.contains_iff_mem.mpr bad),back⟩
  have hit : play p (false,0) = some ([v] ++ greedy es [v] ls) := by
    change trial es [v::rest] ls 0 = _
    simp only [trial,place,ite_true,locked,full]
  obtain ⟨left,right,indep⟩ := path_choice h.oriented (by decide +kernel) hit
  have yes : verifies f (candidate f) = true := by
    rw [only_root_visits h]
    exact (Bool.and_eq_true _ _).mpr ⟨h.width,chosen_is_model h left right indep⟩
  exact SideProjection.solveCNF_retains (show ProjectionWidth.ChoiceBipartite.solve f = some (candidate f) from by
    simp only [ProjectionWidth.ChoiceBipartite.solve,yes,ite_true])

private theorem tuple_sub {xs : Row} {es : Edges} :
    ∀ (k : Nat) (r : Row) (t : Row), t ∈ SideProjection.tuples xs es k r → t ⊆ xs := by
  intro k
  induction k with
  | zero =>
    intro r t used
    cases r with
    | nil => have eq : t = [] := List.mem_singleton.mp used; simp [eq]
    | cons => simp [SideProjection.tuples] at used
  | succ k ih =>
    intro r t used
    cases r with
    | nil => have eq : t = [] := List.mem_singleton.mp used; simp [eq]
    | cons y r =>
      obtain ⟨x,hx,rest,hr,rfl⟩ := by
        simpa only [SideProjection.tuples,SideProjection.prepend,List.mem_flatMap,List.mem_map] using used
      intro v hv
      rcases List.mem_cons.mp hv with rfl | tail
      · exact (List.mem_filter.mp hx).1
      · exact ih _ _ hr tail

/-- A nonempty forced-false set reduces the only retained row to width
two. Every generated denial is a deduplicated list from that same row. -/
private theorem units_make_binary (c : Row) (ls : Rows) (es : Edges) (small : c.length ≤ 3)
    (hasUnits : SideProjection.units (es,[c],ls) ≠ []) :
    SideProjection.narrow (SideProjection.project (es,[c],ls)) = true := by
  let p : Choices := (es,[c],ls)
  let dead := SideProjection.units p
  let live := c.filter (fun v => !dead.contains v)
  have drop : live.length < c.length := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil dead hasUnits
    have pre₀ : v ∈ ([c] : Rows).flatten := (List.mem_filter.mp hv).1
    have pre : v ∈ c := by simpa using pre₀
    have gone : v ∉ live := by
      intro kept
      have yes : (!dead.contains v) = true := (List.mem_filter.mp kept).2
      simp only [List.contains_iff_mem.mpr hv,Bool.not_true,Bool.false_eq_true] at yes
    have sub : live.Sublist c := List.filter_sublist
    by_contra! no
    exact gone ((sub.eq_of_length (Nat.le_antisymm sub.length_le no)).symm ▸ pre)
  have bounded : live.length ≤ 2 := by omega
  change SideProjection.narrow
    (SideProjection.positive [live] ++ SideProjection.negative (dead.map fun x => [x]) ++
      SideProjection.negative (SideProjection.forbidden [live].flatten es ls)) = true
  apply List.all_eq_true.mpr
  intro r hr
  rcases List.mem_append.mp hr with baseRows | denies
  · rcases List.mem_append.mp baseRows with retained | pins
    · have eq : r = live.map (·,true) := List.mem_singleton.mp retained
      subst r
      exact decide_eq_true (by simpa only [List.length_map] using bounded)
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp pins
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
      rfl
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp denies
    obtain ⟨right,_,used⟩ := List.mem_flatMap.mp hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
    have inc : t.dedup ⊆ live := by
      intro v hv
      have out := tuple_sub 3 right t ht (List.mem_dedup.mp hv)
      simpa using out
    exact decide_eq_true (by
      simpa only [List.length_map] using ((List.nodup_dedup _).length_le_of_subset inc).trans bounded)

theorem returns_on_family {f : CNF Nat} (member : Family f) :
    ∃ b, SideProjection.solveCNF f = some b ∧ (b = true ↔ f.Satisfiable) := by
  obtain ⟨c,ls,es,arcs,h⟩ := member
  by_cases empty : SideProjection.units (es,[c],ls) = []
  · have hit := no_units_answers h empty
    exact ⟨true,hit,SideProjection.solveCNF_exact hit⟩
  · cases found : ProjectionWidth.ChoiceBipartite.solve f with
    | some xs =>
      have hit := SideProjection.solveCNF_retains found
      exact ⟨true,hit,SideProjection.solveCNF_exact hit⟩
    | none =>
      have binary := units_make_binary c ls es (h.rows c List.mem_cons_self).2 empty
      have out : SideProjection.solveCNF f = some (TwoSAT.solve (SideProjection.project (es,[c],ls))) := by
        simp only [SideProjection.solveCNF,found,Option.isSome_none,Bool.false_eq_true,ite_false,
          SideProjection.tryCNF,h.decoded,Option.elim_some,split_star h,SideProjection.run,
          SideProjection.shape_exact.mpr h.oriented,ite_true,binary]
      exact ⟨_,out,SideProjection.solveCNF_exact out⟩

theorem returns_of_check {f : CNF Nat} (hit : recognizes f = true) :
    ∃ b, SideProjection.solveCNF f = some b ∧ (b = true ↔ f.Satisfiable) :=
  returns_on_family ((recognizes_exact f).mp hit)


end CanonicalResidual.Coverage.SideProjectionStar

