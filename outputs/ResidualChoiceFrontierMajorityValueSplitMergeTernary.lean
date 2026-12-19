import ResidualChoiceFrontierMajorityValueSplitMergeShortRoute

/-! Vertex deletion gives an exact sharing test when source clauses have at most three names. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.TernarySharing

def permitted (f : Form) (u v w : Nat) : Bool :=
  (w == u || w == v) ||
    (!(starts f).contains w && !(ends f).contains w && !mandatoryClause f (w::[u,v]))

def eligible (f : Form) (u v : Nat) : List Nat := f.flatten.dedup.filter (permitted f u v)

theorem eligible_iff {f : Form} {u v w : Nat} :
    w ∈ eligible f u v ↔ w ∈ f.flatten ∧
      (w ∈ [u,v] ∨ (w ∉ starts f ∧ w ∉ ends f ∧ ¬ ∃ r ∈ f,r ⊆ w::[u,v])) := by
  have no : mandatoryClause f (w::[u,v]) = false ↔ ¬ ∃ r ∈ f,r ⊆ w::[u,v] :=
    Bool.eq_false_iff.trans (not_congr mandatoryClause_iff)
  simp [eligible,permitted,List.mem_filter,Bool.and_eq_true,no,or_assoc,and_assoc]

private theorem eligible_terminal {f : Form} {u v w : Nat} (h : w ∈ eligible f u v)
    (terminal : w ∈ starts f ∨ w ∈ ends f) : w ∈ [u,v] := by
  rcases (eligible_iff.mp h).2 with atBoundary | deep
  · exact atBoundary
  · exact (terminal.elim deep.1 deep.2.1).elim

theorem eligible_no_clause {f : Form} {u v : Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (emptyBoundary : mandatoryClause f [u,v] = false) :
    ¬ ∃ r ∈ f,r ⊆ eligible f u v := by
  rintro ⟨r,used,inside⟩
  have small := width r used
  have impossible {row : List Nat} (seen : row ∈ f) (sub : row ⊆ [u,v]) : False :=
    (Bool.eq_false_iff.mp emptyBoundary) (mandatoryClause_iff.mpr ⟨row,seen,sub⟩)
  have first {x : Nat} {xs : List Nat} (seen : x::xs ∈ f)
      (sub : x::xs ⊆ eligible f u v) : x ∈ [u,v] :=
    eligible_terminal (sub List.mem_cons_self) (.inl (List.mem_filterMap.mpr ⟨_,seen,rfl⟩))
  have last {row : List Nat} {x : Nat} (seen : row ∈ f) (loc : row.getLast? = some x)
      (sub : row ⊆ eligible f u v) : x ∈ [u,v] :=
    eligible_terminal (sub (List.mem_of_getLast? loc)) (.inr (List.mem_filterMap.mpr ⟨_,seen,loc⟩))
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩
  · exact impossible used (List.nil_subset _)
  · have p := first used inside
    exact impossible used (fun x hx => (List.mem_singleton.mp hx).symm ▸ p)
  · have p := first used inside
    have q := last used (x := b) rfl inside
    apply impossible used
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · have p := first used inside
    have q := last used (x := c) rfl inside
    have middle := (eligible_iff.mp (inside (show b ∈ [a,b,c] by simp))).2
    rcases middle with inBoundary | clear
    · apply impossible used
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · apply clear.2.2
      refine ⟨[a,b,c],used,?_⟩
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ p
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ q
  · simp at small
    omega

def pairBad (f : Form) (u v : Nat) : Bool :=
  !mandatoryClause f [u,v] && connected (induced (edges f) (eligible f u v)) u v

theorem pairBad_iff {f : Form} {u v : Nat} :
    pairBad f u v = true ↔ mandatoryClause f [u,v] = false ∧
      Walk (induced (edges f) (eligible f u v)) u v := by
  simp [pairBad,Bool.and_eq_true,connected_exact]

theorem pairBad_witness {f : Form} {u v : Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (hu : u ∈ starts f) (hv : v ∈ ends f) (finding : pairBad f u v = true) :
    Source f (fun w => !(eligible f u v).contains w) ∧
      Collision f (fun w => !(eligible f u v).contains w) := by
  obtain ⟨boundary,path⟩ := pairBad_iff.mp finding
  have keepU : u ∈ eligible f u v := eligible_iff.mpr ⟨start_occurs hu,.inl (by simp)⟩
  have keepV : v ∈ eligible f u v := eligible_iff.mpr ⟨end_occurs hv,.inl (by simp)⟩
  exact ⟨(source_complement f _).mpr (eligible_no_clause width boundary),
    ⟨u,hu,v,hv,by simp [keepU],by simp [keepV],path⟩⟩

theorem clash_finds_pair {f : Form} {s : List Nat} {u v : Nat} (hu : u ∈ starts f) (hv : v ∈ ends f)
    (offU : u ∈ s) (offV : v ∈ s) (path : Walk (induced (edges f) s) u v)
    (noRow : ¬ ∃ r ∈ f,r ⊆ s) :
    ∃ p ∈ starts f,∃ q ∈ ends f,pairBad f p q = true := by
  let left := (starts f).filter s.contains
  let right := (ends f).filter s.contains
  have start : u ∈ left := List.mem_filter.mpr ⟨hu,List.contains_iff_mem.mpr offU⟩
  have finish : v ∈ right := List.mem_filter.mpr ⟨hv,List.contains_iff_mem.mpr offV⟩
  obtain ⟨p,hp,q,hq,route,tracked,short⟩ := short_terminal_route start finish path
  obtain ⟨fromLeft,pOff⟩ := List.mem_filter.mp hp
  obtain ⟨fromRight,qOff⟩ := List.mem_filter.mp hq
  have pFalse : p ∈ s := List.contains_iff_mem.mp pOff
  have qFalse : q ∈ s := List.contains_iff_mem.mp qOff
  have pairSubset : [p,q] ⊆ s := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  have arc_false {x y : Nat} (e : Arc (induced (edges f) s) x y) :
      Arc (edges f) x y ∧ x ∈ s ∧ y ∈ s := by
    simpa [induced] using (false_arc.mp e)
  have allFalse : route ⊆ s := route_scope tracked qFalse (fun _ _ arc => (arc_false arc).2.1)
  have allNamed : route ⊆ f.flatten := route_scope tracked (end_occurs fromRight) (fun _ _ arc =>
    (arc_false arc).1.elim (fun h => (edge_occurs h).1) (fun h => (edge_occurs h).2))
  have fits : route ⊆ eligible f p q := by
    intro w hw
    apply eligible_iff.mpr
    refine ⟨allNamed hw,?_⟩
    by_cases terminal : w ∈ starts f ∨ w ∈ ends f
    · have flag : w ∈ left ∨ w ∈ right :=
        terminal.imp (fun h => List.mem_filter.mpr ⟨h,List.contains_iff_mem.mpr (allFalse hw)⟩)
          (fun h => List.mem_filter.mpr ⟨h,List.contains_iff_mem.mpr (allFalse hw)⟩)
      exact .inl (by simpa using short w hw flag)
    · refine .inr ⟨(fun h => terminal (.inl h)),(fun h => terminal (.inr h)),?_⟩
      rintro ⟨r,hr,sub⟩
      exact noRow ⟨r,hr,fun x hx => (List.mem_cons.mp (sub hx)).elim
        (fun eq => eq.symm ▸ allFalse hw) (fun old => pairSubset old)⟩
  have retained : Route (induced (edges f) (eligible f p q)) p q route := by
    apply route_mono tracked
    intro x y hx hy arc
    exact false_arc.mpr ⟨(arc_false arc).1,by simp [fits hx],by simp [fits hy]⟩
  refine ⟨p,fromLeft,q,fromRight,pairBad_iff.mpr ⟨?_,route_to_walk retained⟩⟩
  apply Bool.eq_false_iff.mpr
  intro both
  obtain ⟨r,hr,sub⟩ := mandatoryClause_iff.mp both
  exact noRow ⟨r,hr,fun x hx => pairSubset (sub hx)⟩

def endpoints (f : Form) : List (Nat × Nat) :=
  (starts f).dedup.flatMap fun u => (ends f).dedup.map fun v => (u,v)

theorem endpoints_iff {f : Form} {u v : Nat} :
    (u,v) ∈ endpoints f ↔ u ∈ starts f ∧ v ∈ ends f := by
  simp [endpoints,List.mem_flatMap,List.mem_map]

theorem endpoints_count (f : Form) :
    (endpoints f).length = (starts f).dedup.length * (ends f).dedup.length := by
  simp [endpoints,List.length_flatMap,List.map_const',List.sum_replicate]

def findBad (f : Form) : Option (Nat × Nat) :=
  (endpoints f).find? fun p => pairBad f p.1 p.2

theorem findBad_sound {f : Form} {u v : Nat} (hit : findBad f = some (u,v)) :
    u ∈ starts f ∧ v ∈ ends f ∧ pairBad f u v = true := by
  change (endpoints f).find? (fun p => pairBad f p.1 p.2) = some (u,v) at hit
  have ends := endpoints_iff.mp (List.mem_of_find?_eq_some hit)
  have seen := List.find?_some (p := fun p : Nat × Nat => pairBad f p.1 p.2)
    (a := (u,v)) (l := endpoints f) hit
  exact ⟨ends.1,ends.2,seen⟩

theorem findBad_complete {f : Form} (miss : findBad f = none) :
    ∀ u ∈ starts f,∀ v ∈ ends f,pairBad f u v ≠ true := by
  intro u hu v hv hit
  exact (List.find?_eq_none.mp miss) (u,v) (endpoints_iff.mpr ⟨hu,hv⟩) hit

def checkTernary (f : Form) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then some (findBad f).isNone else none

theorem checkTernary_total (f : Form) :
    (∃ b,checkTernary f = some b) ↔ ∀ r ∈ f,r.length ≤ 3 := by
  have fits : (f.all fun r => decide (r.length ≤ 3)) = true ↔ ∀ r ∈ f,r.length ≤ 3 := by
    simp [List.all_eq_true]
  rw [← fits]
  cases h : f.all (fun r => decide (r.length ≤ 3)) <;> simp [checkTernary,h]

theorem findBad_none_iff {f : Form} (width : ∀ r ∈ f,r.length ≤ 3) :
    findBad f = none ↔ Faithful f := by
  constructor
  · intro miss
    apply (faithful_iff_induced_contains_clause f).mpr
    intro u hu v hv s offU offV path
    classical
    by_contra noRow
    obtain ⟨p,hp,q,hq,bad⟩ := clash_finds_pair hu hv offU offV path noRow
    exact findBad_complete miss p hp q hq bad
  · intro good
    cases found : findBad f with
    | none => rfl
    | some p =>
      obtain ⟨u,v⟩ := p
      have ⟨hu,hv,bad⟩ := findBad_sound found
      have ⟨model,collision⟩ := pairBad_witness width hu hv bad
      exact ((merge_faithful_iff f).mp good _ model collision).elim

theorem checkTernary_exact {f : Form} {b : Bool} (hit : checkTernary f = some b) :
    b = true ↔ Faithful f := by
  have width := (checkTernary_total f).mp ⟨b,hit⟩
  have fits : (f.all fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr))
  have eq : (findBad f).isNone = b := by simpa [checkTernary,fits] using hit
  rw [← eq,← findBad_none_iff width]
  cases findBad f <;> simp

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.TernarySharing
