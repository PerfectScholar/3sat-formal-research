import ResidualCyclicWindowRecoveryNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (proposed Layout cycleProbe)

set_option maxRecDepth 22500
set_option maxHeartbeats 7500000

abbrev Bank := List (Bag × Table)

def prepare (f : Formula) (order : List Nat) : Bank :=
  (bags order).map (fun q => (q,table f q))

def filterUnit (l : Literal Nat) (entry : Bag × Table) : Table :=
  if (names entry.1).contains l.1 then
    entry.2.filter (fun p => l.eval (valuation entry.1 p.1 p.2))
  else entry.2

def accepts (bank : Bank) (l : Literal Nat) : Bool :=
  let code := bank.map (filterUnit l)
  states.any (follows code)

def inspectExtra (job : Clause Nat × Formula) (order : List Nat) : Option Bool :=
  if valid job.2 order then
    let bank := prepare job.2 order
    some (job.1.any (accepts bank))
  else none

theorem patch_table (f : Formula) (q : Bag) (l : Literal Nat) :
    filterUnit l (q,table f q) = table ([l] :: f) q := by
  by_cases h : (names q).contains l.1 = true
  · simp only [filterUnit,h,ite_true,table,List.filter_filter]
    have flag : contained q [l] = true := by simpa [contained] using h
    apply List.filter_congr
    intro p _
    simp only [transition,inside,List.filter_cons,flag,ite_true,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,
      Bool.or_false]
    cases p.1.2.1 <;> cases p.1.2.2 <;> cases p.2.1 <;> cases p.2.2.1 <;> simp
  · have absent : contained q [l] = false := by
      simpa [contained] using Bool.eq_false_of_not_eq_true h
    have missing := Bool.eq_false_of_not_eq_true h
    simp only [filterUnit,missing,Bool.false_eq_true,ite_false,table,transition,inside,List.filter_cons,absent]

theorem patch_compiled (f : Formula) (order : List Nat) (l : Literal Nat) :
    (prepare f order).map (filterUnit l) = compile ([l] :: f) order := by
  simp only [prepare,compile,List.map_map]
  exact List.map_congr_left (fun q _ => patch_table f q l)

theorem bag_names_mem {order : List Nat} {q : Bag} (used : q ∈ bags order)
    {v : Nat} (localName : v ∈ names q) : v ∈ order := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  have length_pos : 0 < order.length := Nat.zero_lt_of_lt (List.mem_range.mp hi)
  have live (j : Nat) : nameAt order j ∈ order := by
    rw [nameAt,List.getD_eq_getElem _ _ (Nat.mod_lt _ length_pos)]
    exact List.getElem_mem _
  simp only [bagAt,names,List.mem_cons,List.not_mem_nil,or_false] at localName
  rcases localName with rfl | rfl | rfl | rfl <;> exact live _

private theorem name_has_bag {order : List Nat} {v : Nat} (used : v ∈ order) :
    ∃ q ∈ bags order, v ∈ names q := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp used
  refine ⟨bagAt order i,List.mem_map_of_mem (List.mem_range.mpr hi),?_⟩
  have same : nameAt order i = v := by
    rw [nameAt,Nat.mod_eq_of_lt hi,List.getD_eq_getElem _ _ hi]
    exact eq
  simp [names,bagAt,same]

theorem covered_name {f : Formula} {order : List Nat} (ready : valid f order = true)
    {r : Clause Nat} (hr : r ∈ f) {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ order := by
  obtain ⟨q,chosen,inside⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2 r hr)
  exact bag_names_mem chosen (List.contains_iff_mem.mp (List.all_eq_true.mp inside l hl))

theorem valid_unit {f : Formula} {order : List Nat} (ready : valid f order = true)
    {l : Literal Nat} (used : l.1 ∈ order) : valid ([l] :: f) order = true := by
  obtain ⟨q,hq,seen⟩ := name_has_bag used
  have row : (bags order).any (fun q => contained q [l]) = true :=
    List.any_eq_true.mpr ⟨q,hq,by simpa [contained] using List.contains_iff_mem.mpr seen⟩
  simp only [valid,covers,List.all_cons,row,Bool.true_and] at ready ⊢
  exact ready

private theorem external_unit {f : Formula} {order : List Nat} (ready : valid f order = true)
    {l : Literal Nat} (fresh : l.1 ∉ order) : f.Satisfiable ↔ CNF.Satisfiable ([l] :: f) := by
  constructor
  · rintro ⟨a,model⟩
    let b (v : Nat) := if v = l.1 then l.2 else a v
    have entry : Clause.eval b [l] = true := by simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,b]
    have rest : f.eval b = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      rw [Clause.eval_congr (fun k hk => ?_)]
      · exact (CNF.eval_eq_true_iff ..).mp model r hr
      · have diff : k.1 ≠ l.1 := fun same => fresh (same ▸ covered_name ready hr hk)
        simp [b,diff]
    exact ⟨b,by simp [CNF.eval_cons,entry,rest]⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(Bool.and_eq_true_iff.mp model).2⟩

theorem accepts_exact {f : Formula} {order : List Nat} (ready : valid f order = true) (l : Literal Nat) :
    accepts (prepare f order) l = true ↔ CNF.Satisfiable ([l] :: f) := by
  by_cases on : l.1 ∈ order
  · unfold accepts
    rw [patch_compiled]
    exact exhaust_exact (valid_unit ready on)
  · have code : (prepare f order).map (filterUnit l) = compile f order := by
      simp only [prepare,compile,List.map_map]
      apply List.map_congr_left
      intro q used
      have outside : (names q).contains l.1 = false := Bool.eq_false_of_not_eq_true
        (fun known => on (bag_names_mem used (List.contains_iff_mem.mp known)))
      change filterUnit l (q,table f q) = table f q
      simp only [filterUnit,outside,Bool.false_eq_true,ite_false]
    unfold accepts
    rw [code]
    exact (exhaust_exact ready).trans (external_unit ready on)

private theorem extra_exact {f : Formula} {order : List Nat} (ready : valid f order = true) (row : Clause Nat) :
    row.any (accepts (prepare f order)) = true ↔ CNF.Satisfiable (row :: f) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l,used,test⟩
    obtain ⟨a,model⟩ := (accepts_exact ready l).mp test
    have ⟨unit,rest⟩ := Bool.and_eq_true_iff.mp model
    have yes : a l.1 = l.2 := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using unit
    have rowYes : Clause.eval a row = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,yes⟩
    exact ⟨a,Bool.and_eq_true_iff.mpr ⟨rowYes,rest⟩⟩
  · rintro ⟨a,model⟩
    have ⟨top,rest⟩ := Bool.and_eq_true_iff.mp model
    obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp top
    refine ⟨l,used,(accepts_exact ready l).mpr ⟨a,?_⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨by simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,yes],rest⟩

theorem inspectExtra_exact {job : Clause Nat × Formula} {order : List Nat} {b : Bool}
    (verdict : inspectExtra job order = some b) : b = true ↔ CNF.Satisfiable (job.1 :: job.2) := by
  unfold inspectExtra at verdict
  split at verdict
  · rename_i ready
    exact (Option.some.inj verdict) ▸ extra_exact ready job.1
  · cases verdict

def recoverExtra (job : Clause Nat × Formula) : Option Bool :=
  (proposed job.2).findSome? (inspectExtra job)

theorem first_some {α : Type} {data : List α} {test : α → Option Bool} {answer : Bool}
    (verdict : data.findSome? test = some answer) : ∃ a ∈ data, test a = some answer := by
  obtain ⟨pre,a,post,eq,ok,_⟩ := List.findSome?_eq_some_iff.mp verdict
  exact ⟨a,by simp [eq],ok⟩

theorem first_exists {α : Type} (data : List α) (test : α → Option Bool) :
    (∃ b, data.findSome? test = some b) ↔ ∃ a ∈ data, ∃ b, test a = some b := by
  constructor
  · rintro ⟨b,result⟩
    obtain ⟨a,seen,ok⟩ := first_some result
    exact ⟨a,seen,b,ok⟩
  · rintro ⟨a,seen,b,ok⟩
    cases result : data.findSome? test with
    | some answer => exact ⟨answer,rfl⟩
    | none =>
      have wrong := List.findSome?_eq_none_iff.mp result a seen
      simp [ok] at wrong

theorem recoverExtra_exact {job : Clause Nat × Formula} {b : Bool}
    (verdict : recoverExtra job = some b) : b = true ↔ CNF.Satisfiable (job.1 :: job.2) := by
  obtain ⟨order,_,result⟩ := first_some verdict
  exact inspectExtra_exact result

theorem recoverExtra_scope (job : Clause Nat × Formula) :
    (∃ b, recoverExtra job = some b) ↔ ∃ b, cycleProbe job.2 = some b := by
  unfold recoverExtra cycleProbe
  rw [first_exists,first_exists]
  apply exists_congr
  intro order
  apply and_congr_right
  intro _
  cases guard : valid job.2 order <;> simp [guard,inspectExtra,inspect]

theorem recoverExtra_total {n : Nat} {ren : Nat ↪ Nat} {f : Formula} (layout : Layout n ren f)
    (row : Clause Nat) : ∃ b, recoverExtra (row,f) = some b :=
  (recoverExtra_scope (row,f)).mpr (CommonNeighbors.cycleProbe_layout_total layout)

def splitAt (f : Formula) (i : Nat) : Clause Nat × Formula :=
  (f.getD i [],f.take i ++ f.drop (i+1))

def splits (f : Formula) : List (Clause Nat × Formula) :=
  (List.range f.length).map (splitAt f)

def extraProbe (f : Formula) : Option Bool := (splits f).findSome? recoverExtra

private theorem split_exact {f : Formula} {i : Nat} (used : i < f.length) (a : Nat → Bool) :
    CNF.eval a ((splitAt f i).1 :: (splitAt f i).2) = f.eval a := by
  have whole : f.take i ++ f[i] :: f.drop (i+1) = f := by
    rw [← List.drop_eq_getElem_cons used,List.take_append_drop]
  calc
    _ = CNF.eval a (f.take i ++ f[i] :: f.drop (i+1)) := by
      simp only [splitAt,List.getD_eq_getElem _ _ used,CNF.eval_cons,CNF.eval_append]
      exact Bool.and_left_comm ..
    _ = _ := congrArg (CNF.eval a) whole

theorem extraProbe_exact {f : Formula} {b : Bool} (verdict : extraProbe f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨job,used,answer⟩ := first_some verdict
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  exact (recoverExtra_exact answer).trans (exists_congr (fun a => by rw [split_exact (List.mem_range.mp hi)]))

theorem extraProbe_scope (f : Formula) :
    (∃ b, extraProbe f = some b) ↔
      ∃ i < f.length, ∃ b, cycleProbe (splitAt f i).2 = some b := by
  unfold extraProbe
  rw [first_exists]
  constructor
  · rintro ⟨job,used,result⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    exact ⟨i,List.mem_range.mp hi,(recoverExtra_scope _).mp result⟩
  · rintro ⟨i,hi,result⟩
    exact ⟨splitAt f i,List.mem_map_of_mem (List.mem_range.mpr hi),(recoverExtra_scope _).mpr result⟩

theorem extraProbe_total {f : Formula} {i n : Nat} {ren : Nat ↪ Nat} (used : i < f.length)
    (layout : Layout n ren (splitAt f i).2) : ∃ b, extraProbe f = some b :=
  (extraProbe_scope f).mpr ⟨i,used,CommonNeighbors.cycleProbe_layout_total layout⟩

#print axioms patch_compiled
#print axioms accepts_exact
#print axioms inspectExtra_exact
#print axioms recoverExtra_exact
#print axioms recoverExtra_scope
#print axioms recoverExtra_total
#print axioms extraProbe_exact
#print axioms extraProbe_scope
#print axioms extraProbe_total

end CanonicalResidual.SettledCutBarriers.CyclicWindow
