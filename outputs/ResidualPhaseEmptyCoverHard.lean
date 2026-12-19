import ResidualPhaseGuardCoverSymbolicPivot
import ResidualCrossingCore

/-! Verification of a supplied empty-body cover can encode satisfiability
even when the union of the two sides has an explicit binary summary. -/
namespace CanonicalResidual.ProjectionWidth.GuardCover.EmptyCover

open Cslib.Logic.PL
open Symbolic (Cut Binary faces)
open CrossingCore (slot triple_slots)

def dataName (v : Nat) : Nat := 4*v+4
def firstName (i : Nat) : Nat := 4*i+2
def secondName (i : Nat) : Nat := 4*i+3
def carry (l : Literal Nat) : Literal Nat := (dataName l.1,l.2)

def names (f : CNF Nat) : List Nat :=
  [0,1] ++ (List.range f.length).flatMap fun i => [firstName i,secondName i]

def dormant (f : CNF Nat) (b : Bool) : CNF Nat :=
  (names f).map fun v => [(v,b)]

def phases (f : CNF Nat) : Unate.Phases := (dormant f false,dormant f true)

def permitted : Clause Nat := [(0,true),(1,false)]

def pins (i : Nat) : CNF Nat :=
  [[(0,true),(firstName i,false)],[(0,true),(secondName i,false)],
   [(1,false),(firstName i,true)],[(1,false),(secondName i,true)]]

def links (c : Clause Nat) (i : Nat) : CNF Nat :=
  [[(0,false),carry (slot c 0),(firstName i,true)],
   [(firstName i,false),carry (slot c 1),(secondName i,true)],
   [(secondName i,false),carry (slot c 2),(1,true)]]

def block (item : Clause Nat × Nat) : CNF Nat := pins item.2 ++ links item.1 item.2

def proposed (f : CNF Nat) : CNF Nat := permitted :: f.zipIdx.flatMap block

def exactBinary (f : CNF Nat) : CNF Nat :=
  (names f).flatMap fun v => [[(0,false),(v,true)],[(0,true),(v,false)]]

def cut (f : CNF Nat) : Cut := names f ++ (proposed f).flatten.map Prod.fst

theorem dormant_eval (f : CNF Nat) (b : Bool) (a : Nat → Bool) :
    (dormant f b).eval a = true ↔ ∀ v ∈ names f, a v = b := by
  simp [dormant,CNF.eval_map_eq_true_iff,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem model_dormant (f : CNF Nat) (a : Nat → Bool) :
    Unate.model (phases f) a ↔ ∀ v ∈ names f, a v = a 0 := by
  simp only [Unate.model,phases,dormant_eval]
  constructor
  · rintro (all | all) v hv
    · exact (all v hv).trans (all 0 (by simp [names])).symm
    · exact (all v hv).trans (all 0 (by simp [names])).symm
  · intro same
    cases h : a 0
    · exact Or.inl fun v hv => (same v hv).trans h
    · exact Or.inr fun v hv => (same v hv).trans h

theorem exactBinary_spec (f : CNF Nat) (a : Nat → Bool) :
    (exactBinary f).eval a = true ↔ Unate.model (phases f) a := by
  rw [model_dormant, CNF.eval_eq_true_iff]
  have pair (v : Nat) :
      (∀ r ∈ ([[(0,false),(v,true)],[(0,true),(v,false)]] : CNF Nat), r.eval a = true) ↔
        a v = a 0 := by
    simp only [List.forall_mem_cons,Clause.eval_cons,
      Clause.eval_nil,Bool.or_false,Literal.eval,beq_iff_eq,Bool.or_eq_true]
    cases h : a 0 <;> cases k : a v <;> simp
  constructor
  · intro h v hv
    exact (pair v).mp fun r hr => h r (List.mem_flatMap.mpr ⟨v,hv,hr⟩)
  · intro h r hr
    obtain ⟨v,hv,allowed⟩ := List.mem_flatMap.mp hr
    exact (pair v).mpr (h v hv) r allowed

theorem dormant_width (f : CNF Nat) (b : Bool) : Binary (dormant f b) := by
  intro c hc
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
  simp

theorem exactBinary_width (f : CNF Nat) : Binary (exactBinary f) := by
  intro c hc
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp hc
  rcases List.mem_cons.mp h with rfl | single
  · simp
  · obtain rfl := List.mem_singleton.mp single
    simp

theorem proposed_width (f : CNF Nat) : ∀ c ∈ proposed f, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · decide
  · obtain ⟨⟨r,i⟩,_,h⟩ := List.mem_flatMap.mp hc
    simp only [block,pins,links,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem proposed_count (f : CNF Nat) : (proposed f).length = 7*f.length+1 := by
  have count (items : List (Clause Nat × Nat)) :
      (items.flatMap block).length = 7*items.length := by
    induction items with
    | nil => simp
    | cons head rest ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      have size : (block head).length = 7 := rfl
      rw [size,Nat.add_comm]
  rw [proposed,List.length_cons,count,List.length_zipIdx]

private theorem named {f : CNF Nat} {i : Nat} (hi : i < f.length) :
    firstName i ∈ names f ∧ secondName i ∈ names f := by
  have hit := List.mem_range.mpr hi
  exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hit,by simp⟩),
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hit,by simp⟩)⟩

private theorem paired_index {f : CNF Nat} {c : Clause Nat} {i : Nat} (used : (c,i) ∈ f.zipIdx) :
    f[i]? = some c ∧ i < f.length := by
  have h : f[i]? = some c := List.mem_zipIdx_iff_getElem?.mp used
  refine ⟨h,?_⟩
  by_contra! off
  simp [List.getElem?_eq_none off] at h

theorem pins_eval (i : Nat) (a : Nat → Bool) :
    (pins i).eval a = true ↔
      (a 0 = false → a (firstName i) = false ∧ a (secondName i) = false) ∧
      (a 1 = true → a (firstName i) = true ∧ a (secondName i) = true) := by
  simp only [pins,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Clause.eval_cons,Clause.eval_nil,Bool.or_false,
    Literal.eval,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true]
  generalize a 0 = p
  generalize a 1 = q
  cases p <;> cases q <;> simp [and_assoc]

private theorem permitted_eval (a : Nat → Bool) :
    permitted.eval a = true ↔ a 0 = true ∨ a 1 = false := by
  simp [permitted,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true]

private theorem block_eval (a : Nat → Bool) (c : Clause Nat) (i : Nat) :
    (block (c,i)).eval a = true ↔ (pins i).eval a = true ∧ (links c i).eval a = true := by
  simp [block,CNF.eval_append,Bool.and_eq_true]

private theorem proposed_eval (f : CNF Nat) (a : Nat → Bool) :
    (proposed f).eval a = true ↔ permitted.eval a = true ∧
      ∀ c i, (c,i) ∈ f.zipIdx → (pins i).eval a = true ∧ (links c i).eval a = true := by
  rw [proposed,CNF.eval_cons,Bool.and_eq_true]
  apply and_congr_right
  intro _
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all c i hc
    apply (block_eval a c i).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => all r (List.mem_flatMap.mpr ⟨(c,i),hc,hr⟩)
  · intro all r hr
    obtain ⟨⟨c,i⟩,hc,used⟩ := List.mem_flatMap.mp hr
    exact (CNF.eval_eq_true_iff ..).mp ((block_eval a c i).mpr (all c i hc)) r used

theorem dormant_proposed (f : CNF Nat) (b : Bool) (a : Nat → Bool)
    (sat : (dormant f b).eval a = true) : (proposed f).eval a = true := by
  have h := (dormant_eval ..).mp sat
  have x := h 0 (by simp [names])
  have y := h 1 (by simp [names])
  apply (proposed_eval f a).mpr
  refine ⟨(permitted_eval a).mpr (by cases b <;> simp_all),?_⟩
  intro c i hi
  obtain ⟨u,v⟩ := named (paired_index hi).2
  have u := h _ u
  have v := h _ v
  refine ⟨(pins_eval i a).mpr (by cases b <;> simp_all),?_⟩
  cases b <;> simp [links,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
    Clause.eval_nil,Literal.eval,x,y,u,v]

theorem missed_activated (f : CNF Nat) (a : Nat → Bool) (yes : (proposed f).eval a = true) :
    ¬ Unate.model (phases f) a ↔ a 0 = true ∧ a 1 = false := by
  have masks := (proposed_eval f a).mp yes
  have modes := (permitted_eval a).mp masks.1
  constructor
  · intro no
    by_contra wrong
    have same : a 0 = a 1 := by
      cases x : a 0 <;> cases y : a 1 <;> simp_all
    apply no ((model_dormant ..).mpr ?_)
    intro v hv
    rcases List.mem_append.mp hv with top | tail
    · rcases List.mem_cons.mp top with rfl | other
      · rfl
      · obtain rfl := List.mem_singleton.mp other
        exact same.symm
    · obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp tail
      have pos := List.mem_range.mp hi
      let c := f[i]'pos
      have row : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem pos)
      have pin := (pins_eval i a).mp (masks.2 c i row).1
      have values : a (firstName i) = a 0 ∧ a (secondName i) = a 0 := by
        cases h : a 0
        · simpa only [h] using pin.1 h
        · simpa only [h] using pin.2 (same.symm.trans h)
      rcases List.mem_cons.mp ht with rfl | last
      · exact values.1
      · obtain rfl := List.mem_singleton.mp last
        exact values.2
  · rintro ⟨on,off⟩ legal
    have equals := (model_dormant ..).mp legal 1 (by simp [names])
    simp [on,off] at equals

private def serial (x y z u v : Bool) : Bool :=
  (x || u) && (!u || y || v) && (!v || z)

private theorem serial_projects (x y z u v : Bool) :
    serial x y z u v = true → (x || y || z) = true := by
  revert x y z u v
  decide

private theorem serial_witness (x y z : Bool) :
    serial x y z (!x) (!(x || y)) = (x || y || z) := by
  revert x y z
  decide

private theorem active_links (c : Clause Nat) (i : Nat) (a : Nat → Bool)
    (on : a 0 = true) (off : a 1 = false) :
    (links c i).eval a =
      serial ((slot c 0).eval (a ∘ dataName)) ((slot c 1).eval (a ∘ dataName))
        ((slot c 2).eval (a ∘ dataName)) (a (firstName i)) (a (secondName i)) := by
  simp only [serial,links,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval,carry,on,off,Function.comp_apply,beq_true,beq_false,Bool.not_true,
    Bool.false_or,Bool.and_assoc,Bool.or_assoc]

private theorem eval_slots {c : Clause Nat} (width : c.length = 3) (a : Nat → Bool) :
    c.eval a = ((slot c 0).eval a || (slot c 1).eval a || (slot c 2).eval a) := by
  conv_lhs => rw [triple_slots width]
  simp [Clause.eval_cons,Clause.eval_nil,Bool.or_assoc]

private def lift (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v = 0 then true else if v = 1 then false else if v % 4 = 0 then a ((v-4)/4)
  else if v % 4 = 2 then !((slot (f.getD (v/4) []) 0).eval a)
  else !((slot (f.getD (v/4) []) 0).eval a || (slot (f.getD (v/4) []) 1).eval a)

private theorem lift_data (f : CNF Nat) (a : Nat → Bool) : lift f a ∘ dataName = a := by
  funext v
  have no : 4*v+4 ≠ 1 := by omega
  have rem : (4*v+4)%4=0 := by omega
  simp [lift,dataName,no,rem]

private theorem lift_first {f : CNF Nat} (a : Nat → Bool) {c : Clause Nat} {i : Nat}
    (used : (c,i) ∈ f.zipIdx) : lift f a (firstName i) = !((slot c 0).eval a) := by
  have no : 4*i+2 ≠ 1 := by omega
  have rem : (4*i+2)%4=2 := by omega
  have div : (4*i+2)/4=i := by omega
  simp [lift,firstName,no,rem,div,List.getD_eq_getElem?_getD,(paired_index used).1]

private theorem lift_second {f : CNF Nat} (a : Nat → Bool) {c : Clause Nat} {i : Nat}
    (used : (c,i) ∈ f.zipIdx) : lift f a (secondName i) = !((slot c 0).eval a || (slot c 1).eval a) := by
  have no : 4*i+3 ≠ 1 := by omega
  have rem : (4*i+3)%4=3 := by omega
  have div : (4*i+3)/4=i := by omega
  simp [lift,secondName,no,rem,div,List.getD_eq_getElem?_getD,(paired_index used).1]

theorem counter_iff (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    (∃ a : Nat → Bool, (proposed f).eval a = true ∧ ¬ Unate.model (phases f) a) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes,miss⟩
    obtain ⟨on,off⟩ := (missed_activated f a yes).mp miss
    refine ⟨a ∘ dataName,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    obtain ⟨i,entry⟩ := List.mem_iff_getElem?.mp hc
    have index : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr entry
    have good := ((proposed_eval f a).mp yes).2 c i index
    rw [active_links c i a on off] at good
    exact (eval_slots (width c hc) _).trans (serial_projects _ _ _ _ _ good.2)
  · rintro ⟨a,yes⟩
    have on : lift f a 0 = true := rfl
    have off : lift f a 1 = false := rfl
    have model : (proposed f).eval (lift f a) = true := by
      apply (proposed_eval f _).mpr
      refine ⟨(permitted_eval _).mpr (Or.inl on),?_⟩
      intro c i hi
      have source : c ∈ f := List.mem_iff_getElem?.mpr ⟨i,(paired_index hi).1⟩
      have ok := (CNF.eval_eq_true_iff ..).mp yes c source
      refine ⟨(pins_eval i _).mpr (by simp [on,off]),?_⟩
      rw [active_links c i _ on off,lift_data,lift_first a hi,lift_second a hi,serial_witness,
        ← eval_slots (width c source)]
      exact ok
    exact ⟨lift f a,model,(missed_activated f _ model).mpr ⟨on,off⟩⟩

end CanonicalResidual.ProjectionWidth.GuardCover.EmptyCover
