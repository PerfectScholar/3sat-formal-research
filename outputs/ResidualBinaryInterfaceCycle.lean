import ResidualBinaryInterface

/-! A guarded odd cycle imposes a boundary disjunction at every interior size. -/
namespace CanonicalResidual.BinaryInterface.OddCycle

open Cslib.Logic.PL
open TwoTerminal (Allowed Closed localRows outsideRows mem_local)

def name (i : Nat) : Nat := 10+i

def inside (k : Nat) : List Nat := (List.range (2*k+1)).map name

def region (k : Nat) : TwoTerminal.Region := ((0,1),inside k)

theorem mem_inside {k i : Nat} (within : i ≤ 2*k) : name i ∈ inside k :=
  List.mem_map_of_mem (List.mem_range.mpr (by omega))

theorem inside_ge {k v : Nat} (h : v ∈ inside k) : 10 ≤ v := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  unfold name
  omega

def edge (guard i j : Nat) : CNF Nat :=
  [[(guard,true),(name i,true),(name j,true)], [(guard,true),(name i,false),(name j,false)]]

def path (k : Nat) : CNF Nat := (List.range (2*k)).flatMap (fun i => edge 0 i (i+1))

def body (k : Nat) : CNF Nat := path k ++ edge 1 (2*k) 0

def frame : CNF Nat :=
  [[(0,true),(1,true),(2,true)], [(1,true),(2,true),(3,true)],
   [(2,true),(3,true),(4,true)], [(3,true),(4,true),(0,true)],
   [(4,true),(0,true),(1,true)], [(0,false),(1,false),(3,false)],
   [(0,false),(2,false),(3,false)], [(0,false),(2,false),(4,false)],
   [(1,false),(2,false),(4,false)], [(1,false),(3,false),(4,false)]]

def formula (k : Nat) : CNF Nat := frame ++ body k

private theorem edge_eval (a : Nat → Bool) (g i j : Nat) :
    (edge g i j).eval a = true ↔ a g = true ∨ a (name i) ≠ a (name j) := by
  cases hg : a g <;> cases hi : a (name i) <;> cases hj : a (name j) <;>
    simp [edge,CNF.eval_cons,Clause.eval_cons,Literal.eval,hg,hi,hj]

private theorem path_eval (k : Nat) (a : Nat → Bool) :
    (path k).eval a = true ↔
      ∀ i < 2*k, a 0 = true ∨ a (name i) ≠ a (name (i+1)) := by
  constructor
  · intro yes i hi
    apply (edge_eval a 0 i (i+1)).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hr⟩)
  · intro each
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,hi,seen⟩ := List.mem_flatMap.mp hr
    exact (CNF.eval_eq_true_iff ..).mp ((edge_eval a 0 i (i+1)).mpr
      (each i (List.mem_range.mp hi))) r seen

private theorem body_eval (k : Nat) (a : Nat → Bool) :
    (body k).eval a = true ↔
      (∀ i < 2*k, a 0 = true ∨ a (name i) ≠ a (name (i+1))) ∧
      (a 1 = true ∨ a (name (2*k)) ≠ a (name 0)) := by
  rw [body,CNF.eval_append,Bool.and_eq_true,path_eval,edge_eval]

private theorem bool_eq_of_ne_twice (x y z : Bool) (xy : x ≠ y) (yz : y ≠ z) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

private theorem path_ends (a : Nat → Bool) (k : Nat)
    (edges : ∀ i < 2*k, a (name i) ≠ a (name (i+1))) :
    a (name 0) = a (name (2*k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have smaller := ih (fun i hi => edges i (by omega))
    have first := edges (2*k) (by omega)
    have next := edges (2*k+1) (by omega)
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    exact smaller.trans (bool_eq_of_ne_twice _ _ _ first next)

theorem body_exact {k : Nat} (positive : 0 < k) (a : Nat → Bool) :
    (∃ b : Nat → Bool, (∀ v ∉ inside k, b v = a v) ∧ (body k).eval b = true) ↔
      a 0 = true ∨ a 1 = true := by
  have off0 : 0 ∉ inside k := fun h => by have h := inside_ge h; omega
  have off1 : 1 ∉ inside k := fun h => by have h := inside_ge h; omega
  constructor
  · rintro ⟨b,agrees,holds⟩
    obtain ⟨edges,close⟩ := (body_eval k b).mp holds
    by_cases on : b 0 = true
    · exact Or.inl ((agrees 0 off0).symm.trans on)
    · have eq := path_ends b k (fun i hi => (edges i hi).resolve_left on)
      exact Or.inr ((agrees 1 off1).symm.trans (close.resolve_right (by simp [eq])))
  · intro allowed
    let b (v : Nat) : Bool := if v ∈ inside k then
      if a 0 then decide (v = name (2*k)) else decide ((v-10)%2 = 1)
      else a v
    have agrees : ∀ v ∉ inside k, b v = a v := fun v h => by simp [b,h]
    have atVertex {i : Nat} (hi : i ≤ 2*k) :
        b (name i) = if a 0 then decide (i = 2*k) else decide (i%2 = 1) := by
      simp only [b,ite_eq_left (mem_inside hi)]
      simp [name]
    refine ⟨b,agrees,(body_eval k b).mpr ?_⟩
    cases hx : a 0 with
    | false =>
      refine ⟨fun i hi => Or.inr ?_,Or.inl ((agrees 1 off1).trans (allowed.resolve_left (by simp [hx])))⟩
      rw [atVertex (show i ≤ 2*k by omega),atVertex (show i+1 ≤ 2*k by omega)]
      by_cases odd : i%2 = 1
      · have evenNext : (i+1)%2 ≠ 1 := by omega
        simp [hx,odd,evenNext]
      · have oddNext : (i+1)%2 = 1 := by omega
        simp [hx,odd,oddNext]
    | true =>
      refine ⟨fun _ _ => Or.inl ((agrees 0 off0).trans hx),Or.inr ?_⟩
      rw [atVertex (show 2*k ≤ 2*k by omega),atVertex (show 0 ≤ 2*k by omega)]
      simp [hx,show 0 ≠ 2*k by omega]

private theorem edge_rows {g i j : Nat} {r : Clause Nat} (h : r ∈ edge g i j) :
    ∃ s : Bool, r = [(g,true),(name i,s),(name j,s)] := by
  simp only [edge,List.mem_cons,List.not_mem_nil,or_false] at h
  exact h.elim (fun eq => ⟨true,eq⟩) (fun eq => ⟨false,eq⟩)

private theorem body_rows {k : Nat} {r : Clause Nat} (h : r ∈ body k) :
    ∃ g i j : Nat, ∃ s : Bool, (g = 0 ∨ g = 1) ∧ i ≤ 2*k ∧ j ≤ 2*k ∧
      r = [(g,true),(name i,s),(name j,s)] := by
  rcases List.mem_append.mp h with pathRow | closing
  · obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp pathRow
    have bound := List.mem_range.mp hi
    obtain ⟨s,rfl⟩ := edge_rows hr
    exact ⟨0,i,i+1,s,Or.inl rfl,by omega,by omega,rfl⟩
  · obtain ⟨s,rfl⟩ := edge_rows closing
    exact ⟨1,2*k,0,s,Or.inr rfl,le_rfl,by omega,rfl⟩

private theorem frame_names {r : Clause Nat} (hr : r ∈ frame) {l : Literal Nat} (hl : l ∈ r) :
    l.1 < 10 := by
  have all : (frame.all fun r => r.all fun l => decide (l.1 < 10)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all r hr) l hl)

private theorem frame_untouched (k : Nat) {r : Clause Nat} (hr : r ∈ frame) :
    TwoTerminal.touches (inside k) r = false := by
  cases found : TwoTerminal.touches (inside k) r
  · rfl
  · obtain ⟨l,hl,here⟩ := (TwoTerminal.touches_iff _ _).mp found
    have ge := inside_ge here
    have lt := frame_names hr hl
    omega

private theorem body_touched (k : Nat) {r : Clause Nat} (hr : r ∈ body k) :
    TwoTerminal.touches (inside k) r = true := by
  obtain ⟨g,i,j,s,_,hi,_,rfl⟩ := body_rows hr
  exact (TwoTerminal.touches_iff _ _).mpr ⟨(name i,s),by simp,mem_inside hi⟩

theorem local_eq (k : Nat) : localRows (formula k) (region k).2 = body k := by
  have dropFrame : frame.filter (TwoTerminal.touches (inside k)) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ hr => by simp [frame_untouched k hr])
  have keepBody : (body k).filter (TwoTerminal.touches (inside k)) = body k :=
    List.filter_eq_self.mpr (fun _ hr => body_touched k hr)
  simp [localRows,formula,region,dropFrame,keepBody]

theorem outside_eq (k : Nat) : outsideRows (formula k) (region k).2 = frame := by
  have keepFrame : frame.filter (fun r => !TwoTerminal.touches (inside k) r) = frame :=
    List.filter_eq_self.mpr (fun _ hr => by simp [frame_untouched k hr])
  have dropBody : (body k).filter (fun r => !TwoTerminal.touches (inside k) r) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ hr => by simp [body_touched k hr])
  simp [outsideRows,formula,region,keepFrame,dropBody]

private theorem inside_live {k v : Nat} (used : v ∈ inside k) : v ∈ (formula k).distinctVars := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  have within := List.mem_range.mp hi
  let row (g i j : Nat) : Clause Nat := [(g,true),(name i,true),(name j,true)]
  have closing : row 1 (2*k) 0 ∈ body k := List.mem_append_right _ (by simp [edge,row])
  apply CNF.mem_distinctVars.mpr
  apply CNF.mem_vars.mpr
  by_cases lt : i < 2*k
  · have listed : row 0 i (i+1) ∈ path k :=
      List.mem_flatMap.mpr ⟨i,List.mem_range.mpr lt,by simp [edge,row]⟩
    exact ⟨_,List.mem_append_right _ (List.mem_append_left _ listed),true,by simp [row]⟩
  · have eq : i = 2*k := by omega
    subst i
    exact ⟨_,List.mem_append_right _ closing,true,by simp [row]⟩

theorem layout (k : Nat) :
    Allowed (formula k) (inside k).length (region k).1 (region k).2 := by
  change 0 ≠ (1 : Nat) ∧ 0 ∉ inside k ∧ 1 ∉ inside k ∧ inside k ≠ [] ∧
    inside k ⊆ (formula k).distinctVars ∧ (inside k).length ≤ (inside k).length ∧
    Closed (formula k) (0,1) (inside k)
  refine ⟨by decide,(fun h => by have h := inside_ge h; omega),
    (fun h => by have h := inside_ge h; omega),List.ne_nil_of_mem (mem_inside (i := 0) (k := k) (by omega)),
    (fun _ h => inside_live h),le_rfl,?_⟩
  intro r hr l hl
  change r ∈ localRows (formula k) (region k).2 at hr
  rw [local_eq] at hr
  obtain ⟨g,i,j,s,guard,hi,hj,rfl⟩ := body_rows hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact Or.inr guard
  · exact Or.inl (mem_inside hi)
  · exact Or.inl (mem_inside hj)

theorem binary (k : Nat) : binaryPhases (formula k) (region k) = true := by
  apply binaryPhases_of_strip
  intro r hr
  rw [local_eq] at hr
  obtain ⟨g,i,j,s,guard,_,_,rfl⟩ := body_rows hr
  rcases guard with rfl | rfl <;> simp [strip,region,name] <;>
    exact List.length_filter_le _ _

theorem summarize_disjunction {k : Nat} (positive : 0 < k) (a : Nat → Bool) :
    (summarize (formula k) (region k)).eval a = true ↔ a 0 = true ∨ a 1 = true := by
  refine (summarize_exact (layout k) (binary k) a).trans ?_
  rw [local_eq]
  exact body_exact positive a

theorem summarize_single {k : Nat} (positive : 0 < k) :
    summarize (formula k) (region k) = [[(0,true),(1,true)]] := by
  have rejectPair (p : Bool × Bool) :
      reject (TwoTerminal.specification (formula k) (region k).1 (region k).2 p.1 p.2) =
        (!p.1 && !p.2) := by
    let a (v : Nat) : Bool := if v = 0 then p.1 else p.2
    have result : reject (TwoTerminal.specification (formula k) (region k).1 (region k).2 p.1 p.2) = false ↔
        p.1 = true ∨ p.2 = true := by
      have h := (TwoTerminal.summarizeWith_eval reject (formula k) (region k).1 (region k).2 a).symm.trans
        (summarize_disjunction positive a)
      simpa [a,region] using h
    cases h : reject (TwoTerminal.specification (formula k) (region k).1 (region k).2 p.1 p.2) <;>
      cases hp : p.1 <;> cases hq : p.2 <;> simp_all
  unfold summarize TwoTerminal.summarizeWith
  simp only [rejectPair]
  rfl

theorem replace_cycle {k : Nat} (positive : 0 < k) :
    replace (formula k) (region k) = frame ++ [[(0,true),(1,true)]] := by
  unfold replace
  rw [outside_eq,summarize_single positive]

end CanonicalResidual.BinaryInterface.OddCycle

#print axioms CanonicalResidual.BinaryInterface.OddCycle.body_exact
#print axioms CanonicalResidual.BinaryInterface.OddCycle.summarize_disjunction
#print axioms CanonicalResidual.BinaryInterface.OddCycle.replace_cycle
