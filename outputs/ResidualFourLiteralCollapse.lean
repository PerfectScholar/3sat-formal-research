import ResidualFourLiteralReturn
import ResidualBoundedPivot

/-! Contract complementary width-four pairs before imposing a width-three bound on a two-pivot projection. -/
namespace CanonicalResidual.FourLiteralCollapse

open Cslib.Logic.PL
open ThreeLiteralClosure (alphabet ordered Lit)
open FourLiteralReturn (Mark rowMarks flipMark read)
open BoundedInputResolution (without)

abbrev Row := Clause Nat

def normal (f : CNF Nat) : CNF Nat := f.map (ordered (alphabet f))

def pool (g : CNF Nat) : List Mark :=
  (((g.filter fun r => r.length == 4).flatMap rowMarks)).dedup

def replaceable (m : List Mark) (r : Row) : Bool :=
  (r.length == 4) && (rowMarks r).any (fun p => m.contains (flipMark p))

def compact (f : CNF Nat) : CNF Nat :=
  let g := normal f
  let m := pool g
  (g.filter fun r => !replaceable m r) ++ read m

theorem normal_exact (f : CNF Nat) (a : Nat → Bool) : (normal f).eval a = true ↔ f.eval a = true := by
  simp only [normal,CNF.eval_eq_true_iff,List.forall_mem_map]
  exact forall_congr' fun r => forall_congr' fun used =>
    ThreeLiteralClosure.ordered_eval (ThreeLiteralClosure.alphabet_contains used) a

private theorem introduced {g : CNF Nat} {r : Row} (used : r ∈ g) (width : r.length = 4)
    {p : Mark} (stamped : p ∈ rowMarks r) : p ∈ pool g := by
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  exact ⟨r,List.mem_filter.mpr ⟨used,beq_iff_eq.mpr width⟩,stamped⟩

private theorem stamp_source {g : CNF Nat} {d : Row} {p : Lit} (mark : (d,p) ∈ pool g) :
    ∃ r ∈ g, p ∈ r ∧ without p r = d := by
  obtain ⟨r,listed,stamped⟩ := List.mem_flatMap.mp (List.mem_dedup.mp mark)
  obtain ⟨l,hit,eq⟩ := List.mem_map.mp stamped
  obtain ⟨same,rfl⟩ := Prod.mk.injEq .. |>.mp eq
  exact ⟨r,(List.mem_filter.mp listed).1,hit,same⟩

private theorem read_pair {m : List Mark} {p : Mark} (on : p ∈ m) (off : flipMark p ∈ m) :
    p.1 ∈ read m := by
  obtain ⟨d,v,b⟩ := p
  cases b
  · exact FourLiteralReturn.read_iff.mpr ⟨v,on,off⟩
  · exact FourLiteralReturn.read_iff.mpr ⟨v,off,on⟩

private theorem require_residue {r : Row} {p : Lit} {a : Nat → Bool}
    (opposes : a p.1 ≠ p.2) (good : r.eval a = true) : (without p r).eval a = true := by
  obtain ⟨q,used,satisfies⟩ := (Clause.eval_eq_true_iff ..).mp good
  have other : q ≠ p := by rintro rfl; exact opposes satisfies
  exact (Clause.eval_eq_true_iff ..).mpr ⟨q,List.mem_filter.mpr ⟨used,bne_iff_ne.mpr other⟩,satisfies⟩

private theorem read_sound {g : CNF Nat} {a : Nat → Bool} (good : g.eval a = true) :
    (read (pool g)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d used
  obtain ⟨v,left,right⟩ := FourLiteralReturn.read_iff.mp used
  obtain ⟨r,hr,_,one⟩ := stamp_source left
  obtain ⟨s,hs,_,two⟩ := stamp_source right
  cases av : a v
  · rw [← two]
    exact require_residue (by simp [av]) ((CNF.eval_eq_true_iff ..).mp good s hs)
  · rw [← one]
    exact require_residue (by simp [av]) ((CNF.eval_eq_true_iff ..).mp good r hr)

theorem compact_exact (f : CNF Nat) (a : Nat → Bool) : (compact f).eval a = true ↔ f.eval a = true := by
  let g := normal f
  let m := pool g
  rw [← normal_exact f a]
  change CNF.eval a ((g.filter fun r => !replaceable m r) ++ read m) = true ↔ g.eval a = true
  rw [CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨kept,new⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    cases h : replaceable m r
    · exact (CNF.eval_eq_true_iff ..).mp kept r (List.mem_filter.mpr ⟨used,by simp [h]⟩)
    · have parts : (r.length == 4) = true ∧
          (rowMarks r).any (fun p => m.contains (flipMark p)) = true := Bool.and_eq_true_iff.mp h
      obtain ⟨p,stamped,matched⟩ := List.any_eq_true.mp parts.2
      have known := introduced used (beq_iff_eq.mp parts.1) stamped
      have checked := read_pair known (List.contains_iff_mem.mp matched)
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp stamped
      obtain ⟨w,hw,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp new _ checked)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨w,(List.mem_filter.mp hw).1,yes⟩
  · intro good
    refine ⟨(CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp good r
      (List.mem_filter.mp used).1),read_sound good⟩

def projected (f : CNF Nat) (p q : Nat) : CNF Nat :=
  compact (BoundedPivot.output (BoundedPivot.output (f,p),q))

theorem projected_exact (f : CNF Nat) (p q : Nat) (a : Nat → Bool) :
    (projected f p q).eval a = true ↔ ∃ x y : Bool,
      f.eval (Function.update (Function.update a q y) p x) = true := by
  simp only [projected,compact_exact,BoundedPivot.output_exact]
  exact exists_comm

theorem projected_sat (f : CNF Nat) (p q : Nat) : (projected f p q).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨x,y,h⟩ := (projected_exact f p q a).mp yes
    exact ⟨_,h⟩
  · rintro ⟨a,yes⟩
    refine ⟨a,(projected_exact f p q a).mpr ⟨a p,a q,?_⟩⟩
    simpa only [Function.update_eq_self] using yes

def pairs (f : CNF Nat) : List (Nat × Nat) :=
  let names := f.distinctVars
  names.flatMap fun p => names.map (p,·)

def withinThree (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

def admits (f : CNF Nat) (p : Nat × Nat) : Bool :=
  let after := projected f p.1 p.2
  decide (after.length < f.length) && withinThree after

def pick (f : CNF Nat) : Option (Nat × Nat) := (pairs f).find? (admits f)

def reduce (f : CNF Nat) : CNF Nat := (pick f).elim f (fun p => projected f p.1 p.2)

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable := by
  cases h : pick f with
  | none => simp only [reduce,h,Option.elim_none]
  | some p => simpa only [reduce,h,Option.elim_some] using projected_sat f p.1 p.2

theorem picked_admits {f : CNF Nat} {p : Nat × Nat} (h : pick f = some p) :
    (reduce f).length < f.length ∧ ∀ r ∈ reduce f,r.length ≤ 3 := by
  have picked : admits f p = true := List.find?_some (p := admits f) h
  obtain ⟨small,wide⟩ := Bool.and_eq_true_iff.mp picked
  simp only [reduce,h,Option.elim_some]
  exact ⟨of_decide_eq_true small,fun _ used => of_decide_eq_true (List.all_eq_true.mp wide _ used)⟩

end CanonicalResidual.FourLiteralCollapse
