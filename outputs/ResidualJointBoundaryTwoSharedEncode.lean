import ResidualJointBoundaryTwoShared
import ResidualAuxiliarySharing

namespace CanonicalResidual.WideAuxiliary.JointBoundary.TwoShared

open Cslib.Logic.PL

set_option maxHeartbeats 900000
set_option maxRecDepth 12500

abbrev Banks := CNF Nat × CNF Nat

def toggle (flag : Bool) (l : Cell) : Cell :=
  (l.1,l.2 != flag)

theorem read_literal (p : Layout) (a : Assignment) (i : Fin 6) (flag : Bool) :
    Literal.eval a (toggle flag (wire p i)) = (read p a i != flag) := by
  simp only [toggle,read,name,Literal.eval]
  cases a (wire p i).1 <;> cases (wire p i).2 <;> cases flag <;> decide

private theorem plain_literal (p : Layout) (a : Assignment) (i : Fin 6) :
    Literal.eval a (wire p i) = read p a i := by
  simpa [toggle] using read_literal p a i false

def Fresh (p : Layout) (x : Nat) : Prop := ∀ i, x ≠ name p i

private def Off (x : Nat) (f : CNF Nat) : Prop :=
  ∀ c ∈ f,∀ l ∈ c,l.1 ≠ x

private theorem visibleOff {p : Layout} {x : Nat} (fresh : Fresh p x) (i : Fin 6) :
    (wire p i).1 ≠ x := (fresh i).symm

private theorem toggledOff {p : Layout} {x : Nat} (fresh : Fresh p x) (i : Fin 6) (b : Bool) :
    (toggle b (wire p i)).1 ≠ x := visibleOff fresh i

def guard (x : Nat) (sign : Bool) (f : CNF Nat) : CNF Nat :=
  f.map ((x,sign) :: ·)

def selector (x : Nat) (p : Banks) : CNF Nat := guard x true p.1 ++ guard x false p.2

private theorem guard_eval (x : Nat) (sign : Bool) (f : CNF Nat) (a : Assignment) :
    (guard x sign f).eval a = true ↔ a x = sign ∨ f.eval a = true := by
  by_cases on : a x = sign
  · simp only [guard,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_cons,Bool.or_eq_true,Literal.eval,on,true_or]
    simp
  · simp [guard,CNF.eval_eq_true_iff,Clause.eval_cons,Literal.eval,Bool.or_eq_true,on]

theorem selector_exact {p : Banks} {x : Nat} (left : Off x p.1) (right : Off x p.2) (a : Assignment) :
    ExtendsBy (selector x p) {x} a ↔ p.1.eval a = true ∨ p.2.eval a = true := by
  have evalAt (b : Assignment) :
      (selector x p).eval b = true ↔ (b x = false ∧ p.1.eval b = true) ∨
        (b x = true ∧ p.2.eval b = true) := by
    rw [selector,CNF.eval_append,Bool.and_eq_true,guard_eval,guard_eval]
    cases b x <;> simp
  have same (f : CNF Nat) (avoid : Off x f) {b : Assignment}
      (agrees : ∀ v ≠ x,b v = a v) : f.eval b = f.eval a := by
    apply CNF.eval_congr
    intro v used
    obtain ⟨r,hr,s,l⟩ := CNF.mem_vars.mp used
    exact agrees v (avoid r hr (v,s) l)
  constructor
  · rintro ⟨b,agrees,h⟩
    have use (v : Nat) (h : v ≠ x) := agrees v (by simpa using h)
    rcases (evalAt b).mp h with ⟨_,hl⟩ | ⟨_,hr⟩
    · exact Or.inl ((same _ left use).symm ▸ hl)
    · exact Or.inr ((same _ right use).symm ▸ hr)
  · intro h
    let b (bit : Bool) := Function.update a x bit
    have use (bit : Bool) (v : Nat) (h : v ≠ x) : b bit v = a v :=
      Function.update_of_ne h ..
    rcases h with hl | hr
    · exact ⟨b false,fun v hv => use false v (by simpa using hv),
        (evalAt _).mpr (Or.inl ⟨by simp [b],(same _ left (use false)).trans hl⟩)⟩
    · exact ⟨b true,fun v hv => use true v (by simpa using hv),
        (evalAt _).mpr (Or.inr ⟨by simp [b],(same _ right (use true)).trans hr⟩)⟩

theorem selector_width {p : Banks} {x : Nat}
    (left : ∀ r ∈ p.1,r.length ≤ 2) (right : ∀ r ∈ p.2,r.length ≤ 2) :
    ∀ r ∈ selector x p,r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with low | high
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp low
    exact Nat.succ_le_succ (left s hs)
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp high
    exact Nat.succ_le_succ (right s hs)

theorem selector_support {p : Banks} {x v : Nat}
    (used : v ∈ (selector x p).vars) :
    v = x ∨ v ∈ p.1.vars ∨ v ∈ p.2.vars := by
  obtain ⟨r,hr,s,l⟩ := CNF.mem_vars.mp used
  have rows {f : CNF Nat} {b : Bool} (part : r ∈ guard x b f) : v = x ∨ v ∈ f.vars := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp part
    rcases List.mem_cons.mp l with first | rest
    · exact Or.inl (congrArg Prod.fst first)
    · exact Or.inr (CNF.mem_vars.mpr ⟨c,hc,s,rest⟩)
  rcases List.mem_append.mp hr with low | high
  · exact (rows low).imp id Or.inl
  · exact (rows high).imp id Or.inr

def aligned (p : Layout) : Banks :=
  ([[wire p 0,wire p 1]],[[wire p 2,wire p 3],[wire p 4,wire p 5]])

def crossed (p : Layout) : Banks :=
  ([[wire p 0,wire p 2],[toggle true (wire p 1),wire p 4]],
   [[wire p 1,wire p 3],[toggle true (wire p 0),wire p 5]])

def separateLeft (p : Layout) : Banks :=
  ([[wire p 0,wire p 1]],[[wire p 2,wire p 3]])

def separateRight (p : Layout) : Banks :=
  ([[toggle p.2.1 (wire p 0),toggle p.2.2 (wire p 1)]],[[wire p 4,wire p 5]])

def one (p : Layout) (x : Nat) : CNF Nat :=
  selector x (if p.2.1 then crossed p else aligned p)

def two (p : Layout) (x y : Nat) : CNF Nat :=
  selector x (separateLeft p) ++ selector y (separateRight p)

private theorem alignedMeaning {p : Layout} (first : p.2.1 = false) (second : p.2.2 = false)
    (a : Assignment) :
    (aligned p).1.eval a = true ∨ (aligned p).2.eval a = true ↔ Target p a := by
  simp only [aligned,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.and_true,
    plain_literal,Target,value,first,second]
  generalize read p a 0 = u, read p a 1 = v, read p a 2 = s, read p a 3 = t, read p a 4 = j, read p a 5 = k
  revert u v s t j k
  decide

private theorem crossedMeaning {p : Layout} (first : p.2.1 = true) (second : p.2.2 = true)
    (a : Assignment) :
    (crossed p).1.eval a = true ∨ (crossed p).2.eval a = true ↔ Target p a := by
  simp only [crossed,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.and_true,
    plain_literal,read_literal,Target,value,first,second]
  generalize read p a 0 = u, read p a 1 = v, read p a 2 = s, read p a 3 = t, read p a 4 = j, read p a 5 = k
  revert u v s t j k
  decide

private theorem offRow {x : Nat} {l r : Cell} (first : l.1 ≠ x) (second : r.1 ≠ x) :
    ∀ k ∈ ([l,r] : Clause Nat),k.1 ≠ x := by
  intro k used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact first
  · exact second

private theorem offOne {x : Nat} {l r : Cell} (first : l.1 ≠ x) (second : r.1 ≠ x) :
    Off x [[l,r]] := by
  intro c used
  rw [List.mem_singleton.mp used]
  exact offRow first second

private theorem offTwo {x : Nat} {l r s t : Cell} (first : l.1 ≠ x) (second : r.1 ≠ x)
    (third : s.1 ≠ x) (fourth : t.1 ≠ x) : Off x [[l,r],[s,t]] := by
  intro c used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact offRow first second
  · exact offRow third fourth

private theorem alignedFresh {p : Layout} {x : Nat} (fresh : Fresh p x) :
    Off x (aligned p).1 ∧ Off x (aligned p).2 :=
  ⟨offOne (visibleOff fresh 0) (visibleOff fresh 1),
   offTwo (visibleOff fresh 2) (visibleOff fresh 3) (visibleOff fresh 4) (visibleOff fresh 5)⟩

private theorem crossedFresh {p : Layout} {x : Nat} (fresh : Fresh p x) :
    Off x (crossed p).1 ∧ Off x (crossed p).2 :=
  ⟨offTwo (visibleOff fresh 0) (visibleOff fresh 2) (toggledOff fresh 1 true) (visibleOff fresh 4),
   offTwo (visibleOff fresh 1) (visibleOff fresh 3) (toggledOff fresh 0 true) (visibleOff fresh 5)⟩

theorem one_exact {p : Layout} {x : Nat} (fresh : Fresh p x) (same : p.2.1 = p.2.2) :
    RepresentsRelation (one p x) {x} (Target p) := by
  intro a
  cases first : p.2.1
  · have second : p.2.2 = false := same.symm.trans first
    simp only [one,first,Bool.false_eq_true,ite_false]
    have safe := alignedFresh fresh
    exact (selector_exact safe.1 safe.2 a).trans (alignedMeaning first second a)
  · have second : p.2.2 = true := same.symm.trans first
    simp only [one,first,ite_true]
    have safe := crossedFresh fresh
    exact (selector_exact safe.1 safe.2 a).trans (crossedMeaning first second a)

theorem one_width (p : Layout) (x : Nat) : ∀ r ∈ one p x,r.length ≤ 3 := by
  unfold one
  split <;> apply selector_width <;> simp [aligned,crossed]

theorem one_size (p : Layout) (x : Nat) : (one p x).length = (if p.2.1 then 4 else 3) := by
  cases first : p.2.1 <;> simp [one,first,selector,guard,aligned,crossed]

private theorem separateMeaning (p : Layout) (a : Assignment) :
    ((separateLeft p).1.eval a = true ∨ (separateLeft p).2.eval a = true) ∧
    ((separateRight p).1.eval a = true ∨ (separateRight p).2.eval a = true) ↔ Target p a := by
  simp only [separateLeft,separateRight,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Bool.and_true,plain_literal,read_literal,Target,value,Bool.or_eq_true,Bool.and_eq_true]
  tauto

private theorem offVars {x : Nat} {f : CNF Nat} (fresh : Off x f) : x ∉ f.vars := by
  intro live
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
  exact fresh r hr (x,b) hl rfl

private theorem leftFresh {x : Nat} {p : Layout} (fresh : Fresh p x) :
    Off x (separateLeft p).1 ∧ Off x (separateLeft p).2 :=
  ⟨offOne (visibleOff fresh 0) (visibleOff fresh 1),offOne (visibleOff fresh 2) (visibleOff fresh 3)⟩

private theorem rightFresh {x : Nat} {p : Layout} (fresh : Fresh p x) :
    Off x (separateRight p).1 ∧ Off x (separateRight p).2 :=
  ⟨offOne (toggledOff fresh 0 _) (toggledOff fresh 1 _),offOne (visibleOff fresh 4) (visibleOff fresh 5)⟩

private theorem selector_fresh {p : Banks} {x y : Nat} (different : x ≠ y)
    (left : Off y p.1) (right : Off y p.2) : y ∉ (selector x p).vars := by
  intro hv
  rcases selector_support hv with same | sees | sees
  · exact different same.symm
  · exact offVars left sees
  · exact offVars right sees

theorem one_avoids {p : Layout} {x y : Nat} (different : x ≠ y) (fresh : Fresh p y) :
    y ∉ (one p x).vars := by
  unfold one
  split
  · exact selector_fresh different (crossedFresh fresh).1 (crossedFresh fresh).2
  · exact selector_fresh different (alignedFresh fresh).1 (alignedFresh fresh).2

private theorem no_capture {x y : Nat} {f : CNF Nat} (off : y ∉ f.vars) :
    Disjoint (exteriorVars f {x}) ({y} : Finset Nat) := by
  apply Finset.disjoint_left.mpr
  intro v belongs atY
  have isY := Finset.mem_singleton.mp atY
  subst v
  exact off (List.mem_toFinset.mp (Finset.mem_sdiff.mp belongs).1)

theorem two_exact {p : Layout} {x y : Nat} (different : x ≠ y) (fx : Fresh p x) (fy : Fresh p y) :
    RepresentsRelation (two p x y) {x,y} (Target p) := by
  intro a
  have l := leftFresh fx
  have r := rightFresh fy
  have outsideL := no_capture (x := x) (selector_fresh different (leftFresh fy).1 (leftFresh fy).2)
  have outsideR := no_capture (x := y) (selector_fresh different.symm (rightFresh fx).1 (rightFresh fx).2)
  have union : ({x} : Finset Nat) ∪ {y} = {x,y} := by ext v; simp
  have separate : ({x} : Finset Nat) ∩ {y} = ∅ := by ext v; simp [different]
  rw [two,← union,append_extensions_iff outsideL outsideR,separate]
  simp only [Finset.notMem_empty]
  refine Iff.trans ?_ (separateMeaning p a)
  rw [← selector_exact l.1 l.2 a,← selector_exact r.1 r.2 a]
  exact ⟨fun ⟨b,c,ag,ok,bg,tk,_⟩ => ⟨⟨b,ag,ok⟩,⟨c,bg,tk⟩⟩,
    fun ⟨⟨b,ag,ok⟩,⟨c,bg,tk⟩⟩ => ⟨b,c,ag,ok,bg,tk,fun _ bad => bad.elim⟩⟩

theorem two_width (p : Layout) (x y : Nat) : ∀ r ∈ two p x y,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with left | right
  · exact selector_width (by simp [separateLeft]) (by simp [separateLeft]) r left
  · exact selector_width (by simp [separateRight]) (by simp [separateRight]) r right

theorem two_size (p : Layout) (x y : Nat) : (two p x y).length = 4 := by
  simp [two,selector,guard,separateLeft,separateRight]

def optimum (p : Layout) : Nat := if p.2.1 = p.2.2 then 1 else 2

theorem optimum_lower {p : Layout} (shape : Shape p) {f : CNF Nat} {aux : Finset Nat}
    (exact : RepresentsRelation f aux (Target p)) (width : ∀ r ∈ f,r.length ≤ 3) :
    optimum p ≤ aux.card := by
  unfold optimum
  split
  · by_contra! few
    have empty : aux = ∅ := Finset.card_eq_zero.mp (by omega)
    subst aux
    exact no_zero shape width exact
  · rename_i mixed
    have opposite : p.2.2 = !p.2.1 := Bool.eq_not_of_ne (Ne.symm mixed)
    exact mixed_two_required shape opposite exact width

theorem optimum_attained {p : Layout} {x y : Nat} (different : x ≠ y) (fx : Fresh p x) (fy : Fresh p y) :
    ∃ f : CNF Nat,∃ aux : Finset Nat,
      aux.card = optimum p ∧ (∀ r ∈ f,r.length ≤ 3) ∧ RepresentsRelation f aux (Target p) := by
  by_cases same : p.2.1 = p.2.2
  · exact ⟨one p x,{x},by simp [optimum,same],one_width p x,one_exact fx same⟩
  · exact ⟨two p x y,{x,y},by simp [optimum,same,different],two_width p x y,two_exact different fx fy⟩

end CanonicalResidual.WideAuxiliary.JointBoundary.TwoShared
