import ResidualNAEGridEncoding
import ResidualNAEChainProjection

/-! Explicit fresh names and signed boundary substitution for the grid. -/
namespace CanonicalResidual.NAEGrid.Executable

open Cslib.Logic.PL
open AuxiliaryProjection (Feasible ExtendsOff)

abbrev Input := Clause Nat × (Nat × Nat)

def labelCode (l : Label) : Nat := (if l.1 then 2 else 0) + (if l.2 then 1 else 0)

def markerName (base : Nat) (l : Label) (i : Nat) : Nat := base + (4*i + labelCode l)

def stageName (base d : Nat) (l : Label) (i : Nat) : Nat := base + (4*d + (4*i + labelCode l))

def selectedLiteral (r : Clause Nat) (d i j : Nat) : Literal Nat := r.getD (i*d+j) (0,true)

def orient (l : Literal Nat) (bit : Bool) : Literal Nat := (l.1, if bit then l.2 else !l.2)

def linkRow (base d : Nat) (l : Label) (i : Nat) : Clause Nat :=
  [(stageName base d l i,false),(markerName base l i,true),(stageName base d l (i+1),true)]

def selectors (base d : Nat) (l : Label) : CNF Nat :=
  [(stageName base d l 0,true)] :: [(stageName base d l d,false)] :: (List.range d).map (linkRow base d l)

def guardRow (p : Input) (bit : Bool) (i j : Nat) : Clause Nat :=
  let (r,base,d) := p
  [(markerName base (bit,false) i,false),(markerName base (bit,true) j,false),
    orient (selectedLiteral r d i j) bit]

def guards (p : Input) (bit : Bool) : CNF Nat :=
  (List.range p.2.2).flatMap fun i => (List.range p.2.2).map (guardRow p bit i)

def formula (p : Input) : CNF Nat := [false,true].flatMap fun b =>
  selectors p.2.1 p.2.2 (b,false) ++ (selectors p.2.1 p.2.2 (b,true) ++ guards p b)

private def auxiliaryName (base d : Nat) : Aux d → Nat
  | (l,.inl i) => markerName base l i.val
  | (l,.inr i) => stageName base d l i.val

private theorem label_inj : Function.Injective labelCode := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [labelCode]

private theorem label_small (l : Label) : labelCode l < 4 := by
  rcases l with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem auxiliary_inj (base d : Nat) : Function.Injective (auxiliaryName base d) := by
  rintro ⟨l,i⟩ ⟨m,j⟩ eq
  have left := label_small l
  have right := label_small m
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [auxiliaryName,markerName] at eq
      have labels : labelCode l = labelCode m := by omega
      have indices : i.val = j.val := by omega
      exact Prod.ext (label_inj labels) (congrArg Sum.inl (Fin.ext indices))
    | inr j =>
      simp only [auxiliaryName,markerName,stageName] at eq
      have ib := i.isLt
      omega
  | inr i =>
    cases j with
    | inl j =>
      simp only [auxiliaryName,markerName,stageName] at eq
      have jb := j.isLt
      omega
    | inr j =>
      simp only [auxiliaryName,stageName] at eq
      have labels : labelCode l = labelCode m := by omega
      have indices : i.val = j.val := by omega
      exact Prod.ext (label_inj labels) (congrArg Sum.inr (Fin.ext indices))

private theorem auxiliary_within (base d : Nat) (u : Aux d) :
    auxiliaryName base d u ∈ NAEChain.helpers base (8*d+4) := by
  rcases u with ⟨l,i⟩
  have h := label_small l
  rw [NAEChain.mem_helpers]
  cases i with
  | inl i => simp only [auxiliaryName,markerName]; have := i.isLt; omega
  | inr i => simp only [auxiliaryName,stageName]; have := i.isLt; omega

private def physicalLiteral (r : Clause Nat) (base d : Nat) : Name d → Literal Nat
  | .inl (i,j) => selectedLiteral r d i j
  | .inr u => (auxiliaryName base d u,true)

private def write (r : Clause Nat) (base d : Nat) (l : Literal (Name d)) : Literal Nat :=
  orient (physicalLiteral r base d l.1) l.2

private theorem range_values (d : Nat) : (List.finRange d).map Fin.val = List.range d := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem selectors_print (r : Clause Nat) (base d : Nat) (l : Label) :
    (NAEGrid.selectors d l).map (List.map (write r base d)) = selectors base d l := by
  simp only [NAEGrid.selectors,selectors,List.map_cons,List.map_nil,List.map_map]
  rw [← range_values d,List.map_map]
  rfl

private theorem guards_print (r : Clause Nat) (base d : Nat) (b : Bool) :
    (NAEGrid.guards d b).map (List.map (write r base d)) = guards (r,base,d) b := by
  simp only [NAEGrid.guards,guards,List.map_flatMap,List.map_map]
  rw [← range_values d,List.flatMap_map]
  apply congrArg (fun f => (List.finRange d).flatMap f)
  funext i
  rw [List.map_map]
  rfl

theorem formula_print (r : Clause Nat) (base d : Nat) :
    (NAEGrid.formula d).map (List.map (write r base d)) = formula (r,base,d) := by
  simp only [NAEGrid.formula,formula,List.map_flatMap,List.map_append,selectors_print,guards_print]

private theorem eval_print (r : Clause Nat) (base d : Nat) (a : Nat → Bool) :
    CNF.eval a (formula (r,base,d)) = (NAEGrid.formula d).eval
      (fun x => Literal.eval a (physicalLiteral r base d x)) := by
  rw [← formula_print]
  have lit (q : Literal (Name d)) : Literal.eval a (write r base d q) =
      Literal.eval (fun x => Literal.eval a (physicalLiteral r base d x)) q := by
    rcases q with ⟨x,b⟩
    rcases h : physicalLiteral r base d x with ⟨v,s⟩
    cases b <;> cases s <;> cases ha : a v <;> simp [write,orient,Literal.eval,h,ha]
  have row (q : Clause (Name d)) : Clause.eval a (q.map (write r base d)) =
      q.eval (fun x => Literal.eval a (physicalLiteral r base d x)) := by
    induction q with
    | nil => rfl
    | cons l rest ih => simp only [List.map_cons,Clause.eval_cons,lit,ih]
  generalize NAEGrid.formula d = f
  induction f with
  | nil => rfl
  | cons q rest ih => simp only [List.map_cons,CNF.eval_cons,row,ih]

private theorem variable_eval {r : Clause Nat} {base d : Nat} (a : Nat → Bool) (u : Aux d) :
    Literal.eval a (physicalLiteral r base d (.inr u)) = a (auxiliaryName base d u) := by
  simp [physicalLiteral,Literal.eval]

private theorem selected_in {r : Clause Nat} {d : Nat} (size : r.length = d^2) (c : Cell d) :
    selectedLiteral r d c.1 c.2 ∈ r := by
  have n : c.1.val*d+c.2.val < r.length := by
    rw [size,pow_two]
    have mul : (c.1.val+1)*d ≤ d*d := Nat.mul_le_mul_right d c.1.isLt
    rw [Nat.add_mul,Nat.one_mul] at mul
    have bound := c.2.isLt
    omega
  rw [selectedLiteral,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem n,Option.getD_some]
  exact List.getElem_mem n

private theorem selected_complete {r : Clause Nat} {d : Nat} (size : r.length = d^2) {l : Literal Nat}
    (used : l ∈ r) : ∃ c : Cell d, selectedLiteral r d c.1 c.2 = l := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
  have positive : 0 < d := by
    by_contra none
    have zero : d = 0 := by omega
    simp [size,zero] at hi
  have pos : i < d*d := by simpa only [size,pow_two] using hi
  have row : i/d < d := (Nat.div_lt_iff_lt_mul positive).mpr pos
  have col : i%d < d := Nat.mod_lt _ positive
  refine ⟨(⟨i/d,row⟩,⟨i%d,col⟩),?_⟩
  have index : (i/d)*d+i%d = i := by simpa [Nat.mul_comm,Nat.add_comm] using Nat.div_add_mod i d
  simp only [selectedLiteral,index,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]

private theorem mixed_cells {r : Clause Nat} {d : Nat} (size : r.length = d^2) (a : Nat → Bool) :
    Mixed (fun c : Cell d => Literal.eval a (selectedLiteral r d c.1 c.2)) ↔ NAEChain.mixed (NAEChain.values r a) := by
  constructor
  · intro both
    obtain ⟨c,yes⟩ := both true
    obtain ⟨e,no⟩ := both false
    exact ⟨List.mem_map.mpr ⟨_,selected_in size c,yes⟩,List.mem_map.mpr ⟨_,selected_in size e,no⟩⟩
  · intro both bit
    have there : bit ∈ NAEChain.values r a := by cases bit <;> first | exact both.1 | exact both.2
    obtain ⟨l,hl,value⟩ := List.mem_map.mp there
    obtain ⟨c,same⟩ := selected_complete size hl
    exact ⟨c,by simpa only [same] using value⟩

theorem formula_exact {r : Clause Nat} {base d : Nat} (size : r.length = d^2)
    (fresh : ∀ l ∈ r, l.1 < base) (a : Nat → Bool) :
    Feasible (NAEChain.helpers base (8*d+4)) (encode (formula (r,base,d))) a ↔ NAEChain.mixed (NAEChain.values r a) := by
  classical
  let visible (c : Cell d) := Literal.eval a (selectedLiteral r d c.1 c.2)
  have off (c : Cell d) : (selectedLiteral r d c.1 c.2).1 ∉ NAEChain.helpers base (8*d+4) :=
    fun used => (Nat.not_le_of_gt (fresh _ (selected_in size c))) (NAEChain.mem_helpers.mp used).1
  rw [← mixed_cells size a,← NAEGrid.exact_projection visible]
  constructor
  · rintro ⟨b,ext,holds⟩
    refine ⟨fun x => Literal.eval b (physicalLiteral r base d x),fun c => ?_,?_⟩
    · rcases c with ⟨i,j⟩
      simp [physicalLiteral,visible,Literal.eval,ext _ (off (i,j))]
    · rw [← eval_print]
      exact (holds_encode _ b).mp holds
  · rintro ⟨w,ext,model⟩
    let b (v : Nat) := if h : ∃ u, auxiliaryName base d u = v then w (.inr h.choose) else a v
    have bOff : ExtendsOff (NAEChain.helpers base (8*d+4)) a b := by
      intro v away
      have absent : ¬ ∃ u, auxiliaryName base d u = v := by
        rintro ⟨u,rfl⟩
        exact away (auxiliary_within base d u)
      simp only [b,dite_eq_right absent]
    have bAux (u : Aux d) : b (auxiliaryName base d u) = w (.inr u) := by
      have found : ∃ t, auxiliaryName base d t = auxiliaryName base d u := ⟨u,rfl⟩
      simp only [b,dite_eq_left found,auxiliary_inj base d found.choose_spec]
    have interprets : (fun x => Literal.eval b (physicalLiteral r base d x)) = w := by
      funext x
      rcases x with ⟨i,j⟩ | u
      · rw [ext (i,j)]
        simp [physicalLiteral,visible,Literal.eval,bOff _ (off (i,j))]
      · exact (variable_eval b u).trans (bAux u)
    refine ⟨b,bOff,(holds_encode _ b).mpr ?_⟩
    rw [eval_print,interprets]
    exact model

theorem clause_count (p : Input) : (formula p).length = 2*p.2.2^2+4*p.2.2+8 := by
  rcases p with ⟨r,base,d⟩
  simpa only [← formula_print,List.length_map] using NAEGrid.clause_count d

theorem width (p : Input) : ∀ r ∈ formula p, r.length ≤ 3 := by
  obtain ⟨vs,base,d⟩ := p
  intro r listed
  rw [← formula_print] at listed
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp listed
  simpa using NAEGrid.width d q hq

theorem formula_name_cases {r : Clause Nat} {base d v : Nat} (size : r.length = d^2)
    (used : v ∈ (formula (r,base,d)).vars) :
    v ∈ r.map Prod.fst ∨ v ∈ NAEChain.helpers base (8*d+4) := by
  obtain ⟨q,hq,bit,lit⟩ := CNF.mem_vars.mp used
  rw [← formula_print] at hq
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨x,b⟩,_,same⟩ := List.mem_map.mp lit
  have name : (physicalLiteral r base d x).1 = v := congrArg Prod.fst same
  rcases x with c | u
  · exact Or.inl (name ▸ List.mem_map_of_mem (selected_in size c))
  · exact Or.inr (name ▸ auxiliary_within base d u)

end CanonicalResidual.NAEGrid.Executable

#print axioms CanonicalResidual.NAEGrid.Executable.formula_exact
#print axioms CanonicalResidual.NAEGrid.Executable.clause_count
