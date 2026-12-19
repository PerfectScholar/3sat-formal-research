import ResidualAuxiliaryWidthNeighbors

/-! Iterating the NAE split gives an unbounded direct width lower bound. -/
namespace CanonicalResidual.NAEChain

open Cslib.Logic.PL
open AuxiliaryProjection (ExtendsOff Feasible MixedOn)

def mixed (xs : List Bool) : Prop := true ∈ xs ∧ false ∈ xs

def negate (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def pair (r : Clause Nat) : CNF Nat := [r,r.map negate]

def values (r : Clause Nat) (a : Nat → Bool) : List Bool := r.map (fun l => l.eval a)

private theorem literal_congr {a b : Nat → Bool} {l : Literal Nat} (same : b l.1 = a l.1) :
    l.eval b = l.eval a := by simp [Literal.eval,same]

private theorem values_congr {r : Clause Nat} {a b : Nat → Bool} (agree : ∀ l ∈ r, b l.1 = a l.1) :
    values r b = values r a := List.map_congr_left (fun l used => literal_congr (agree l used))

@[simp] private theorem positive (a : Nat → Bool) (v : Nat) : Literal.eval a (v,true) = a v := by
  cases h : a v <;> simp [Literal.eval,h]

@[simp] private theorem negative (a : Nat → Bool) (v : Nat) : Literal.eval a (v,false) = !(a v) := by
  cases h : a v <;> simp [Literal.eval,h]

private theorem neg_eval (a : Nat → Bool) (l : Literal Nat) : (negate l).eval a = !(l.eval a) := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [negate,Literal.eval,h]

private theorem pair_eval (r : Clause Nat) (a : Nat → Bool) : (pair r).eval a = true ↔ mixed (values r a) := by
  have hit (q : Clause Nat) : q.eval a = true ↔ true ∈ values q a := by
    rw [Clause.eval_eq_true_iff,values,List.mem_map]
    simp only [Literal.eval,beq_iff_eq]
  have dual : true ∈ values (r.map negate) a ↔ false ∈ values r a := by
    simp only [values,List.map_map,Function.comp_apply,neg_eval,List.mem_map,Bool.not_eq_true']
  simp only [pair,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true,hit,dual,mixed]

private theorem split_mixed (x y : Bool) (zs : List Bool) (live : zs ≠ []) :
    mixed (x::y::zs) ↔ ∃ bit : Bool, mixed [x,y,bit] ∧ mixed ((!bit)::zs) := by
  have seen : true ∈ zs ∨ false ∈ zs := by
    cases zs with
    | nil => exact (live rfl).elim
    | cons z tail => cases z <;> simp
  cases x <;> cases y <;> simp [mixed] <;> tauto

def helpers (start k : Nat) : Finset Nat := (Finset.range k).image (fun i => start+i)

theorem mem_helpers {start k v : Nat} : v ∈ helpers start k ↔ start ≤ v ∧ v < start+k := by
  constructor
  · intro used
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp used
    have size := Finset.mem_range.mp hi
    omega
  · rintro ⟨low,high⟩
    exact Finset.mem_image.mpr ⟨v-start,Finset.mem_range.mpr (by omega),by omega⟩

theorem helpers_card (start k : Nat) : (helpers start k).card = k := by
  unfold helpers
  rw [Finset.card_image_of_injective _ (fun _ _ eq => Nat.add_left_cancel eq),Finset.card_range]

theorem helpers_succ (start k : Nat) : helpers start (k+1) = insert start (helpers (start+1) k) := by
  ext v
  simp only [mem_helpers,Finset.mem_insert]
  omega

def formula : Nat → Nat → Clause Nat → CNF Nat
  | k+1,start,x::y::z::rest => pair [x,y,(start,true)] ++ formula k (start+1) ((start,false)::z::rest)
  | _,_,r => pair r

theorem three_prefix (r : Clause Nat) (enough : 3 ≤ r.length) :
    ∃ x y z rest, r = x::y::z::rest := by
  match r with
  | [] => simp at enough
  | [_] => simp at enough
  | [_,_] => simp at enough
  | x::y::z::rest => exact ⟨x,y,z,rest,rfl⟩

private theorem pair_width {r : Clause Nat} (three : r.length = 3) : ∀ q ∈ pair r, q.length = 3 := by
  intro q hq
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact three
  · simpa using three

theorem shape (k start : Nat) (r : Clause Nat) (size : r.length = k+3) :
    (formula k start r).length = 2*(k+1) ∧ ∀ q ∈ formula k start r, q.length = 3 := by
  induction k generalizing start r with
  | zero => exact ⟨rfl,pair_width size⟩
  | succ k ih =>
    obtain ⟨x,y,z,rest,rfl⟩ := three_prefix r (by omega)
    have tailSize : ((start,false)::z::rest).length = k+3 := by
      simp only [List.length_cons] at size ⊢
      omega
    obtain ⟨count,width⟩ := ih (start+1) _ tailSize
    rw [formula]
    constructor
    · simp only [List.length_append,pair,List.length_cons,List.length_nil,count]
      omega
    · intro q used
      exact (List.mem_append.mp used).elim (pair_width rfl q) (width q)

private theorem fresh_tail {start : Nat} {x y z : Literal Nat} {rest : Clause Nat}
    (fresh : ∀ l ∈ x::y::z::rest, l.1 < start) :
    ∀ l ∈ (start,false)::z::rest, l.1 < start+1 := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | ht
  · omega
  · exact (fresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))).trans (by omega)

theorem exact_projection (k start : Nat) (r : Clause Nat) (size : r.length = k+3)
    (fresh : ∀ l ∈ r, l.1 < start) (a : Nat → Bool) :
    Feasible (helpers start k) (encode (formula k start r)) a ↔ mixed (values r a) := by
  simp only [Feasible,holds_encode]
  induction k generalizing start r a with
  | zero =>
    have none : helpers start 0 = ∅ := by simp [helpers]
    rw [none]
    change (∃ b, ExtendsOff ∅ a b ∧ (pair r).eval b = true) ↔ _
    constructor
    · rintro ⟨b,agree,yes⟩
      have equal : b = a := funext (fun v => agree v (by simp))
      exact (pair_eval r a).mp (equal ▸ yes)
    · exact fun h => ⟨a,fun _ _ => rfl,(pair_eval r a).mpr h⟩
  | succ k ih =>
    obtain ⟨x,y,z,rest,rfl⟩ := three_prefix r (by omega)
    let tail : Clause Nat := (start,false)::z::rest
    have tailSize : tail.length = k+3 := by simp only [tail,List.length_cons] at size ⊢; omega
    have tailFresh : ∀ l ∈ tail, l.1 < start+1 := fresh_tail fresh
    have nonempty : values (z::rest) a ≠ [] := by simp [values]
    have off {v : Nat} (less : v < start) : v ∉ helpers start (k+1) :=
      fun used => (Nat.not_le_of_gt less) (mem_helpers.mp used).1
    have xOld := fresh x List.mem_cons_self
    have yOld := fresh y (by simp)
    have oldTail (l : Literal Nat) (used : l ∈ z::rest) : l.1 < start :=
      fresh l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ used))
    simp only [formula,CNF.eval_append,Bool.and_eq_true,pair_eval]
    change (∃ w, ExtendsOff (helpers start (k+1)) a w ∧
      mixed (values [x,y,(start,true)] w) ∧ (formula k (start+1) tail).eval w = true) ↔
        mixed (x.eval a :: y.eval a :: values (z::rest) a)
    rw [split_mixed _ _ _ nonempty]
    constructor
    · rintro ⟨w,agree,front,body⟩
      have bodyMixed := (ih (start+1) tail tailSize tailFresh w).mp ⟨w,fun _ _ => rfl,body⟩
      have xEq := literal_congr (l := x) (agree x.1 (off xOld))
      have yEq := literal_congr (l := y) (agree y.1 (off yOld))
      have tailEq := values_congr (r := z::rest) (fun l hl => agree l.1 (off (oldTail l hl)))
      refine ⟨w start,?_,?_⟩
      · simpa only [values,List.map_cons,List.map_nil,positive,xEq,yEq] using front
      · change mixed (Literal.eval w (start,false) :: values (z::rest) w) at bodyMixed
        simpa only [negative,tailEq] using bodyMixed
    · rintro ⟨bit,front,body⟩
      let seed := LocalWitnessRepair.overwrite a start bit
      have seedOld (v : Nat) (less : v < start) : seed v = a v := by
        simp [seed,LocalWitnessRepair.overwrite,Nat.ne_of_lt less]
      have seedBit : seed start = bit := by simp [seed,LocalWitnessRepair.overwrite]
      have tailEq := values_congr (r := z::rest) (fun l hl => seedOld l.1 (oldTail l hl))
      have bodyMixed : mixed (values tail seed) := by
        change mixed (Literal.eval seed (start,false) :: values (z::rest) seed)
        simpa only [negative,tailEq,seedBit] using body
      obtain ⟨w,agree,models⟩ := (ih (start+1) tail tailSize tailFresh seed).mpr bodyMixed
      have old (v : Nat) (below : v ≤ start) : w v = seed v :=
        agree v (fun listed => by have := (mem_helpers.mp listed).1; omega)
      refine ⟨w,?_,?_,models⟩
      · intro v free
        rw [helpers_succ,Finset.mem_insert,not_or] at free
        exact (agree v free.2).trans (by simp [seed,LocalWitnessRepair.overwrite,free.1])
      · have xEq := literal_congr (l := x) ((old x.1 xOld.le).trans (seedOld _ xOld))
        have yEq := literal_congr (l := y) ((old y.1 yOld.le).trans (seedOld _ yOld))
        have value := (old start le_rfl).trans seedBit
        simpa only [values,List.map_cons,List.map_nil,positive,xEq,yEq,value] using front

def inputs (n : Nat) : Clause Nat := (List.range n).map (fun v => (v,true))

private theorem inputs_value {n v : Nat} (hv : v < n) (a : Nat → Bool) : a v ∈ values (inputs n) a := by
  refine List.mem_map.mpr ⟨(v,true),List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩,?_⟩
  simp

theorem input_fresh (n : Nat) : ∀ l ∈ inputs n, l.1 < n := by
  intro l used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
  exact List.mem_range.mp hv

theorem inputs_mixed (n : Nat) (a : Nat → Bool) :
    mixed (values (inputs n) a) ↔ MixedOn (Finset.range n) a := by
  constructor
  · intro both bit
    have hit : bit ∈ values (inputs n) a := by
      cases bit
      · exact both.2
      · exact both.1
    obtain ⟨l,used,hit⟩ := List.mem_map.mp hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ⟨v,Finset.mem_range.mpr (List.mem_range.mp hv),by simpa using hit⟩
  · intro both
    obtain ⟨v,hv,yes⟩ := both true
    obtain ⟨w,hw,no⟩ := both false
    exact ⟨yes ▸ inputs_value (Finset.mem_range.mp hv) a,no ▸ inputs_value (Finset.mem_range.mp hw) a⟩

theorem direct_width (k : Nat) (summary : Key)
    (exactSummary : ∀ a : Nat → Bool, Holds a summary ↔
      Feasible (helpers (k+3) k) (encode (formula k (k+3) (inputs (k+3)))) a) :
    ∃ r ∈ summary, k+3 ≤ r.card := by
  let n := k+3
  have exactMixed (a : Nat → Bool) : Holds a summary ↔ mixed (values (inputs n) a) :=
    (exactSummary a).trans (exact_projection k n (inputs n) (by simp [inputs,n]) (input_fresh n) a)
  let zero : Nat → Bool := fun _ => false
  have reject : ¬ Holds zero summary := by
    intro h
    obtain ⟨l,used,bad⟩ := List.mem_map.mp ((exactMixed zero).mp h).1
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    simp [zero] at bad
  have near (v : Nat) (used : v ∈ Finset.range n) :
      Holds (LocalWitnessRepair.overwrite zero v (!(zero v))) summary := by
    let a := LocalWitnessRepair.overwrite zero v true
    apply (exactMixed a).mpr
    have yes := inputs_value (Finset.mem_range.mp used) a
    have atV : a v = true := by simp [a,LocalWitnessRepair.overwrite]
    have other : ∃ u, u < n ∧ u ≠ v := by
      by_cases v0 : v = 0
      · exact ⟨1,by dsimp [n]; omega,by omega⟩
      · exact ⟨0,by dsimp [n]; omega,Ne.symm v0⟩
    obtain ⟨u,hu,diff⟩ := other
    have no := inputs_value hu a
    have atU : a u = false := by simp [a,zero,LocalWitnessRepair.overwrite,diff]
    exact ⟨atV ▸ yes,atU ▸ no⟩
  simpa only [Finset.card_range] using width_of_accepting_neighbors summary zero (Finset.range n) reject near

end CanonicalResidual.NAEChain

#print axioms CanonicalResidual.NAEChain.exact_projection
#print axioms CanonicalResidual.NAEChain.direct_width
#print axioms CanonicalResidual.NAEChain.shape
