import ResidualNonGrowingPivotTwoShared
import CslibFrontier.Computability.Complexity.Problems.XORSAT

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes

open Cslib.Logic.PL Cslib.Complexity
open TwoShared (Pair arm sum)

set_option maxHeartbeats 1150000

abbrev Edge := Pair × Pair
abbrev Bank := List Edge

def lits (p : Pair) : List Lit := [p.1,p.2]

def mode (a : Nat → Bool) (p : Pair) : Bool := p.1.eval a + p.2.eval a

def encode (b : Bank) : CNF Nat := b.flatMap fun e => arm e.1 e.2

def parity (ls : List Lit) (value : Bool) : AffineEquation Nat :=
  ⟨ls.map Prod.fst,value + (ls.map fun l => !l.2).sum⟩

private theorem eval_as_add (a : Nat → Bool) (l : Lit) :
    l.eval a = a l.1 + !l.2 := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : a v <;> simp [Literal.eval,h,Bool.add_eq_xor]

private theorem sum_signed (a : Nat → Bool) (ls : List Lit) :
    (ls.map (Literal.eval a)).sum = (ls.map fun l => a l.1).sum + (ls.map fun l => !l.2).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,eval_as_add a l,ih]
    ac_rfl

theorem parity_exact (ls : List Lit) (value : Bool) (a : Nat → Bool) :
    (parity ls value).Holds a ↔ (ls.map (Literal.eval a)).sum = value := by
  simp only [AffineEquation.Holds,parity,List.map_map,Function.comp_def,sum_signed]
  constructor
  · intro h
    rw [h,add_assoc,BooleanRing.add_self,add_zero]
  · intro h
    have same := congrArg (· + (ls.map fun l => !l.2).sum) h
    simpa only [add_assoc,BooleanRing.add_self,add_zero] using same

private theorem pair_parity (p : Pair) (b : Bool) (a : Nat → Bool) :
    (parity (lits p) b).Holds a ↔ mode a p = b := by
  simpa [lits,mode] using parity_exact (lits p) b a

private theorem two_parity (p q : Pair) (b : Bool) (a : Nat → Bool) :
    (parity (lits p ++ lits q) b).Holds a ↔ mode a p + mode a q = b := by
  simpa [List.map_append,List.sum_append,lits,mode,add_assoc] using parity_exact (lits p ++ lits q) b a

def relaxed (b : Bank) : XORSAT.System := b.map fun e => parity (lits e.1 ++ lits e.2) false

def branchRows (b : Bool) (e : Edge) : XORSAT.System :=
  let base := [parity (lits e.1) b,parity (lits e.2) b]
  if b then base else base ++ [parity [e.1.1,e.2.1] true]

def fiber (b : Bool) (es : Bank) : XORSAT.System := (es.flatMap (branchRows b)).dedup

theorem exact_arm (p q : Pair) (a : Nat → Bool) :
    (arm p q).eval a = true ↔
      mode a p = mode a q ∧ (mode a p = true ∨ p.1.eval a ≠ q.1.eval a) := by
  rw [arm,packet_count]
  cases hx : p.1.eval a <;> cases hy : p.2.eval a <;>
    cases hz : q.1.eval a <;> cases hw : q.2.eval a <;>
    simp [mode,weight,hx,hy,hz,hw,Bool.add_eq_xor]

theorem encode_exact (b : Bank) (a : Nat → Bool) :
    (encode b).eval a = true ↔ ∀ e ∈ b, (arm e.1 e.2).eval a = true := by
  induction b with
  | nil => simp [encode]
  | cons e es ih =>
    simpa only [encode,List.flatMap_cons,CNF.eval_append,Bool.and_eq_true,List.forall_mem_cons] using
      (and_congr_right (fun _ => ih) : ((arm e.1 e.2).eval a = true ∧ (encode es).eval a = true) ↔ _)

theorem relaxed_exact (b : Bank) (a : Nat → Bool) :
    (relaxed b).Holds a ↔ ∀ e ∈ b, mode a e.1 = mode a e.2 := by
  simp only [AffineSystem.Holds,relaxed,List.forall_mem_map,two_parity]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  cases h : mode a e.1 <;> cases j : mode a e.2 <;> decide

theorem model_relaxed {b : Bank} {a : Nat → Bool} (model : (encode b).eval a = true) :
    (relaxed b).Holds a := (relaxed_exact b a).mpr fun e he =>
  ((exact_arm e.1 e.2 a).mp ((encode_exact b a).mp model e he)).1

set_option linter.unusedSimpArgs false in
private theorem branchRows_exact (b : Bool) (e : Edge) (a : Nat → Bool) :
    (branchRows b e).Holds a ↔ (arm e.1 e.2).eval a = true ∧ mode a e.1 = b := by
  rw [exact_arm]
  cases b <;>
    simp only [branchRows,ite_true,ite_false,Bool.false_eq_true,AffineSystem.Holds,
      List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      pair_parity] <;>
    cases x : mode a e.1 <;> cases y : mode a e.2 <;>
    cases u : e.1.1.eval a <;> cases v : e.2.1.eval a <;>
    simp [parity_exact, x,y,u,v,Bool.add_eq_xor]

theorem fiber_exact (b : Bool) (es : Bank) (a : Nat → Bool) :
    (fiber b es).Holds a ↔ (encode es).eval a = true ∧ ∀ e ∈ es, mode a e.1 = b := by
  have steps : (fiber b es).Holds a ↔ ∀ e ∈ es,(branchRows b e).Holds a := by
    simp only [AffineSystem.Holds,fiber,List.mem_dedup,List.forall_mem_flatMap]
  rw [steps]
  simp only [branchRows_exact,encode_exact]
  constructor
  · intro h
    exact ⟨fun e he => (h e he).1,fun e he => (h e he).2⟩
  · intro h e he
    exact ⟨h.1 e he,h.2 e he⟩

def reference (b : Bank) : Pair :=
  (b.headD (((0,false),(0,false)),((0,false),(0,false)))).1

def noSplit (linear : XORSAT.System) (ref p : Pair) : Bool :=
  !XORSAT.solve (parity (lits ref ++ lits p) true :: linear)

def oneMode (b : Bank) : Bool :=
  let linear := relaxed b
  let root := reference b
  b.all fun e => noSplit linear root e.1

theorem noSplit_exact (linear : XORSAT.System) (ref p : Pair) :
    noSplit linear ref p = true ↔ ∀ a : Nat → Bool, linear.Holds a → mode a ref = mode a p := by
  have bad : XORSAT.Satisfiable (parity (lits ref ++ lits p) true :: linear) ↔
      ∃ a : Nat → Bool, mode a ref ≠ mode a p ∧ linear.Holds a := by
    simp only [XORSAT.Satisfiable,AffineSystem.Holds,List.forall_mem_cons,two_parity]
    apply exists_congr
    intro a
    have parityNe : mode a ref + mode a p = true ↔ mode a ref ≠ mode a p := by
      cases mode a ref <;> cases mode a p <;> decide
    rw [parityNe]
  have negSolver : (!XORSAT.solve (parity (lits ref ++ lits p) true :: linear)) = true ↔
      ¬ XORSAT.solve (parity (lits ref ++ lits p) true :: linear) = true := by
    cases XORSAT.solve (parity (lits ref ++ lits p) true :: linear) <;> decide
  rw [noSplit,negSolver,XORSAT.solve_eq_true_iff,bad]
  constructor
  · intro impossible a model
    by_contra different
    exact impossible ⟨a,different,model⟩
  · rintro force ⟨a,different,model⟩
    exact different (force a model)

theorem oneMode_exact (b : Bank) :
    oneMode b = true ↔ ∀ a : Nat → Bool, (relaxed b).Holds a →
      ∀ e ∈ b, mode a (reference b) = mode a e.1 := by
  simp only [oneMode,List.all_eq_true,noSplit_exact]
  constructor
  · intro h a model e used
    exact h e used a model
  · intro h e used a model
    exact h a model e used

def Linked (b : Bank) (p q : Pair) : Prop :=
  Relation.EqvGen (fun x y => (x,y) ∈ b) p q

theorem linked_mode {b : Bank} {p q : Pair} {a : Nat → Bool}
    (route : Linked b p q) (h : (relaxed b).Holds a) : mode a p = mode a q := by
  induction route with
  | rel x y near => exact (relaxed_exact b a).mp h (x,y) near
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

theorem oneMode_of_linked {b : Bank}
    (connected : ∀ e ∈ b, Linked b (reference b) e.1) : oneMode b = true :=
  (oneMode_exact b).mpr fun _ h e used => linked_mode (connected e used) h

def uniform (b : Bank) : Bool := XORSAT.solve (fiber true b) || XORSAT.solve (fiber false b)

def solve (b : Bank) : Option Bool :=
  if uniform b then some true else if oneMode b then some false else none

theorem uniform_sound {b : Bank} (h : uniform b = true) : (encode b).Satisfiable := by
  rcases Bool.or_eq_true_iff.mp h with yes | yes
  · obtain ⟨a,mod⟩ := (XORSAT.solve_eq_true_iff _).mp yes
    exact ⟨a,((fiber_exact true b a).mp mod).1⟩
  · obtain ⟨a,mod⟩ := (XORSAT.solve_eq_true_iff _).mp yes
    exact ⟨a,((fiber_exact false b a).mp mod).1⟩

theorem uniform_complete {b : Bank} (guard : oneMode b = true) :
    uniform b = true ↔ (encode b).Satisfiable := by
  refine ⟨uniform_sound,?_⟩
  rintro ⟨a,model⟩
  have common := (oneMode_exact b).mp guard a (model_relaxed model)
  have hits : (fiber (mode a (reference b)) b).Holds a :=
    (fiber_exact _ _ _).mpr ⟨model,fun e used => (common e used).symm⟩
  have solved := (XORSAT.solve_eq_true_iff _).mpr ⟨a,hits⟩
  unfold uniform
  cases bit : mode a (reference b) with
  | false => rw [bit] at solved; simp [solved]
  | true => rw [bit] at solved; simp [solved]

theorem solve_exact {b : Bank} {v : Bool} (h : solve b = some v) :
    v = true ↔ (encode b).Satisfiable := by
  by_cases found : uniform b = true
  · have bit : v = true := by simpa [solve,found,eq_comm] using h
    rw [bit]
    exact ⟨fun _ => uniform_sound found,fun _ => rfl⟩
  · by_cases guard : oneMode b = true
    · have bit : v = false := by simpa [solve,found,guard,eq_comm] using h
      rw [bit,← uniform_complete guard]
      simp [found]
    · simp [solve,found,guard] at h

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes
