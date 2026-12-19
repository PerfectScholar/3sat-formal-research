import ResidualAffineClauseLearning

/-! Count clause falsification mass relative to a binary affine system by successive pins. -/
namespace CanonicalResidual.PhaseJoin.AffineClauseVolume

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)

abbrev Query := Equations × CNF Nat

def opposite (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def Covered (s : Finset Nat) (F : Equations) : Prop := ∀ e ∈ F, ∀ v ∈ e.vars, v ∈ s

abbrev Bits (s : Finset Nat) := (↥s) → Bool

def extend (s : Finset Nat) (a : Bits s) (v : Nat) : Bool := if h : v ∈ s then a ⟨v,h⟩ else false

noncomputable def worlds (s : Finset Nat) (F : Equations) : Finset (Bits s) := by
  classical exact Finset.univ.filter fun a => F.Holds (extend s a)

noncomputable def bad (s : Finset Nat) (F : Equations) (c : Clause Nat) : Finset (Bits s) :=
  (worlds s F).filter fun a => c.eval (extend s a) = false

theorem mem_worlds {s : Finset Nat} {F : Equations} {a : Bits s} : a ∈ worlds s F ↔ F.Holds (extend s a) := by
  classical simp [worlds]

theorem restrict_world {s : Finset Nat} {F : Equations} (scope : Covered s F) {a : Assignment} (ha : F.Holds a) :
    (fun v : ↥s => a v) ∈ worlds s F := by
  apply mem_worlds.mpr
  intro e he
  have equal := List.map_congr_left (l := e.vars)
    (show ∀ v ∈ e.vars, extend s (fun w : ↥s => a w) v = a v from fun v hv => by simp [extend,scope e he v hv])
  unfold AffineEquation.Holds
  rw [equal]
  exact ha e he

theorem nonempty_worlds {s : Finset Nat} {F : Equations} (scope : Covered s F) :
    (worlds s F).Nonempty ↔ XORSAT.Satisfiable F :=
  ⟨fun ⟨a,ha⟩ => ⟨extend s a,mem_worlds.mp ha⟩,fun ⟨_a,ha⟩ => ⟨_,restrict_world scope ha⟩⟩

private theorem card_zero_of_unsat {s : Finset Nat} {F : Equations} (h : ¬ XORSAT.Satisfiable F) :
    (worlds s F).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  ext a
  exact ⟨fun ha => (h ⟨extend s a,mem_worlds.mp ha⟩).elim,by simp⟩

theorem pin_holds (a : Assignment) (l : Literal Nat) : (pin l).Holds a ↔ a l.1 = l.2 := by
  simp [pin,AffineEquation.Holds]

theorem cons_holds {F : Equations} (l : Literal Nat) (a : Assignment) :
    AffineSystem.Holds (pin l::F) a ↔ a l.1 = l.2 ∧ F.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_cons,pin_holds]

theorem covered_cons {s : Finset Nat} {F : Equations} (scope : Covered s F) {l : Literal Nat} (used : l.1 ∈ s) :
    Covered s (pin l::F) := by
  intro e he v hv
  rcases List.mem_cons.mp he with rfl | he
  · simpa [pin] using (List.mem_singleton.mp hv).symm ▸ used
  · exact scope e he v hv

private theorem bool_choice (b v : Bool) : v = b ∨ v = !b := by cases b <;> cases v <;> decide

private theorem opposite_ne (b : Bool) : b ≠ !b := by cases b <;> decide

private theorem split_card (s : Finset Nat) (F : Equations) (l : Literal Nat) :
    (worlds s F).card = (worlds s (pin l::F)).card + (worlds s (pin (opposite l)::F)).card := by
  classical
  have union : worlds s F = worlds s (pin l::F) ∪ worlds s (pin (opposite l)::F) := by
    ext a
    simp only [Finset.mem_union,mem_worlds,cons_holds,opposite]
    rcases bool_choice l.2 (extend s a l.1) with yes | no <;> tauto
  have apart : Disjoint (worlds s (pin l::F)) (worlds s (pin (opposite l)::F)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have d := (cons_holds l _).mp (mem_worlds.mp ha)
    have e := (cons_holds (opposite l) _).mp (mem_worlds.mp hb)
    exact opposite_ne _ (d.1.symm.trans e.1)
  rw [union,Finset.card_union_of_disjoint apart]

private def shift {s : Finset Nat} (u v a : Bits s) : Bits s := fun i => a i + u i + v i

private theorem shift_twice {s : Finset Nat} (u v a : Bits s) : shift u v (shift u v a) = a := by
  funext i
  change (a i + u i + v i) + u i + v i = a i
  cases a i <;> cases u i <;> cases v i <;> rfl

private theorem shift_extend {s : Finset Nat} (u v a : Bits s) :
    extend s (shift u v a) = fun i => extend s a i + extend s u i + extend s v i := by
  funext i
  by_cases h : i ∈ s <;> simp [extend,h,shift]
  rfl

private theorem halves_equal {s : Finset Nat} {F : Equations} (l : Literal Nat)
    (left : (worlds s (pin l::F)).Nonempty) (right : (worlds s (pin (opposite l)::F)).Nonempty) :
    (worlds s (pin l::F)).card = (worlds s (pin (opposite l)::F)).card := by
  classical
  obtain ⟨u,hu⟩ := left
  obtain ⟨v,hv⟩ := right
  obtain ⟨bu,mu⟩ := (cons_holds l _).mp (mem_worlds.mp hu)
  obtain ⟨bv,mv⟩ := (cons_holds (opposite l) _).mp (mem_worlds.mp hv)
  have preserved (a : Bits s) (h : F.Holds (extend s a)) : F.Holds (extend s (shift u v a)) := by
    rw [shift_extend]
    exact AffineWidthTwo.mix3 h mu mv
  have flip (a : Bits s) : extend s (shift u v a) l.1 = !(extend s a l.1) := by
    change extend s v l.1 = !l.2 at bv
    rw [shift_extend]
    change extend s a l.1 + extend s u l.1 + extend s v l.1 = !(extend s a l.1)
    rw [bu,bv]
    cases l.2 <;> cases extend s a l.1 <;> decide
  have transport (a : Bits s) : a ∈ worlds s (pin l::F) ↔ shift u v a ∈ worlds s (pin (opposite l)::F) := by
    simp only [mem_worlds,cons_holds,opposite,flip]
    constructor
    · rintro ⟨b,h⟩
      exact ⟨congrArg Bool.not b,preserved a h⟩
    · rintro ⟨b,h⟩
      have orig := preserved (shift u v a) h
      rw [shift_twice] at orig
      exact ⟨by simpa only [Bool.not_not] using congrArg Bool.not b,orig⟩
  apply Finset.card_bij (fun a _ => shift u v a)
  · exact fun a ha => (transport a).mp ha
  · intro a _ b _ equal
    simpa only [shift_twice] using congrArg (shift u v) equal
  · intro b hb
    refine ⟨shift u v b,(transport _).mpr ?_,shift_twice u v b⟩
    rwa [shift_twice]

def weight : Nat → Equations → Clause Nat → Nat
  | 0, F, _ => if XORSAT.solve F then 1 else 0
  | k+1, F, [] => if XORSAT.solve F then 2^(k+1) else 0
  | k+1, F, l::rest =>
    let w := weight k (pin (opposite l)::F) rest
    if XORSAT.solve (pin l::F) then w else 2*w

private theorem weight_zero (k : Nat) (F : Equations) (c : Clause Nat) (no : ¬ XORSAT.Satisfiable F) :
    weight k F c = 0 := by
  induction k generalizing F c with
  | zero =>
    have dead : XORSAT.solve F = false := Bool.eq_false_iff.mpr (fun h => no ((XORSAT.solve_eq_true_iff F).mp h))
    simp [weight,dead]
  | succ k ih =>
    cases c with
    | nil =>
      have dead : XORSAT.solve F = false := Bool.eq_false_iff.mpr (fun h => no ((XORSAT.solve_eq_true_iff F).mp h))
      simp [weight,dead]
    | cons l rest =>
      have notSat : ¬ XORSAT.Satisfiable (pin (opposite l)::F) := by
        rintro ⟨a,ha⟩
        exact no ⟨a,((cons_holds (opposite l) a).mp ha).2⟩
      simp [weight,ih _ _ notSat]

private theorem bad_nil (s : Finset Nat) (F : Equations) : bad s F [] = worlds s F := by
  classical
  ext a
  simp [bad]

private theorem bad_cons (s : Finset Nat) (F : Equations) (l : Literal Nat) (c : Clause Nat) :
    bad s F (l::c) = bad s (pin (opposite l)::F) c := by
  classical
  ext a
  simp only [bad,Finset.mem_filter,mem_worlds,cons_holds,Clause.eval_cons,Bool.or_eq_false_iff,opposite]
  have sign : Literal.eval (extend s a) l = false ↔ extend s a l.1 = !l.2 := by
    cases h : extend s a l.1 <;> cases b : l.2 <;> simp [Literal.eval,h,b]
  rw [sign]
  tauto

theorem weight_exact (s : Finset Nat) (k : Nat) (F : Equations) (c : Clause Nat)
    (scope : Covered s F) (seen : ∀ l ∈ c, l.1 ∈ s) (width : c.length ≤ k) :
    weight k F c * (worlds s F).card = 2^k * (bad s F c).card := by
  classical
  induction k generalizing F c with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero width)
    subst c
    by_cases yes : XORSAT.solve F = true
    · simp [weight,yes,bad_nil]
    · simp [weight,yes,bad_nil,card_zero_of_unsat (fun h => yes ((XORSAT.solve_eq_true_iff _).mpr h))]
  | succ k ih =>
    cases c with
    | nil =>
      by_cases yes : XORSAT.solve F = true
      · simp [weight,yes,bad_nil]
      · simp [weight,yes,bad_nil,card_zero_of_unsat (fun h => yes ((XORSAT.solve_eq_true_iff _).mpr h))]
    | cons l rest =>
      let B := pin (opposite l)::F
      have sl := seen l List.mem_cons_self
      have sb : Covered s B := covered_cons scope sl
      have st : ∀ r ∈ rest, r.1 ∈ s := fun r h => seen r (List.mem_cons_of_mem _ h)
      have smaller : rest.length ≤ k := Nat.le_of_succ_le_succ width
      have exactTail := ih B rest sb st smaller
      have parts := split_card s F l
      rw [bad_cons,weight]
      change (if XORSAT.solve (pin l::F) then weight k B rest else 2 * weight k B rest) *
        (worlds s F).card = 2^(k+1) * (bad s B rest).card
      by_cases side : XORSAT.solve (pin l::F) = true
      · by_cases live : XORSAT.Satisfiable B
        · have halves := halves_equal l ((nonempty_worlds (covered_cons scope sl)).mpr ((XORSAT.solve_eq_true_iff _).mp side))
            ((nonempty_worlds sb).mpr live)
          rw [ite_eq_left side,parts,halves]
          calc
            _ = 2 * (weight k B rest * (worlds s B).card) := by ring
            _ = _ := by rw [exactTail,pow_succ]; ring
        · have empty := Finset.card_eq_zero.mp (card_zero_of_unsat (s := s) live)
          simp [side,weight_zero k B rest live,bad,empty]
      · have h : (worlds s (pin l::F)).card = 0 := card_zero_of_unsat (fun m => side ((XORSAT.solve_eq_true_iff _).mpr m))
        rw [ite_eq_right side,parts,h,zero_add,mul_assoc,exactTail,pow_succ]
        ring

end CanonicalResidual.PhaseJoin.AffineClauseVolume

#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.weight_exact
