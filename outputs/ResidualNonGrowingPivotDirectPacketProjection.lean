import ResidualNonGrowingPivotPacketBarrier

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Direct

open Cslib.Logic.PL
open TwoShared (Pair arm)
open ParityElimination (ParityLiteral ParityCNF parityEval evalSupport)

set_option maxHeartbeats 1800000

def pivot (e : Edge) : Nat := e.1.1.1

def visibleNames (e : Edge) : List Nat := [e.1.2.1,e.2.1.1,e.2.2.1]

def privatePivot (b : Bank) (e : Edge) : Bool :=
  !(visibleNames e).contains (pivot e) &&
    b.all (fun q => q == e || !(Interfaces.edgeNames q).contains (pivot e))

theorem privatePivot_exact (b : Bank) (e : Edge) : privatePivot b e = true ↔
    pivot e ∉ visibleNames e ∧ ∀ q ∈ b, q = e ∨ pivot e ∉ Interfaces.edgeNames q := by
  simp [privatePivot,List.all_eq_true]

def test (p : Pair) (value : Bool) : ParityLiteral :=
  let equation := parity (lits p) value
  (equation.vars,equation.rhs)

theorem test_exact (p : Pair) (bit : Bool) (a : Nat → Bool) :
    (evalSupport (test p bit).1 a == (test p bit).2) = true ↔ mode a p = bit := by
  simp only [beq_iff_eq]
  change (parity (lits p) bit).Holds a ↔ _
  simpa [lits,mode] using parity_exact (lits p) bit a

def full (e : Edge) : ParityCNF :=
  [[test e.1 false,test e.2 true],
   [test e.1 true,test e.2 false],
   [test e.1 true,test (e.1.1,e.2.1) true]]

def projected (e : Edge) : ParityCNF :=
  [[test (e.1.2,e.2.1) true,test (e.1.2,e.2.2) true]]

set_option linter.unusedSimpArgs false in
theorem full_exact (e : Edge) (a : Nat → Bool) :
    parityEval (full e) a = true ↔ (arm e.1 e.2).eval a = true := by
  rw [exact_arm]
  simp only [full,parityEval,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
    Bool.or_false,Bool.and_true,Bool.and_eq_true,Bool.or_eq_true,test_exact]
  cases h : mode a e.1 <;> cases j : mode a e.2 <;>
    cases x : e.1.1.eval a <;> cases y : e.2.1.eval a <;>
    simp [h,j,x,y,mode,Bool.add_eq_xor]

theorem projected_exact (e : Edge) (a : Nat → Bool) :
    parityEval (projected e) a = true ↔
      (e.1.2.eval a ≠ e.2.1.eval a ∨ e.1.2.eval a ≠ e.2.2.eval a) := by
  simp only [projected,parityEval,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
    Bool.or_false,Bool.and_true,Bool.or_eq_true,test_exact]
  cases x : e.1.2.eval a <;> cases y : e.2.1.eval a <;> cases z : e.2.2.eval a <;>
    simp [mode,x,y,z,Bool.add_eq_xor]

def slack (e : Edge) (a : Nat → Bool) : Bool :=
  e.1.2.eval a + e.2.1.eval a + e.2.2.eval a

private theorem projected_of_arm (e : Edge) (a : Nat → Bool) (model : (arm e.1 e.2).eval a = true) :
    parityEval (projected e) a = true := by
  rw [arm,packet_count] at model
  rw [projected_exact]
  cases t : e.1.1.eval a <;> cases x : e.1.2.eval a <;>
    cases y : e.2.1.eval a <;> cases z : e.2.2.eval a <;>
    simp [weight,t,x,y,z] at model ⊢

private theorem arm_of_slack (e : Edge) (a : Nat → Bool)
    (ok : parityEval (projected e) a = true) (value : e.1.1.eval a = slack e a) :
    (arm e.1 e.2).eval a = true := by
  rw [projected_exact] at ok
  rw [arm,packet_count,value]
  cases x : e.1.2.eval a <;> cases y : e.2.1.eval a <;> cases z : e.2.2.eval a <;>
    simp [slack,weight,x,y,z,Bool.add_eq_xor] at ok ⊢

def owner (b : Bank) (v : Nat) : Option Edge :=
  b.find? (fun e => privatePivot b e && pivot e == v)

private theorem owner_some {b : Bank} {v : Nat} {e : Edge} (hit : owner b v = some e) :
    e ∈ b ∧ privatePivot b e = true ∧ pivot e = v := by
  have found := List.find?_some hit
  exact ⟨List.mem_of_find?_eq_some hit,(Bool.and_eq_true_iff.mp found).1,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp found).2⟩

private theorem owner_pivot {b : Bank} {e : Edge} (inBank : e ∈ b) (own : privatePivot b e = true) :
    owner b (pivot e) = some e := by
  cases pick : owner b (pivot e) with
  | none =>
    have missing := List.find?_eq_none.mp pick e inBank
    simp [own] at missing
  | some q =>
    obtain ⟨inQ,_,same⟩ := owner_some pick
    rcases (privatePivot_exact b e).mp own |>.2 q inQ with equal | absent
    · exact congrArg some equal
    · exact (absent (by rw [← same]; simp [Interfaces.edgeNames,pivot])).elim

def restore (b : Bank) (a : Nat → Bool) (v : Nat) : Bool :=
  match owner b v with
  | none => a v
  | some e => if e.1.1.2 then slack e a else !slack e a

theorem restore_unowned (b : Bank) (a : Nat → Bool) {v : Nat} (absent : owner b v = none) :
    restore b a v = a v := by simp [restore,absent]

private theorem visible_unowned {b : Bank} {e : Edge} (used : e ∈ b) {v : Nat}
    (live : v ∈ visibleNames e) : owner b v = none := by
  cases hit : owner b v with
  | none => rfl
  | some q =>
    obtain ⟨_,guard,eq⟩ := owner_some hit
    have known := (privatePivot_exact b q).mp guard
    rcases known.2 e used with same | absent
    · subst e
      exact (known.1 (eq ▸ live : pivot q ∈ visibleNames q)).elim
    · apply (absent _).elim
      rw [eq]
      simpa [Interfaces.edgeNames,visibleNames,pivot] using
        (List.mem_cons_of_mem (pivot e) live : v ∈ pivot e :: visibleNames e)

private theorem inactive_unowned {b : Bank} {e : Edge} (used : e ∈ b)
    (off : privatePivot b e ≠ true) : owner b (pivot e) = none := by
  cases hit : owner b (pivot e) with
  | none => rfl
  | some q =>
    obtain ⟨_,guard,eq⟩ := owner_some hit
    rcases (privatePivot_exact b q).mp guard |>.2 e used with same | absent
    · exact (off (same ▸ guard)).elim
    · exact (absent (by rw [eq]; simp [Interfaces.edgeNames,pivot])).elim

def emit (b : Bank) (e : Edge) : ParityCNF :=
  if privatePivot b e then projected e else full e

def compile (b : Bank) : ParityCNF := b.flatMap (emit b)

theorem compile_exact (b : Bank) (a : Nat → Bool) :
    parityEval (compile b) a = true ↔
      (encode b).eval (restore b a) = true := by
  simp only [compile,parityEval,List.all_eq_true,List.forall_mem_flatMap,encode_exact]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro used
  have visible (l : Lit) (live : l.1 ∈ visibleNames e) : l.eval (restore b a) = l.eval a := by
    simp only [Literal.eval,restore_unowned b a (visible_unowned used live)]
  have x := visible e.1.2 (by simp [visibleNames])
  have y := visible e.2.1 (by simp [visibleNames])
  have z := visible e.2.2 (by simp [visibleNames])
  rw [← List.all_eq_true]
  change parityEval (emit b e) a = true ↔ _
  by_cases own : privatePivot b e = true
  · rw [emit,ite_eq_left own]
    have carried : parityEval (projected e) a = true ↔
        parityEval (projected e) (restore b a) = true := by rw [projected_exact,projected_exact,x,y,z]
    have localValue : e.1.1.eval (restore b a) = slack e (restore b a) := by
      rw [show slack e (restore b a) = slack e a from by simp [slack,x,y,z]]
      have input : restore b a e.1.1.1 = if e.1.1.2 then slack e a else !slack e a := by
        simp [restore,show e.1.1.1 = pivot e from rfl,owner_pivot used own]
      simp only [Literal.eval,input]
      cases e.1.1.2 <;> cases slack e a <;> decide
    exact ⟨fun h => arm_of_slack e _ (carried.mp h) localValue,
      fun h => carried.mpr (projected_of_arm e _ h)⟩
  · rw [emit,ite_eq_right own,full_exact,exact_arm,exact_arm]
    have t : e.1.1.eval (restore b a) = e.1.1.eval a := by
      have same : restore b a e.1.1.1 = a e.1.1.1 := restore_unowned b a (inactive_unowned used own)
      simp only [Literal.eval,same]
    simp only [mode,t,x,y,z]

theorem compile_sat (b : Bank) :
    (∃ a : Nat → Bool, parityEval (compile b) a = true) ↔ (encode b).Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨restore b a,(compile_exact b a).mp yes⟩
  · rintro ⟨a,model⟩
    refine ⟨a,?_⟩
    simp only [compile,parityEval,List.all_eq_true,List.forall_mem_flatMap]
    intro e used
    rw [← List.all_eq_true]
    change parityEval (emit b e) a = true
    have holds := (encode_exact b a).mp model e used
    by_cases own : privatePivot b e = true
    · simpa [emit,own] using projected_of_arm e a holds
    · simpa [emit,own,full_exact] using holds

theorem compile_size (b : Bank) :
    (compile b).length = b.length + 2 * (b.filter fun e => !privatePivot b e).length := by
  have count (todo : Bank) :
      (todo.flatMap (emit b)).length = todo.length + 2 * (todo.filter fun e => !privatePivot b e).length := by
    induction todo with
    | nil => rfl
    | cons e es ih =>
      cases h : privatePivot b e <;>
        simp [emit,h,full,projected,ih] <;> omega
  exact count b

theorem compile_shape (b : Bank) :
    ∀ r ∈ compile b, r.length = 2 ∧ ∀ l ∈ r,l.1.length = 2 := by
  intro r used
  obtain ⟨e,_,localRow⟩ := List.mem_flatMap.mp used
  by_cases h : privatePivot b e = true
  · rw [emit,ite_eq_left h,projected,List.mem_singleton] at localRow
    subst r
    simp [test,parity,lits]
  · rw [emit,ite_eq_right h,full] at localRow
    simp only [List.mem_cons,List.not_mem_nil,or_false] at localRow
    rcases localRow with rfl | rfl | rfl <;> simp [test,parity,lits]

def compileRaw (f : CNF Nat) : ParityCNF := compile (extract f)

theorem compileRaw_exact (f : CNF Nat) (cover : PacketBarrier.recognized f = true) :
    (∃ a : Nat → Bool, parityEval (compileRaw f) a = true) ↔ f.Satisfiable := by
  rw [compileRaw,compile_sat]
  exact ⟨fun ⟨a,model⟩ => ⟨a,covered_exact cover model⟩,fun ⟨a,model⟩ => ⟨a,extract_sound f model⟩⟩

def prepare (f : CNF Nat) : Option ParityCNF :=
  let b := extract f
  if covered (encode b) f then some (compile b) else none

theorem prepare_exact {f : CNF Nat} {r : ParityCNF} (found : prepare f = some r) :
    (∃ a : Nat → Bool, parityEval r a = true) ↔ f.Satisfiable := by
  change (if PacketBarrier.recognized f = true then some (compileRaw f) else none) = some r at found
  split at found
  · next cover =>
    cases found
    exact compileRaw_exact f cover
  · cases found

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Direct
