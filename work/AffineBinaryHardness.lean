import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import GuardedAffineResearch

/-! Satisfiability for clauses of two affine tests is NP-hard even when every
test uses at most two variables. Each source clause is represented by two
binary clauses and one auxiliary variable named by the source clause. Identical
source clauses can share that auxiliary. -/

namespace AffineBinaryHardness

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

abbrev Var := Nat ⊕ Clause Nat
abbrev Signal := Option (Literal Var)
abbrev Test := Signal × Signal
abbrev BinaryClause := Test × Test
abbrev Formula := List BinaryClause

def signalValue (a : Var → Bool) (s : Signal) : Bool :=
  match s with
  | none => false
  | some l => l.eval a

def testValue (a : Var → Bool) (t : Test) : Bool :=
  xor (signalValue a t.1) (signalValue a t.2)

def accepts (a : Var → Bool) (c : BinaryClause) : Bool :=
  testValue a c.1 || testValue a c.2

def direct : Literal Nat → Signal := fun l => some (.inl l.1, l.2)

def source (c : Clause Nat) (i : Nat) : Signal := (c.map direct).getD i none

def auxiliary (c : Clause Nat) (polarity : Bool) : Signal := some (.inr c, polarity)

def leftClause (c : Clause Nat) : BinaryClause :=
  ((source c 0, none), (auxiliary c true, none))

def rightClause (c : Clause Nat) : BinaryClause :=
  ((source c 1, none), (auxiliary c false, source c 2))

def encode (f : CNF Nat) : Formula := f.map leftClause ++ f.map rightClause

def Satisfiable (f : Formula) : Prop := ∃ a : Var → Bool, ∀ c ∈ f, accepts a c = true

private theorem accepts_left (a : Var → Bool) (c : Clause Nat) :
    accepts a (leftClause c) = (signalValue a (source c 0) || a (.inr c)) := by
  simp [accepts, testValue, leftClause, auxiliary, signalValue, Literal.eval_mk]

private theorem accepts_right (a : Var → Bool) (c : Clause Nat) :
    accepts a (rightClause c) =
      (signalValue a (source c 1) || xor (!a (.inr c)) (signalValue a (source c 2))) := by
  simp [accepts, testValue, rightClause, auxiliary, signalValue, Literal.eval_mk]

theorem projection_gadget (x y z : Bool) :
    (∃ bit : Bool, (x || bit) = true ∧ (y || xor (!bit) z) = true) ↔
      (x || y || z) = true := by
  cases x <;> cases y <;> cases z <;> decide

private theorem threeOr_nonzero (bits : BitVec 3) :
    (bits.getLsbD 0 || bits.getLsbD 1 || bits.getLsbD 2) = true ↔ bits ≠ 0 := by
  simp only [Bool.or_eq_true]
  constructor
  · intro anyTrue allZero
    subst bits
    simp at anyTrue
  · intro nonzero
    by_contra noneTrue
    push Not at noneTrue
    apply nonzero
    apply BitVec.eq_of_getLsbD_eq
    intro i valid
    have index : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases index with rfl | rfl | rfl <;> simp_all

/-- On the three surviving bits, no conjunction of constraints with at most
    two affine observations each can describe this gadget's projection. -/
theorem projection_requires_three_observations {I : Type} (observe : I → BitVec 3 → BitVec 2)
    (affine : ∀ i, Research.TernaryAffine (observe i)) (reject : I → BitVec 2 → Prop)
    (represents : ∀ x, (∀ i, ¬ reject i (observe i x)) ↔
      ∃ bit : Bool, (x.getLsbD 0 || bit) = true ∧
        (x.getLsbD 1 || xor (!bit) (x.getLsbD 2)) = true) : False := by
  have correct (x : BitVec 3) : (∀ i, ¬ reject i (observe i x)) ↔ x ≠ 0 :=
    (represents x).trans ((projection_gadget _ _ _).trans (threeOr_nonzero x))
  have universallyAdmits (i : I) : ∀ x, ¬ reject i (observe i x) :=
    Research.noShortAffineRejection (k := 1) (observe i) (affine i) 0 (reject i)
      (fun x nonzero => (correct x).mpr nonzero i)
  exact (correct 0).mp (fun i => universallyAdmits i 0) rfl

private theorem chosen_gadget (x y z : Bool) (good : (x || y || z) = true) :
    (x || (!x || z)) = true ∧ (y || xor (!(!x || z)) z) = true := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem eval_first_three (a : Var → Bool) (c : Clause Nat) (width : c.length ≤ 3) :
    c.eval (a ∘ Sum.inl) =
      (signalValue a (source c 0) || signalValue a (source c 1) ||
        signalValue a (source c 2)) := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨more, tail⟩⟩⟩⟩
  · simp [source, signalValue]
  · simp [source, signalValue, direct, Literal.eval, Clause.eval_cons, Clause.eval_nil]
  · simp [source, signalValue, direct, Literal.eval, Clause.eval_cons, Clause.eval_nil]
  · simp [source, signalValue, direct, Literal.eval, Clause.eval_cons, Clause.eval_nil,
      Bool.or_assoc]
  · simp at width
    omega

def complete (a : Nat → Bool) : Var → Bool
  | .inl n => a n
  | .inr c =>
    let base := Sum.elim a (fun _ => false)
    !signalValue base (source c 0) || signalValue base (source c 2)

private theorem signalValue_source_eq {a b : Var → Bool} (same : ∀ n, a (.inl n) = b (.inl n))
    (c : Clause Nat) (i : Nat) : signalValue a (source c i) = signalValue b (source c i) := by
  unfold source
  by_cases index : i < c.length
  · rw [List.getD_eq_getElem _ _ (by simpa using index), List.getElem_map]
    simp [direct, signalValue, Literal.eval_mk, same]
  · have index' : (c.map direct).length ≤ i := by simpa using Nat.le_of_not_gt index
    rw [List.getD_eq_default _ _ index']
    rfl

theorem encode_iff (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) :
    Satisfiable (encode f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a, sat⟩
    refine ⟨a ∘ Sum.inl, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    have goodLeft := sat (leftClause c) (List.mem_append_left _ (List.mem_map_of_mem hc))
    have goodRight := sat (rightClause c) (List.mem_append_right _ (List.mem_map_of_mem hc))
    rw [accepts_left] at goodLeft
    rw [accepts_right] at goodRight
    rw [eval_first_three a c (width c hc)]
    exact (projection_gadget _ _ _).mp ⟨a (.inr c), goodLeft, goodRight⟩
  · rintro ⟨a, sat⟩
    let extension := complete a
    have restriction : extension ∘ Sum.inl = a := rfl
    have selection (c : Clause Nat) : extension (.inr c) =
        (!signalValue extension (source c 0) || signalValue extension (source c 2)) := by
      let base : Var → Bool := Sum.elim a (fun _ => false)
      change (!signalValue base (source c 0) || signalValue base (source c 2)) =
        (!signalValue extension (source c 0) || signalValue extension (source c 2))
      have same : ∀ n, base (.inl n) = extension (.inl n) := fun _ => rfl
      rw [signalValue_source_eq same c 0, signalValue_source_eq same c 2]
    have consistent (c : Clause Nat) (hc : c ∈ f) :
        accepts extension (leftClause c) = true ∧ accepts extension (rightClause c) = true := by
      have accepted := ((CNF.eval_eq_true_iff _ _).mp sat) c hc
      rw [← restriction, eval_first_three extension c (width c hc)] at accepted
      rw [accepts_left, accepts_right, selection]
      exact chosen_gadget _ _ _ accepted
    refine ⟨extension, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨sourceClause, present, rfl⟩ := List.mem_map.mp left
      exact (consistent sourceClause present).1
    · obtain ⟨sourceClause, present, rfl⟩ := List.mem_map.mp right
      exact (consistent sourceClause present).2

theorem encode_length (f : CNF Nat) : (encode f).length = 2 * f.length := by
  simp [encode, two_mul]

def encVar : Var ↪ List Bool := encSum encNat (encClause encNat)
def encSignal : Signal ↪ List Bool := encOption (encPair encVar encBool)
def encTest : Test ↪ List Bool := encPair encSignal encSignal
def encBinaryClause : BinaryClause ↪ List Bool := encPair encTest encTest
def encFormula : Formula ↪ List Bool := encList encBinaryClause

private theorem direct_polynomial : ComputableInPolyTime direct (encPair encNat encBool) encSignal := by
  unfold direct encSignal encVar
  fun_prop

private theorem source_polynomial (i : Nat) :
    ComputableInPolyTime (fun c => source c i) (encClause encNat) encSignal := by
  exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.map direct_polynomial)
    (ComputableInPolyTime.const i) none

private theorem auxiliary_polynomial (polarity : Bool) :
    ComputableInPolyTime (fun c => auxiliary c polarity) (encClause encNat) encSignal := by
  unfold auxiliary encSignal encVar
  fun_prop

theorem encode_polynomial : ComputableInPolyTime encode encCNF encFormula := by
  have constant : ComputableInPolyTime (fun _ : Clause Nat => (none : Signal))
      (encClause encNat) encSignal := ComputableInPolyTime.const _
  have left : ComputableInPolyTime leftClause (encClause encNat) encBinaryClause :=
    ((source_polynomial 0).prod constant).prod ((auxiliary_polynomial true).prod constant)
  have right : ComputableInPolyTime rightClause (encClause encNat) encBinaryClause :=
    ((source_polynomial 1).prod constant).prod
      ((auxiliary_polynomial false).prod (source_polynomial 2))
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.map left)
    (ComputableInPolyTime.map right)

def language : Set Formula := {f | Satisfiable f}

def reduceSat (f : CNF Nat) : Formula := encode (toThreeSAT f)

theorem native_reduction : PolyTimeReducible encCNF encFormula SAT language := by
  refine ⟨reduceSat, encode_polynomial.comp computableInPolyTime_toThreeSAT, fun f => ?_⟩
  have width : ∀ c ∈ toThreeSAT f, c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    simpa using CNF.length_le_three_of_mem_to3CNF hd
  change f ∈ SAT ↔ Satisfiable (encode (toThreeSAT f))
  rw [encode_iff _ width]
  exact (mem_ThreeSAT_toThreeSAT_iff f).symm.trans (and_iff_right width)

theorem binary_npHard : NPHard encFormula language :=
  CookLevin.SAT_npHard.trans native_reduction

theorem P_eq_NP_of_binary_decision_in_P (fast : language ∈ P encFormula)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (native_reduction.mem_P fast) enc

end AffineBinaryHardness

#print axioms AffineBinaryHardness.encode_iff
#print axioms AffineBinaryHardness.encode_length
#print axioms AffineBinaryHardness.encode_polynomial
#print axioms AffineBinaryHardness.binary_npHard
#print axioms AffineBinaryHardness.P_eq_NP_of_binary_decision_in_P
#print axioms AffineBinaryHardness.projection_requires_three_observations
