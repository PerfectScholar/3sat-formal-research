import ResidualBinarySaturation
import SupportBlindNative
import ResidualSemanticBinaryVerifier

/-! A complete local rule can leave both an exact binary formula and arbitrary SAT fixed. -/
namespace CanonicalResidual.LocalBinary

open Cslib Cslib.Complexity Cslib.Logic.PL Finset DistinctSupports

private theorem probe_empty (a b c : Literal Nat)
    (ab : a.1 ≠ b.1) (ac : a.1 ≠ c.1) (bc : b.1 ≠ c.1) : probe [] a b c = true := by
  let x (v : Nat) := if v = c.1 then c.2 else if v = a.1 then !a.2 else !b.2
  apply (probe_iff (by simp [Binary]) a b c).mpr
  refine ⟨x,by simp,?_,?_,?_⟩
  · simp [Literal.eval,x,ac]
  · simp [Literal.eval,x,bc,Ne.symm ab]
  · simp [Literal.eval,x]

private theorem distinct_reject (a b c : Literal Nat)
    (ab : a.1 ≠ b.1) (ac : a.1 ≠ c.1) (bc : b.1 ≠ c.1) :
    tryRow [] [a,b,c] = none := by
  simp [tryRow,shorten,probe_empty a b c ab ac bc,probe_empty a c b ac ab (Ne.symm bc),
    probe_empty b c a bc (Ne.symm ab) (Ne.symm ac)]

theorem fixed_of_distinct_rows (f : CNF Nat)
    (every : ∀ r ∈ f, r.length = 3 ∧ (support r).card = 3) : Fixed (start f) := by
  have empty : (start f).1 = [] := by
    cases h : (start f).1 with
    | nil => rfl
    | cons r rest =>
      have used : r ∈ (start f).1 := h.symm ▸ List.mem_cons_self
      obtain ⟨present,bit⟩ := List.mem_filter.mp used
      have narrow : r.length ≤ 2 := of_decide_eq_true bit
      have wide := (every r present).1
      omega
  intro row inPending
  obtain ⟨len,size⟩ := every row (List.mem_filter.mp inPending).1
  rw [empty]
  rcases row with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp at len
  have sized : ({a.1,b.1,c.1} : Finset Nat).card = 3 := by
    simpa [support] using size
  have ab : a.1 ≠ b.1 := by
    intro eq
    have small := card_pair b.1 c.1
    simp only [eq,insert_idem] at sized
    omega
  have ac : a.1 ≠ c.1 := by
    intro eq
    have small := card_pair b.1 c.1
    have same : ({a.1,b.1,c.1} : Finset Nat) = {b.1,c.1} := by
      ext v
      simp [eq,or_comm]
    rw [same] at sized
    omega
  have bc : b.1 ≠ c.1 := by
    intro eq
    have small := card_pair a.1 c.1
    have same : ({a.1,b.1,c.1} : Finset Nat) = {a.1,c.1} := by
      ext v
      simp [eq]
    rw [same] at sized
    omega
  exact distinct_reject a b c ab ac bc

theorem saturate_of_fixed (f : CNF Nat) (fixed : Fixed (start f)) : saturate f = start f := by
  unfold saturate
  generalize f.length+1 = n
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,sweep_of_fixed fixed]

def FixedInputSAT : Set (CNF Nat) := {f | Fixed (start f) ∧ f ∈ ThreeSAT}

theorem fixedInputSAT_npHard : NPHard encCNF FixedInputSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨SupportBlindReduction.reduceThreeSAT,SupportBlindReduction.reduceThreeSAT_poly,fun f => ?_⟩
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have correct := SupportBlindReduction.reduceThreeSAT_correct f
  have narrow : ∀ c ∈ SupportBlindReduction.reduceThreeSAT f, c.length ≤ 3 :=
    fun c used => (shape.1 c used).1.le
  change f ∈ ThreeSAT ↔ Fixed (start (SupportBlindReduction.reduceThreeSAT f)) ∧
    (SupportBlindReduction.reduceThreeSAT f) ∈ ThreeSAT
  exact ⟨fun yes => ⟨fixed_of_distinct_rows _ shape.1,narrow,(correct.mp yes).2⟩,
    fun yes => correct.mpr ⟨shape,yes.2.2⟩⟩

def pinFormula : CNF Nat := DistinctSupportPins.pins.relabel Fin.val
def pinBinary : CNF Nat := GuardedCoreProjection.gadgetTwoCNF.relabel Fin.val

theorem pin_is_fixed : Fixed (start pinFormula) := by
  apply fixed_of_distinct_rows
  have check : pinFormula.all (fun c => decide (c.length = 3 ∧ (support c).card = 3)) = true := by decide
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp check r hr)

theorem pin_has_model : pinFormula.Satisfiable := ⟨fun v => v == 6,by decide⟩

theorem pin_exact_binary :
    Binary pinBinary ∧ (∀ a : Nat → Bool, pinBinary.eval a = pinFormula.eval a) := by
  constructor
  · intro r used
    change r ∈ GuardedCoreProjection.gadgetTwoCNF.map (Clause.relabel Fin.val) at used
    obtain ⟨c,known,rfl⟩ := List.mem_map.mp used
    exact (Clause.length_relabel _ _).trans_le (GuardedCoreProjection.gadget_two_width c known)
  · intro a
    simpa [pinBinary,pinFormula] using GuardedCoreProjection.gadget_two_exact (a ∘ Fin.val)

theorem pin_fails_to_shorten : (saturate pinFormula).2.length = 13 := by
  rw [saturate_of_fixed _ pin_is_fixed]
  decide

/-- The guarded reduction for all eight clauses on three distinct names. -/
private def impossible : CNF Nat :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => [(0,a),(1,b),(2,c)]

def guardedFixture : CNF Nat := SemanticBinary.guarded impossible

private theorem impossible_width : ∀ r ∈ impossible, r.length = 3 := by
  have all : impossible.all (fun r => decide (r.length = 3)) = true := by decide
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp all r hr)

private theorem impossible_unsat : ¬impossible.Satisfiable := by
  rintro ⟨a,yes⟩
  have bad : ([(0,!a 0),(1,!a 1),(2,!a 2)] : Clause Nat) ∈ impossible := by
    simp only [impossible,List.mem_flatMap,List.mem_map]
    refine ⟨!a 0,?_,!a 1,?_,!a 2,?_,rfl⟩ <;> simp
  have fails := (CNF.eval_eq_true_iff _ _).mp yes _ bad
  simp [Clause.eval_cons,Literal.eval] at fails

private def directWitness (a b c : Literal Nat) (v : Nat) : Bool :=
  if v = a.1 then !a.2 else if v = b.1 then !b.2 else if v = c.1 then c.2 else v == 0

private def witnessCheck (base : CNF Nat) (a b c : Literal Nat) : Bool :=
  let x := directWitness a b c
  base.eval x && (!Literal.eval x a && (!Literal.eval x b && Literal.eval x c))

private theorem witness_to_probe {base : CNF Nat} (width : Binary base) {a b c : Literal Nat}
    (tested : witnessCheck base a b c = true) : probe base a b c = true := by
  apply (probe_iff width a b c).mpr
  exact ⟨directWitness a b c,by simpa [witnessCheck] using tested⟩

private def rowCheck (base : CNF Nat) : Clause Nat → Bool
  | [a,b,c] => witnessCheck base a b c && (witnessCheck base a c b && witnessCheck base b c a)
  | _ => true

private theorem fixed_of_check {s : State} (width : Binary s.1)
    (passed : s.2.all (rowCheck s.1) = true) : Fixed s := by
  intro r used
  have check := List.all_eq_true.mp passed r used
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> try rfl
  obtain ⟨ab,ac,bc⟩ := (by simpa only [rowCheck,Bool.and_eq_true] using check :
    witnessCheck s.1 a b c = true ∧ witnessCheck s.1 a c b = true ∧ witnessCheck s.1 b c a = true)
  simp [tryRow,shorten,witness_to_probe width ab,witness_to_probe width ac,witness_to_probe width bc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem guardedFixture_fixed : Fixed (start guardedFixture) := by
  apply fixed_of_check (start_binary _)
  decide

theorem guardedFixture_exact_binary :
    (∃ g : CNF Nat, Binary g ∧ ∀ a, GuardedCoreProjection.Projects g guardedFixture.vars a ↔
      guardedFixture.eval a = true) ∧ guardedFixture.Satisfiable := by
  have closed := (SemanticBinary.majority_iff_unsat impossible impossible_width).mpr impossible_unsat
  exact ⟨(SemanticBinary.exact_binary_iff guardedFixture).mpr closed,⟨_,SemanticBinary.zero_model impossible⟩⟩

theorem guardedFixture_retains_ternaries : (saturate guardedFixture).2.length = 17 := by
  rw [saturate_of_fixed _ guardedFixture_fixed]
  decide

end CanonicalResidual.LocalBinary

#print axioms CanonicalResidual.LocalBinary.fixedInputSAT_npHard
#print axioms CanonicalResidual.LocalBinary.pin_exact_binary
#print axioms CanonicalResidual.LocalBinary.pin_fails_to_shorten
#print axioms CanonicalResidual.LocalBinary.guardedFixture_exact_binary
#print axioms CanonicalResidual.LocalBinary.guardedFixture_retains_ternaries
