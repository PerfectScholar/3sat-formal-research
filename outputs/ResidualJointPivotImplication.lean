import ResidualJointPivotBinaryPhase
import ResidualAffineCertificateNative
import ResidualTwoTerminalEntry

/-! Test logical implication from a binary CNF by refuting the negation of every target clause. -/
namespace CanonicalResidual.JointPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineCertificate (assumptions assumptions_false assumptions_poly)

private theorem assumptions_iff (r : Clause Nat) (a : Nat → Bool) :
    (assumptions r).eval a = true ↔ r.eval a = false := by
  refine ⟨fun h => Bool.eq_false_iff.mpr ?_,assumptions_false⟩
  intro good
  obtain ⟨l,hl,sign⟩ := (Clause.eval_eq_true_iff ..).mp good
  have row : [(l.1,!l.2)] ∈ assumptions r := List.mem_map_of_mem hl
  have yes := (CNF.eval_eq_true_iff ..).mp h _ row
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,sign] at yes

private theorem row_test (f : CNF Nat) (shape : ∀ r ∈ f, r.length ≤ 2) (r : Clause Nat) :
    (!TwoSAT.solve (f ++ assumptions r)) = true ↔ ∀ a, f.eval a = true → r.eval a = true := by
  have width : ∀ q ∈ f ++ assumptions r, q.length ≤ 2 := by
    intro q hq
    rcases List.mem_append.mp hq with old | extra
    · exact shape q old
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp extra
      simp
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ TwoSAT.solve (f ++ assumptions r) = true) ↔ _
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]
  constructor
  · intro no a model
    cases val : r.eval a with
    | true => rfl
    | false => exact (no ⟨a,by simp [CNF.eval_append,model,assumptions_false val]⟩).elim
  · rintro yes ⟨a,model⟩
    rw [CNF.eval_append,Bool.and_eq_true] at model
    obtain ⟨good,bad⟩ := model
    exact Bool.false_ne_true (((assumptions_iff r a).mp bad).symm.trans (yes a good))

def implies (p : CNF Nat × CNF Nat) : Bool :=
  if p.1.all (fun r => decide (r.length ≤ 2)) then
    p.2.all (fun r => !TwoSAT.solve (p.1 ++ assumptions r))
  else false

theorem implies_spec (f g : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 2) :
    implies (f,g) = true ↔ ∀ a, f.eval a = true → g.eval a = true := by
  have gate : f.all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (wide r hr))
  simp only [implies,gate,ite_true,List.all_eq_true,row_test f wide]
  exact ⟨fun h a model => (CNF.eval_eq_true_iff ..).mpr (fun r hr => h r hr a model),
    fun h r hr a model => (CNF.eval_eq_true_iff ..).mp (h a model) r hr⟩

theorem implies_poly : ComputableInPolyTime implies (encPair encCNF encCNF) encBool := by
  let row := BatchBinary.encRow
  let input := encPair encCNF encCNF
  let body := listAppend' (fst input row).fst' (assumptions_poly.comp (snd input row))
  have all := allWithInput (test := fun (p : CNF Nat × CNF Nat) r => !TwoSAT.solve (p.1 ++ assumptions r))
    (snd encCNF encCNF) (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp body))
  exact ((computableInPolyTime_all_length_le 2).comp (fst encCNF encCNF)).ite all (const false)

theorem phase_implies_exact (p : PairProjection.Input) (x y u v : Bool)
    (wide : ∀ r ∈ p.1, r.length ≤ 3) :
    implies (PairProjection.phase p x y, PairProjection.phase p u v) = true ↔
      ∀ a, (PairProjection.phase p x y).eval a = true → (PairProjection.phase p u v).eval a = true :=
  implies_spec _ _ (PairProjection.local_phase_binary p x y wide)

end CanonicalResidual.JointPivot

#print axioms CanonicalResidual.JointPivot.implies_spec
#print axioms CanonicalResidual.JointPivot.implies_poly
#print axioms CanonicalResidual.JointPivot.phase_implies_exact
