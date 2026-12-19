import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsWideInterfaceEncoding
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsWideInterfaceSize

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

open SignedSharing (Form)

abbrev Optional (k : Nat) := {w : Phase k // w ≠ fun _ => false}

def tailPhase {k : Nat} (a : Phase (k+1)) : Phase k := fun i => a i.succ ^^ a 0

theorem optional_count (k : Nat) : Fintype.card (Optional k) = 2^k-1 := by
  classical
  change Fintype.card {w : Phase k // ¬ w = (fun _ => false)} = _
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  simp

private theorem tail_opposite {k : Nat} (a : Phase (k+1)) :
    tailPhase (opposite a) = tailPhase a := by
  funext i
  cases x : a i.succ <;> cases z : a 0 <;> simp [tailPhase,opposite,x,z]

private theorem tail_const (k : Nat) (b : Bool) :
    tailPhase (fun _ : Fin (k+1) => b) = fun _ => false := by
  funext i
  cases b <;> rfl

private theorem tail_lift {k : Nat} (w : Phase k) : tailPhase (Fin.cons false w) = w := by
  funext i
  simp [tailPhase]

/-- Arbitrary acceptance bits on the nonconstant complement pairs. -/
noncomputable def relation {k : Nat} (bits : Optional k → Bool) (a : Phase (k+1)) : Bool := by
  classical
  exact if h : tailPhase a ≠ (fun _ => false) then bits ⟨tailPhase a,h⟩ else true

theorem relation_constants {k : Nat} (bits : Optional k → Bool) (b : Bool) :
    relation bits (fun _ : Fin (k+1) => b) = true := by
  classical
  simp [relation,tail_const]

theorem relation_opposite {k : Nat} (bits : Optional k → Bool) (a : Phase (k+1)) :
    relation bits (opposite a) = relation bits a := by
  classical
  unfold relation
  rw [tail_opposite]

theorem relation_independent {k : Nat} (bits : Optional k → Bool) (w : Optional k) :
    relation bits (Fin.cons false w.val) = bits w := by
  classical
  unfold relation
  rw [tail_lift]
  exact dite_eq_left w.property

def Represents {k : Nat} (f : Form) (bits : Optional k → Bool) : Prop :=
  ∀ a, Interface f a ↔ relation bits a = true

theorem all_bit_tables_realized {k : Nat} (bits : Optional k → Bool) : ∃ f : Form, Represents f bits :=
  ⟨_,all_interfaces 0 (relation bits) (relation_constants bits false) (relation_constants bits true)
    (relation_opposite bits)⟩

noncomputable def observes {k r : Nat} (p : FormulaCode (k+1) r) (w : Optional k) : Bool := by
  classical
  exact if Interface (decode p) (Fin.cons false w.val) then true else false

private theorem observes_exact {k r : Nat} (p : FormulaCode (k+1) r) (w : Optional k) :
    observes p w = true ↔ Interface (decode p) (Fin.cons false w.val) := by
  classical
  simp [observes]

theorem counting_bound {k r : Nat}
    (allSmall : ∀ bits : Optional k → Bool, ∃ f : Form, f.length ≤ r ∧ Represents f bits) :
    2^(2^k-1) ≤ ((k+1)+3*r)^(3*r) := by
  classical
  have surjects : Function.Surjective (observes (k := k) (r := r)) := by
    intro bits
    obtain ⟨f,small,spec⟩ := allSmall bits
    obtain ⟨p,exactly⟩ := formula_has_code (Nat.succ_pos _) small
    refine ⟨p,funext fun w => Bool.eq_iff_iff.mpr ?_⟩
    rw [observes_exact,exactly,spec,relation_independent]
  have count := Fintype.card_le_of_surjective _ surjects
  change Fintype.card (Optional k → Bool) ≤ Fintype.card (FormulaCode (k+1) r) at count
  have tableCount : Fintype.card (Optional k → Bool) = 2^(2^k-1) := by
    rw [Fintype.card_fun,Fintype.card_bool,optional_count]
  rwa [tableCount,encoding_count] at count

theorem some_large_interface {k r : Nat}
    (notEnough : ((k+1)+3*r)^(3*r) < 2^(2^k-1)) :
    ∃ bits : Optional k → Bool, (∃ f : Form, Represents f bits) ∧
      ∀ f : Form, Represents f bits → r < f.length := by
  classical
  have noSmall : ¬ ∀ bits : Optional k → Bool, ∃ f : Form, f.length ≤ r ∧ Represents f bits :=
    fun allSmall => (Nat.not_lt_of_ge (counting_bound allSmall)) notEnough
  obtain ⟨bits,none⟩ := not_forall.mp noSmall
  exact ⟨bits,all_bit_tables_realized bits,fun f h => lt_of_not_ge (fun small => none ⟨f,small,h⟩)⟩

theorem exponential_rows {k r : Nat} (budget : 3*r*(k+2) < 2^k-1) :
    ∃ bits : Optional k → Bool, (∃ f : Form, Represents f bits) ∧
      ∀ f : Form, Represents f bits → r < f.length := by
  apply some_large_interface
  have grow : r ≤ 3*r*(k+2) :=
    (show r ≤ 3*r by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have rBound : r ≤ 2^k := by omega
  have kBound : k+1 ≤ 2^k := by
    clear grow rBound budget
    induction k with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have namesBound : (k+1)+3*r ≤ 2^(k+2) := by
    rw [Nat.pow_add]
    norm_num
    omega
  calc
    ((k+1)+3*r)^(3*r) ≤ (2^(k+2))^(3*r) := Nat.pow_le_pow_left namesBound _
    _ = 2^(3*r*(k+2)) := by rw [← Nat.pow_mul,Nat.mul_comm (k+2)]
    _ < 2^(2^k-1) := Nat.pow_lt_pow_right (by decide) budget

theorem worst_case_row_lower (k : Nat) :
    ∃ bits : Optional k → Bool, (∃ f : Form, Represents f bits) ∧
      ∀ f : Form, Represents f bits → 2^k-1 ≤ 3*f.length*(k+2) := by
  let target := 2^k-1
  by_cases vacuous : target = 0
  · refine ⟨fun _ => true,all_bit_tables_realized _,fun f _ => ?_⟩
    change target ≤ _
    simp [vacuous]
  let cost := 3*(k+2)
  let r := (target-1)/cost
  have priced (n : Nat) : 3*n*(k+2) = n*cost := by dsimp [cost]; ring
  have reserve : r*cost ≤ target-1 := Nat.div_mul_le_self _ _
  have hit : 3*r*(k+2) < 2^k-1 := by
    rw [priced]
    change r*cost < target
    omega
  obtain ⟨bits,existsF,long⟩ := exponential_rows hit
  refine ⟨bits,existsF,fun f known => ?_⟩
  change target ≤ _
  rw [priced]
  by_contra! tooFew
  have below : f.length*cost ≤ target-1 := by omega
  have costPos : 0 < cost := by dsimp [cost]; positivity
  exact (Nat.not_le_of_gt (long f known)) ((Nat.le_div_iff_mul_le costPos).mpr below)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
