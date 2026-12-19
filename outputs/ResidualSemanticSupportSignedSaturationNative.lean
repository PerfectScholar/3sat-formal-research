import ResidualSemanticSupportSignedSaturation
import ResidualSemanticSupportSignedFloodNative

/-! Bound the running encoding by the starting names and the wide rows of the input. -/
namespace CanonicalResidual.SemanticSupport.SignedSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 650000

private abbrev C := encCNF
private abbrev N := encNat

private def looseRows (n : Nat) : Nat := n + (1 + 2*n + (2*n)*(2*n))

def bitBudget (f : CNF Nat) : Nat :=
  let n := (C f).length
  (4*n+2) * ((n+2) * looseRows n) + looseRows n

private theorem rows_bound (f : CNF Nat) : rowBudget f ≤ looseRows (C f).length := by
  have w : (wideRows f).length ≤ (C f).length :=
    (List.filter_sublist (l := f)).length_le.trans (length_le_length_encList BatchBinary.encRow f)
  have n : f.numVars ≤ (C f).length := (CNF.numVars_le_length_vars _).trans (SAT.length_vars_le f)
  simp only [rowBudget,looseRows,pow_two]
  gcongr

theorem state_bits {f g : CNF Nat} (h : StateBound f g) : (C g).length ≤ bitBudget f := by
  have rows := h.rows.trans (rows_bound f)
  have literals := (CNF.length_vars_le_mul_length h.width).trans
    (Nat.mul_le_mul_left ((C f).length+2) rows)
  exact (HornPair.formula_encoding_from_names h.names).trans
    (Nat.add_le_add (Nat.mul_le_mul_left (4*(C f).length+2) literals) rows)

theorem ternary_state_bits (k t : Nat) (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    (C ((advance k)^[t] (initial k f))).length ≤ (12*(C f).length+7) * rowBudget f := by
  have invariant : ∀ rounds, let g := (advance k)^[rounds] (initial k f)
      StateBound f g ∧ ∀ r ∈ g, r.length ≤ 3 := by
    intro rounds
    induction rounds with
    | zero => exact ⟨initial_bound k f,FloodClosure.saturate_width k
        (fun r hr => width r (List.mem_dedup.mp hr))⟩
    | succ rounds ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨advance_bound k ih.1,advance_width k (by decide : 2 ≤ 3) ih.2⟩
  let g := (advance k)^[t] (initial k f)
  obtain ⟨bound,narrow⟩ := invariant t
  have literals : g.vars.length ≤ 3 * rowBudget f :=
    (CNF.length_vars_le_mul_length narrow).trans (Nat.mul_le_mul_left 3 bound.rows)
  calc
    (C g).length ≤ (4*(C f).length+2) * g.vars.length+g.length :=
      HornPair.formula_encoding_from_names bound.names
    _ ≤ (4*(C f).length+2) * (3 * rowBudget f)+rowBudget f :=
      Nat.add_le_add (Nat.mul_le_mul_left _ literals) bound.rows
    _ = (12*(C f).length+7) * rowBudget f := by ring

theorem bitBudget_poly : PolyBounded (fun f => (C f).length) bitBudget := by
  let norm (f : CNF Nat) := (C f).length
  have input : PolyBounded norm norm := PolyBounded.self
  have lin : PolyBounded norm (fun f => 2 * norm f) := (PolyBounded.const 2).mul input
  have rows : PolyBounded norm (fun f => looseRows (norm f)) :=
    input.add (((PolyBounded.const 1).add lin).add (lin.mul lin))
  have items : PolyBounded norm (fun f => (norm f + 2) * looseRows (norm f)) :=
    (input.add (.const 2)).mul rows
  have price : PolyBounded norm (fun f => 4 * norm f + 2) := ((PolyBounded.const 4).mul input).add (.const 2)
  exact (price.mul items).add rows

theorem count_poly : ComputableInPolyTime (fun f : CNF Nat => f.numVars) C encUnary :=
  ((length_list N).comp (CNF.computableInPolyTime_distinctVars N)).of_enc_eq
    (fun f => congrArg encUnary (CNF.length_distinctVars f).symm)

theorem initial_poly (k : Nat) : ComputableInPolyTime (initial k) C C :=
  (FloodClosure.saturate_poly k).comp AutarkyProfile.uniqueRows_poly

theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) C C := by
  let data := encPair C C
  let old := fst C C
  let rebuilt := snd C C
  have guard : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => decide (p.2.numVars < p.1.numVars))
      data encBool :=
    unary_lt' (count_poly.comp rebuilt) (count_poly.comp old)
  have run := guard.ite ((initial_poly k).comp rebuilt) old
  have package : ComputableInPolyTime (fun f : CNF Nat => (f,SignedFlood.prepare k f)) C data :=
    id'.prod (SignedFlood.prepare_poly k)
  apply (run.comp package).of_enc_eq
  intro f
  change C (advance k f) = C (if decide ((SignedFlood.prepare k f).numVars < f.numVars) = true then
    initial k (SignedFlood.prepare k f) else f)
  simp only [advance,initial,decide_eq_true_eq]

theorem saturate_poly (k : Nat) : ComputableInPolyTime (saturate k) C C := by
  have run := (iterate_spec count_poly (initial_poly k) (advance_poly k)
    (fun f _ g => StateBound f g) (initial_bound k)
    (fun _ _ _ _ h => advance_bound k h)
    (size := bitBudget) bitBudget_poly
    (fun _ _ _ _ h => state_bits h)).1
  exact run.of_enc_eq (fun _ => rfl)

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (SignedFlood.solve k f).orElse (fun _ => SignedFlood.solve k (saturate k f))

theorem solve_sound {k : Nat} {f : CNF Nat} {b : Bool} (h : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : SignedFlood.solve k f with
  | none =>
    have found : SignedFlood.solve k (saturate k f) = some b := by simpa [solve,old] using h
    exact (SignedFlood.solve_sound found).trans (saturate_sat k f)
  | some _ => exact SignedFlood.solve_sound (old.trans (by simpa [solve,old] using h))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C (encOption encBool) := by
  have old := SignedFlood.solve_poly k
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) old
    (old.comp (saturate_poly k)) ((optionSome encBool).comp (snd C encBool))
  exact run.of_enc_eq fun f => by cases old : SignedFlood.solve k f <;> simp [solve,old]

theorem solve_preserves {k : Nat} {f : CNF Nat} {b : Bool} (old : SignedFlood.solve k f = some b) :
    solve k f = some b := by simp [solve,old]

private def widthCheck (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def prepareThree (k : Nat) (f : CNF Nat) : CNF Nat :=
  if widthCheck f then saturate k f else [[]]

theorem prepareThree_poly (k : Nat) : ComputableInPolyTime (prepareThree k) C C := by
  have check : ComputableInPolyTime widthCheck C encBool :=
    allWithInput id' (unary_le' ((length_list BatchBinary.encLit).comp (snd C BatchBinary.encRow)) (const 3))
  exact (check.ite (saturate_poly k) (const ([[]] : CNF Nat))).of_enc_eq (fun _ => rfl)

def Fixed (k : Nat) (f : CNF Nat) : Prop :=
  (∀ r ∈ f, r.length ≤ 3) ∧ FloodClosure.advance k f = f ∧ advance k f = f ∧ SignedFlood.edges k f = []

theorem prepareThree_fixed (k : Nat) (f : CNF Nat) : Fixed k (prepareThree k f) := by
  unfold prepareThree
  split
  · rename_i good
    exact ⟨saturate_width k (by decide : 2 ≤ 3) ((widthCheck_iff f).mp good),
      unary_fixed k f,saturate_fixed k f,no_edges k f⟩
  · exact ⟨by simp,rfl,rfl,rfl⟩

theorem prepareThree_exact (k : Nat) (f : CNF Nat) : (prepareThree k f).Satisfiable ↔ f ∈ ThreeSAT := by
  change (prepareThree k f).Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases good : widthCheck f = true
  · simpa [prepareThree,good] using saturate_sat k f
  · simp [prepareThree,good,CNF.Satisfiable,CNF.eval_cons]

def FixedThreeSAT (k : Nat) : Set (CNF Nat) := {f | Fixed k f ∧ f.Satisfiable}

theorem fixedThreeSAT_hard (k : Nat) : NPHard C (FixedThreeSAT k) := by
  apply ThreeSAT_npHard.trans ⟨prepareThree k,prepareThree_poly k,?_⟩
  intro f
  change f ∈ ThreeSAT ↔ Fixed k (prepareThree k f) ∧ (prepareThree k f).Satisfiable
  rw [and_iff_right (prepareThree_fixed k f)]
  exact (prepareThree_exact k f).symm

theorem P_eq_NP_of_fixed_solver (k : Nat) (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C encBool)
    (correct : ∀ f, Fixed k f → (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ prepareThree k)
    (native.comp (prepareThree_poly k))
    (fun f => (correct _ (prepareThree_fixed k f)).trans (prepareThree_exact k f)) enc

end CanonicalResidual.SemanticSupport.SignedSaturation
