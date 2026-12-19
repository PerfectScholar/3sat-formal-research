import ResidualColourNeighbourhoodBoundaryNAEFanoNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoContract

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources resources_encoded_size)

set_option maxRecDepth 19000
set_option maxHeartbeats 3400000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev R := encClause encNat
private abbrev C := encCNF

theorem step_resources (f : Formula) : Resources f (step f) := by
  cases hit : pick f with
  | none =>
    rw [step,hit]
    exact ⟨le_rfl,le_rfl,fun _ used => used⟩
  | some s => simpa [step,hit] using contract_resources (picked_ready hit)

theorem rounds_resources (k : Nat) (f : Formula) : Resources f (step^[k] f) := by
  induction k generalizing f with
  | zero => exact ⟨le_rfl,le_rfl,fun _ used => used⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have first := step_resources f
    have tail := ih (step f)
    exact ⟨tail.rows.trans first.rows,tail.literals.trans first.literals,
      fun _ used => first.names (tail.names used)⟩

def storage (f : Formula) : Nat :=
  (C f).length + (2 * (4 * (C f).length + 5)) * (C f).length

theorem rounds_storage (f : Formula) (k : Nat) : (C (step^[k] f)).length ≤ storage f :=
  resources_encoded_size (rounds_resources k f)

theorem close_poly : ComputableInPolyTime close C C := by
  have n : PolyBounded (fun (f : Formula) => (C f).length) (fun f => (C f).length) := PolyBounded.self
  have cap : PolyBounded (fun (f : Formula) => (C f).length) storage :=
    n.add (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul n).add (PolyBounded.const 5))).mul n)
  exact iterateWith (step := fun (_ : Formula) g => step g) (id' (encIn := C))
    (length_list R) id' (step_poly.comp (snd C C)) cap (fun f k _ => rounds_storage f k)

def solve (f : Formula) : Option Bool :=
  (Quotient.Closure.solve (close f)).orElse (fun _ => Quotient.Closure.solve f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases result : Quotient.Closure.solve (close f) with
  | none => exact Quotient.Closure.solve_exact (by simpa [solve,result] using out)
  | some a => exact (Quotient.Closure.solve_exact
      (result.trans (by simpa [solve,result] using out))).trans (close_sat f)

theorem solves_prior {f : Formula} {b : Bool} (out : Quotient.Closure.solve f = some b) :
    solve f = some b := by
  cases result : Quotient.Closure.solve (close f) with
  | none => simpa [solve,result] using out
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((Quotient.Closure.solve_exact result).trans (close_sat f)).trans (Quotient.Closure.solve_exact out).symm
    cases a <;> cases b <;> simp_all [solve]

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b) (Quotient.Closure.solve_poly.comp close_poly)
    Quotient.Closure.solve_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : Quotient.Closure.solve (close f) <;> simp [solve,h])

theorem turns_perm {r : Row} {t : Quotient.Triple} (used : t ∈ turns r) :
    (Quotient.baseRow t).Perm r := by
  rcases List.mem_append.mp used with fwd | bwd
  · exact Quotient.view_perm fwd
  · obtain ⟨q,basis,rfl⟩ := List.mem_map.mp bwd
    exact (List.Perm.cons q.1 (List.Perm.swap q.2.1 q.2.2 [])).trans (Quotient.view_perm basis)

theorem positive_no_seeds {f : Formula} (positive : OneSAT.positiveCheck f = true) : seeds f = [] := by
  have every := (OneSAT.positiveCheck_iff f).mp positive
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t used
  obtain ⟨listed,good⟩ := List.mem_filter.mp used
  obtain ⟨r,src,turned⟩ := List.mem_flatMap.mp listed
  have same := turns_perm turned
  have left : t.1.2 = true := every r src _ (same.mem_iff.mp (by simp [Quotient.baseRow]))
  have middle : t.2.1.2 = true := every r src _ (same.mem_iff.mp (by simp [Quotient.baseRow]))
  simp [seed,left,middle] at good

theorem positive_fixed {f : Formula} (positive : OneSAT.positiveCheck f = true) : close f = f := by
  have fixed : step f = f := by simp [step,pick,candidates,positive_no_seeds positive]
  exact Function.iterate_fixed fixed _

theorem common_hard_image (f : Formula) :
    close (Quotient.Closure.terminalImage f) = Quotient.Closure.terminalImage f ∧
    Quotient.Closure.close (Quotient.Closure.terminalImage f) = Quotient.Closure.terminalImage f ∧
    ((Quotient.Closure.terminalImage f).NAESatisfiable ↔ f ∈ PositiveOneInExactThreeSAT) := by
  refine ⟨positive_fixed (Quotient.Closure.terminal_image_positive f),Quotient.Closure.terminal_image_fixed f,?_⟩
  exact CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness.source_exact _ _

theorem P_eq_NP_if_common_terminal_decider (fallback : Formula → Bool)
    (time : ComputableInPolyTime fallback C B)
    (correct : ∀ f, f.IsExactThreeDistinct → close f = f → Quotient.Closure.close f = f →
      (fallback f = true ↔ f.NAESatisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have source : PositiveOneInExactThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fallback ∘ Quotient.Closure.terminalImage,
      time.comp Quotient.Closure.terminal_image_poly,fun f => ?_⟩
    have shape : (Quotient.Closure.terminalImage f).IsExactThreeDistinct :=
      CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness.source_shape _ _
    obtain ⟨fixedFirst,fixedSecond,exactImage⟩ := common_hard_image f
    exact ((correct _ shape fixedFirst fixedSecond).trans exactImage).symm
  exact PositiveOneInExactThreeSAT_npComplete.P_eq_NP_of_mem_P source enc

#print axioms rounds_resources
#print axioms rounds_storage
#print axioms close_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly
#print axioms positive_fixed
#print axioms common_hard_image
#print axioms P_eq_NP_if_common_terminal_decider

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoContract
