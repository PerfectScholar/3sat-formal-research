import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotientClosure
import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotientNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery

set_option maxRecDepth 18500
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF

structure Resources (f g : Formula) : Prop where
  rows : g.length ≤ f.length
  literals : g.vars.length ≤ f.vars.length
  names : g.vars ⊆ f.vars

private theorem resources_refl (f : Formula) : Resources f f := ⟨le_rfl,le_rfl,fun _ h => h⟩

private theorem resources_trans {f g h : Formula} (old : Resources f g) (new : Resources g h) : Resources f h :=
  ⟨new.rows.trans old.rows,new.literals.trans old.literals,fun _ used => old.names (new.names used)⟩

theorem normalize_resources (f : Formula) : Resources f (normalize f) := by
  induction f with
  | nil => exact resources_refl []
  | cons r f ih =>
    have count : (clean r).length ≤ 1 ∧ (clean r).vars.length ≤ r.length := by
      unfold clean
      split
      · simp [vars_nil]
      · refine ⟨le_rfl,?_⟩
        simpa only [vars_cons,vars_nil,List.append_nil,List.length_map] using (List.dedup_sublist r).length_le
    have names : (clean r).vars ⊆ r.map Prod.fst := by
      intro x used
      obtain ⟨q,inClean,b,lit⟩ := CNF.mem_vars.mp used
      unfold clean at inClean
      split at inClean
      · contradiction
      · obtain rfl := List.mem_singleton.mp inClean
        exact List.mem_map_of_mem (List.mem_dedup.mp lit)
    change Resources (r::f) (clean r ++ normalize f)
    constructor
    · rw [List.length_append,List.length_cons]
      have rows := ih.rows
      omega
    · rw [vars_append,vars_cons,List.length_append,List.length_append,List.length_map]
      have lits := ih.literals
      omega
    · intro x used
      rw [vars_append] at used
      rw [vars_cons]
      rcases List.mem_append.mp used with here | there
      · exact List.mem_append_left _ (names here)
      · exact List.mem_append_right _ (ih.names there)

private theorem filter_literals (f : Formula) (test : Row → Bool) :
    (CNF.vars (f.filter test)).length ≤ f.vars.length := by
  induction f with
  | nil => exact le_rfl
  | cons r f ih =>
    simp only [List.filter_cons]
    split
    · simp only [vars_cons,List.length_append,List.length_map]
      omega
    · simp only [vars_cons,List.length_append,List.length_map]
      omega

private theorem mapped_literals (s : Nat → Nat × Bool) (f : Formula) :
    (CNF.vars (f.map (fun r => r.map (SignedPropagationSubstitution.rename s)))).length = f.vars.length := by
  induction f with
  | nil => rfl
  | cons r f ih => simp only [List.map_cons,vars_cons,List.length_append,List.length_map,ih]

private theorem quotient_resources (f : Formula) : Resources f (HornPair.quotientWith f (edges f)) := by
  refine ⟨SignedPropagationSubstitution.rewrite_length _ _,?_,HornPair.quotientWith_names f _⟩
  unfold HornPair.quotientWith SignedPropagationSubstitution.rewrite
  exact (filter_literals _ _).trans (mapped_literals _ _).le

theorem prepare_resources (f : Formula) : Resources f (prepare f) := by
  unfold prepare
  split
  · exact resources_trans (quotient_resources f) (normalize_resources _)
  · rename_i no
    have nonempty : f ≠ [] := by
      rintro rfl
      exact no (consistent_of_model (a := fun _ => false) rfl)
    exact ⟨List.length_pos_iff.mpr nonempty,Nat.zero_le _,fun _ used => by simp [vars_cons,vars_nil] at used⟩

theorem rounds_resources (f : Formula) (k : Nat) : Resources f (prepare^[k] f) := by
  induction k generalizing f with
  | zero => exact resources_refl f
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact resources_trans (prepare_resources f) (ih (prepare f))

private theorem name_bits {f : Formula} {x : Nat} (used : x ∈ f.vars) : (N x).length ≤ (C f).length := by
  obtain ⟨r,inF,b,inRow⟩ := CNF.mem_vars.mp used
  exact (length_le_encPair_left N B (x,b)).trans
    ((length_le_encList_of_mem L inRow).trans (length_le_encList_of_mem R inF))

private theorem in_original_bits (f g : Formula) (known : g.vars ⊆ f.vars) :
    (C g).length ≤ g.length + (2*(4*(C f).length+5))*g.vars.length := by
  induction g with
  | nil => exact Nat.zero_le _
  | cons r rest ih =>
    have lit (l : Lit) (used : l ∈ r) : (L l).length ≤ 2*(C f).length+2 := by
      have bits := name_bits (known (CNF.mem_vars.mpr ⟨r,List.mem_cons_self,l.2,used⟩))
      simp only [length_encPair,encBool_apply,List.length_singleton]
      omega
    have row := length_encList_le L r lit
    have tail := ih (fun _ used => known (by rw [vars_cons]; exact List.mem_append_right _ used))
    change (encList R (r::rest)).length ≤ _
    rw [encList_cons,List.length_append,length_frame,vars_cons,List.length_append,List.length_map,List.length_cons]
    change 2*(R r).length+1+(C rest).length ≤ _
    have cost : 2*(2*(C f).length+2)+1 = 4*(C f).length+5 := by omega
    rw [cost] at row
    have bound : 2*(R r).length ≤ (2*(4*(C f).length+5))*r.length := by
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left 2 row
    rw [Nat.mul_add]
    omega

private def storage (f : Formula) : Nat :=
  (C f).length + (2 * (4 * (C f).length + 5)) * (C f).length

theorem resources_encoded_size {f g : Formula} (bounds : Resources f g) :
    (C g).length ≤ (C f).length + (2 * (4 * (C f).length + 5)) * (C f).length := by
  have rows := bounds.rows.trans (length_le_length_encList R f)
  have names := bounds.literals.trans (SAT.length_vars_le f)
  exact (in_original_bits f g bounds.names).trans (Nat.add_le_add rows (Nat.mul_le_mul_left _ names))

theorem rounds_storage (f : Formula) (i : Nat) : (C (prepare^[i] (normalize f))).length ≤ storage f :=
  resources_encoded_size (resources_trans (normalize_resources f) (rounds_resources (normalize f) i))

theorem close_poly : ComputableInPolyTime close C C := by
  let fuel := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have n : PolyBounded (fun (f : Formula) => (C f).length) (fun f => (C f).length) := PolyBounded.self
  have cap : PolyBounded (fun (f : Formula) => (C f).length) storage :=
    n.add (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul n).add (PolyBounded.const 5))).mul n)
  have loop := iterateWith (step := fun (_ : Formula) g => prepare g) (id' (encIn := C))
    fuel normalize_poly (prepare_poly.comp (snd C C)) cap (fun f i _ => rounds_storage f i)
  exact loop.of_enc_eq (fun f => by
    change C (prepare^[f.numVars] (normalize f)) = C (prepare^[f.distinctVars.length] (normalize f))
    rw [CNF.length_distinctVars])

def solve (f : Formula) : Option Bool :=
  (LowDegreeSolver.solveLow (close f)).orElse (fun _ => Quotient.solve f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.NAESatisfiable := by
  cases final : LowDegreeSolver.solveLow (close f) with
  | none => exact Quotient.solve_exact (by simpa [solve,final] using out)
  | some a =>
    exact (LowDegreeSolver.solve_low_exact (final.trans (by simpa [solve,final] using out))).trans (close_sat f)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b) (LowDegreeSolver.solve_low_poly.comp close_poly)
    Quotient.solve_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : LowDegreeSolver.solveLow (close f) <;> simp [solve,h])

#print axioms prepare_resources
#print axioms rounds_storage
#print axioms close_poly
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure
