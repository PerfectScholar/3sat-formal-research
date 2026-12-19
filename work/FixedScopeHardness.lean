import PaddedScopeFixed

/-! Reduce arbitrary 3-SAT to a common fixed point under the native binary encoding. -/
namespace ScopePadding

open Cslib Cslib.Complexity Cslib.Logic.PL DistinctSupports SupportBlindReduction Turing.MultiTapeTM
open ComputableInPolyTime

@[fun_prop]
theorem renamed_poly (cap : Nat) : ComputableInPolyTime (renamed cap) encNat encNat := by
  unfold renamed
  fun_prop

private abbrev encCl := encList (encPair encNat encBool)

private theorem spokes_poly (cap : Nat) : ComputableInPolyTime (spokes cap) encNat encCNF := by
  change ComputableInPolyTime _ encNat (encList encCl)
  unfold spokes
  apply mapConst
  intro i _
  unfold triple
  fun_prop

theorem pad_poly (cap : Nat) : ComputableInPolyTime (pad cap) encCNF encCNF := by
  have vars : ComputableInPolyTime (CNF.distinctVars (V := Nat)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  have copyInput : ComputableInPolyTime (CNF.relabel (renamed cap)) encCNF encCNF :=
    CNF.computableInPolyTime_relabel (renamed_poly cap)
  have rows : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.flatMap (spokes cap))
      encCNF encCNF := by
    have hp : ComputableInPolyTime (spokes cap) encNat (encList encCl) := spokes_poly cap
    have joined := (flatten encCl).comp ((ComputableInPolyTime.map hp).comp vars)
    change ComputableInPolyTime _ encCNF (encList encCl)
    simpa only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using joined
  exact listAppend' (listAppend' copyInput rows) (const _)

/-- These are the exact preprocessor fixed points, together with their known ternary shape. -/
def JointFixed (cap : Nat) (f : CNF Nat) : Prop :=
  DistinctThree f ∧
  AnchorCoreReduction.step cap f = f ∧
  GuardedCoreProjection.step cap f = f ∧
  (MixedAffineProjection.transform (finiteView f)).constraints = ⟨[], finiteView f⟩

def JointFixedSAT (cap : Nat) : Set (CNF Nat) :=
  {f | JointFixed cap f ∧ f.Satisfiable}

def reduce (cap : Nat) : CNF Nat → CNF Nat := pad cap ∘ reduceThreeSAT

theorem reduce_fixed (cap : Nat) (f : CNF Nat) : JointFixed cap (reduce cap f) := by
  have h := reduceThreeSAT_shape f
  exact ⟨pad_shape _ _ h, anchored_fixed _ _, degree_fixed _ _ h, affine_fixed _ _ h⟩

theorem reduce_correct (cap : Nat) (f : CNF Nat) :
    (reduce cap f).Satisfiable ↔ f ∈ ThreeSAT := by
  change (pad cap (reduceThreeSAT f)).Satisfiable ↔ f ∈ ThreeSAT
  rw [pad_sat, reduceThreeSAT_correct]
  exact (and_iff_right (reduceThreeSAT_shape f)).symm

theorem reduce_poly (cap : Nat) : ComputableInPolyTime (reduce cap) encCNF encCNF :=
  (pad_poly cap).comp reduceThreeSAT_poly

theorem fixed_npHard (cap : Nat) : NPHard encCNF (JointFixedSAT cap) := by
  have manyOne : PolyTimeReducible encCNF encCNF ThreeSAT (JointFixedSAT cap) := by
    refine ⟨reduce cap, reduce_poly cap, ?_⟩
    intro f
    exact ⟨fun ok => ⟨reduce_fixed cap f, (reduce_correct cap f).mpr ok⟩,
      fun ok => (reduce_correct cap f).mp ok.2⟩
  exact ThreeSAT_npHard.trans manyOne

abbrev FixedInput (cap : Nat) := {f : CNF Nat // JointFixed cap f}

def encFixed (cap : Nat) : FixedInput cap ↪ List Bool :=
  (Function.Embedding.subtype (JointFixed cap)).trans encCNF

/-- Time and correctness are both required only on the common fixed-point promise. -/
theorem P_eq_NP_of_fixed_solver (cap : Nat) (solver : FixedInput cap → Bool)
    (runtime : ComputableInPolyTime solver (encFixed cap) encBool)
    (correct : ∀ x, solver x = true ↔ x.val.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let toFixed (f : CNF Nat) : FixedInput cap := ⟨reduce cap f, reduce_fixed cap f⟩
  have encodedTime : ComputableInPolyTime toFixed encCNF (encFixed cap) :=
    (reduce_poly cap).of_enc_eq (fun _ => rfl)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ toFixed)
    (runtime.comp encodedTime) _ enc
  intro f
  exact (correct (toFixed f)).trans (reduce_correct cap f)

private def smallContradiction : CNF Nat := [[(2 ^ 128, true)], [(2 ^ 128, false)]]
#guard nativeShapeCheck (reduce 1 smallContradiction)
#guard (AnchorCoreReduction.step 1 (reduce 1 smallContradiction)).length =
    (reduce 1 smallContradiction).length
#guard (GuardedCoreProjection.step 1 (reduce 1 smallContradiction)).length =
    (reduce 1 smallContradiction).length

end ScopePadding

#print axioms ScopePadding.pad_poly
#print axioms ScopePadding.reduce_fixed
#print axioms ScopePadding.fixed_npHard
#print axioms ScopePadding.P_eq_NP_of_fixed_solver
