import ResidualColourPaletteBoundaryGateWitnessParityScaffoldStall
import ResidualColourPaletteBoundaryGateWitnessPureWideNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessParityScaffold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Support (Scope)
open WitnessSplit (Covered)
open WitnessDefault (ChoiceRow)
open WitnessPureWide (signedScope encScope Stalled)

set_option maxRecDepth 6500
set_option maxHeartbeats 1720000

def FullAutarkyOnly (f : CNF Nat) : Prop :=
  ∀ (a : Finset Nat) (w : Nat → Bool), a ⊆ f.vars.toFinset → a.Nonempty →
    AutarkyWidth.Autarky f a w → a = f.vars.toFinset

def RigidStall (s : Scope) : Prop := Stalled s ∧ FullAutarkyOnly s.2
def RigidStallSAT : Set Scope := {s | RigidStall s ∧ Covered s.1 s.2}

def compile (f : CNF Nat) : Scope := signedScope (expanded (WitnessPureWide.validated f))
def compileThree (f : CNF Nat) : Scope := compile (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))

theorem compile_rigid_stall (f : CNF Nat) : RigidStall (compile f) :=
  ⟨⟨expanded_shape (WitnessPureWide.validated_shape f),expanded_stalls (WitnessPureWide.validated_shape f)⟩,
    fun _ _ scope present h => no_proper_autarky scope present h⟩

theorem compile_exact (f : CNF Nat) : Covered (compile f).1 (compile f).2 ↔ f ∈ EUThreeSAT :=
  (WitnessPureWide.cover_iff_sat _).trans ((expanded_exact _).trans (WitnessPureWide.validated_exact f))

theorem compile_three_rigid_stall (f : CNF Nat) : RigidStall (compileThree f) := compile_rigid_stall _

theorem compile_three_exact (f : CNF Nat) : Covered (compileThree f).1 (compileThree f).2 ↔ f ∈ ThreeSAT := by
  rw [compileThree,compile_exact,mem_EUThreeSAT_toEUThreeSAT_iff,
    mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff]

theorem no_autarky_for_compiled_no_instances {f : CNF Nat} (no : f ∉ ThreeSAT)
    {a : Finset Nat} {w : Nat → Bool} (inside : a ⊆ (compileThree f).2.vars.toFinset)
    (present : a.Nonempty) : ¬ AutarkyWidth.Autarky (compileThree f).2 a w := by
  intro h
  obtain ⟨v,hv⟩ := present
  have model := touched_autarky_is_model h ⟨v,List.mem_toFinset.mp (inside hv),hv⟩
    (WitnessPureWide.validated_shape (toEUThreeSAT (toPositiveOneInExactThreeSATThree f)))
  exact no ((compile_three_exact f).mp ((WitnessPureWide.cover_iff_sat _).mpr ⟨w,model⟩))

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev K := encPair N B
private abbrev A := encPair B (encPair B B)
private abbrev As := encList A
private abbrev V := encList N

private theorem source_poly : ComputableInPolyTime source N N :=
  binary_add' (binary_mul.comp ((const (2 : Nat)).prod id')) (const 2)

private theorem copy_poly : ComputableInPolyTime copy N N :=
  binary_add' (binary_mul.comp ((const (2 : Nat)).prod id')) (const 3)

private theorem hub_poly : ComputableInPolyTime hub B N :=
  ((id' (encIn := B)).ite (const (encOut := N) 1) (const 0)).of_enc_eq (fun _ => rfl)

private theorem gate_row_poly : ComputableInPolyTime (fun p : Key × Bits => gateRow p.1 p.2) (encPair K A) R := by
  let k := fst K A
  let bits := snd K A
  let l := (source_poly.comp k.fst').prod bits.fst'
  let m := (hub_poly.comp k.snd').prod bits.snd'.fst'
  let r := (copy_poly.comp k.fst').prod bits.snd'.snd'
  exact cons' l (cons' m (cons' r (const ([] : ChoiceRow))))

theorem gate_poly : ComputableInPolyTime gate K C :=
  mapWithInput (f := fun (k : Key) p => gateRow k p) (const (encOut := As) patterns) gate_row_poly

private theorem gates_poly : ComputableInPolyTime gates N C :=
  listAppend' (gate_poly.comp (id'.prod (const false))) (gate_poly.comp (id'.prod (const true)))

theorem expanded_poly : ComputableInPolyTime expanded C C := by
  let lit := (source_poly.comp (fst N B)).prod (snd N B)
  let core := ComputableInPolyTime.map (ComputableInPolyTime.map lit)
  let vars : ComputableInPolyTime CNF.distinctVars C V := CNF.computableInPolyTime_distinctVars N
  let keys := listAppend' vars (const [0,1])
  let extra := flatMapWithInput (f := fun (_ : CNF Nat) v => gates v) keys (gates_poly.comp (snd C N))
  exact (listAppend' core extra).of_enc_eq (fun _ => rfl)

theorem compile_poly : ComputableInPolyTime compile C encScope := by
  have validate : ComputableInPolyTime WitnessPureWide.validated C C := by
    unfold WitnessPureWide.validated
    exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite id' (const _)
  exact WitnessPureWide.signed_scope_poly.comp (expanded_poly.comp validate)

theorem compile_three_poly : ComputableInPolyTime compileThree C encScope :=
  compile_poly.comp (computableInPolyTime_toEUThreeSAT.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

theorem three_sat_reduces_rigid_stall : PolyTimeReducible C encScope ThreeSAT RigidStallSAT :=
  ⟨compileThree,compile_three_poly,fun f => ⟨fun sat => ⟨compile_three_rigid_stall f,(compile_three_exact f).mpr sat⟩,
    fun yes => (compile_three_exact f).mp yes.2⟩⟩

theorem rigid_stall_npHard : NPHard encScope RigidStallSAT :=
  ThreeSAT_npHard.trans three_sat_reduces_rigid_stall

theorem P_eq_NP_of_rigid_stall_decider (answer : Scope → Bool)
    (cost : ComputableInPolyTime answer encScope B)
    (correct : ∀ s,RigidStall s → (answer s = true ↔ Covered s.1 s.2))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨answer ∘ compileThree,cost.comp compile_three_poly,fun f =>
    ((correct (compileThree f) (compile_three_rigid_stall f)).trans (compile_three_exact f)).symm⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessParityScaffold
