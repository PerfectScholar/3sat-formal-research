import ResidualColourPaletteBoundaryGateWitnessPureWide
import ResidualColourPaletteBoundaryGateWitnessBinaryCascadeNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPureWide

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Scope)
open WitnessSplit (Covered)
open WitnessDefault (ChoiceRow)

set_option maxRecDepth 6500
set_option maxHeartbeats 1650000

abbrev encScope := encPair GuardImplicationTable.encRows encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev D := GuardImplicationTable.encRows
private abbrev K := encPair N N
private abbrev Ks := encList K
private abbrev V := encList N

private def cube : CNF Nat :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => [(0,a),(1,b),(2,c)]

private theorem cube_shape : cube.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff cube).mp (by decide +kernel)

private theorem cube_refutes : ¬ cube.Satisfiable := by
  rintro ⟨a,model⟩
  have all (p q r : Bool) : ([(0,p),(1,q),(2,r)] : ChoiceRow) ∈ cube := by
    cases p <;> cases q <;> cases r <;> decide +kernel
  have consequence := (CNF.eval_eq_true_iff ..).mp model _ (all (!a 0) (!a 1) (!a 2))
  have disagree (b : Bool) : (b == !b) = false := by cases b <;> rfl
  simp only [Clause.eval_cons,Literal.eval,Clause.eval_nil,disagree,Bool.or_false,Bool.false_eq_true] at consequence

def validated (f : CNF Nat) : CNF Nat := if EUThreeSAT.syntaxCheck f then f else cube

theorem validated_shape (f : CNF Nat) : (validated f).IsExactThreeDistinct := by
  unfold validated
  split
  · rename_i passed
    exact (EUThreeSAT.syntaxCheck_iff f).mp passed
  · exact cube_shape

theorem validated_exact (f : CNF Nat) : (validated f).Satisfiable ↔ f ∈ EUThreeSAT := by
  unfold validated
  split
  · rename_i passed
    exact ⟨fun yes => ⟨(EUThreeSAT.syntaxCheck_iff f).mp passed,yes⟩,fun yes => yes.2⟩
  · rename_i denied
    exact iff_of_false cube_refutes (fun h => denied ((EUThreeSAT.syntaxCheck_iff f).mpr h.1))

def compile (f : CNF Nat) : Scope := signedScope (padded (validated f))

def Stalled (s : Scope) : Prop :=
  s.2.IsExactThreeDistinct ∧
    WitnessCascade.tick (some s) = some s ∧
    WitnessPath.step s.2 (WitnessPath.initial s) = WitnessPath.initial s ∧
    WitnessTriple.solve s = none

def StalledSAT : Set Scope := {s | Stalled s ∧ Covered s.1 s.2}

theorem compile_stalled (f : CNF Nat) : Stalled (compile f) :=
  ⟨padded_shape (validated_shape f),padded_stalls (validated_shape f)⟩

theorem compile_exact (f : CNF Nat) : Covered (compile f).1 (compile f).2 ↔ f ∈ EUThreeSAT :=
  (cover_iff_sat (padded (validated f))).trans ((padded_exact (validated f)).trans (validated_exact f))

theorem cascade_entry_open (f : CNF Nat) : WitnessCascade.solve (compile f) = none := by
  have h := compile_stalled f
  have fixed : WitnessCascade.settle (compile f) = some (compile f) :=
    Function.iterate_fixed h.2.1 _
  rw [WitnessCascade.solve,fixed,WitnessCascade.answer,Option.elim_some,h.2.2.2]

private theorem original_poly : ComputableInPolyTime original L L :=
  (binary_add' (fst N B) (const 4)).prod (snd N B)

private theorem renamed_poly : ComputableInPolyTime renamed C C :=
  ComputableInPolyTime.map (ComputableInPolyTime.map original_poly)

private theorem row_at_poly : ComputableInPolyTime (fun q : Literal Nat × (Nat × Nat) => rowAt q.1 q.2)
    (encPair L K) R := by
  let pair := snd L K
  exact cons' (fst L K) (cons' (pair.fst'.prod (const true))
    (cons' (pair.snd'.prod (const true)) (const ([] : ChoiceRow))))

private theorem attach_poly : ComputableInPolyTime attach L C := by
  let q := fst L K
  let ij := snd L K
  let skipL := bool_not.comp (beq ij.fst' q.fst')
  let skipR := bool_not.comp (beq ij.snd' q.fst')
  let chosen := filterWithInput (test := fun (p : Literal Nat) (ij : Nat × Nat) => ij.1 != p.1 && ij.2 != p.1)
    (const (encOut := Ks) fillers) (bool_and' skipL skipR)
  exact mapWithInput (f := fun (p : Literal Nat) ij => rowAt p ij) chosen row_at_poly

private theorem attachments_poly : ComputableInPolyTime attachments N C :=
  listAppend' (attach_poly.comp (id'.prod (const false))) (attach_poly.comp (id'.prod (const true)))

theorem padding_poly : ComputableInPolyTime padding C C := by
  let vars : ComputableInPolyTime CNF.distinctVars C V := CNF.computableInPolyTime_distinctVars N
  let names := listAppend' vars (const [0,1,2,3])
  exact flatMapWithInput (f := fun (_ : CNF Nat) v => attachments v) names (attachments_poly.comp (snd C N))

theorem padded_poly : ComputableInPolyTime padded C C :=
  (listAppend' id' padding_poly).comp renamed_poly

private theorem neg_poly : ComputableInPolyTime neg L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem signed_scope_poly : ComputableInPolyTime signedScope C encScope := by
  let j := encPair R L
  let q := fst j L
  let next := snd j L
  let keep := bool_not.comp (beq q.snd' (neg_poly.comp next))
  let near := filterWithInput (test := fun (x : ChoiceRow × Literal Nat) p => x.2 != neg p) (fst R L) keep
  let rows := mapWithInput (f := fun (ls : ChoiceRow) p => (p,ls.filter fun q => p != neg q))
    (id' (encIn := R)) ((snd R L).prod near)
  let alphabet := (CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)
  exact ((rows.comp alphabet).prod id').of_enc_eq (fun _ => rfl)

theorem compile_poly : ComputableInPolyTime compile C encScope :=
  signed_scope_poly.comp (padded_poly.comp (EUThreeSAT.computableInPolyTime_syntaxCheck.ite id' (const cube)))

theorem eu_reduces_stalled : PolyTimeReducible C encScope EUThreeSAT StalledSAT :=
  ⟨compile,compile_poly,fun f => ⟨fun sat => ⟨compile_stalled f,(compile_exact f).mpr sat⟩,
    fun yes => (compile_exact f).mp yes.2⟩⟩

theorem stalled_npHard : NPHard encScope StalledSAT :=
  EUThreeSAT_npHard.trans eu_reduces_stalled

def compileThree (f : CNF Nat) : Scope :=
  compile (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))

theorem compile_three_stalled (f : CNF Nat) : Stalled (compileThree f) := compile_stalled _

theorem compile_three_exact (f : CNF Nat) : Covered (compileThree f).1 (compileThree f).2 ↔ f ∈ ThreeSAT := by
  rw [compileThree,compile_exact,mem_EUThreeSAT_toEUThreeSAT_iff,
    mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff]

theorem compile_three_poly : ComputableInPolyTime compileThree C encScope :=
  compile_poly.comp (computableInPolyTime_toEUThreeSAT.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

theorem three_sat_reduces_stalled : PolyTimeReducible C encScope ThreeSAT StalledSAT :=
  ⟨compileThree,compile_three_poly,fun f => ⟨fun sat => ⟨compile_three_stalled f,(compile_three_exact f).mpr sat⟩,
    fun yes => (compile_three_exact f).mp yes.2⟩⟩

theorem P_eq_NP_of_stalled_decider (decideScope : Scope → Bool)
    (cost : ComputableInPolyTime decideScope encScope B)
    (correct : ∀ s,Stalled s → (decideScope s = true ↔ Covered s.1 s.2))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply EUThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨decideScope ∘ compile,cost.comp compile_poly,fun f =>
    ((correct (compile f) (compile_stalled f)).trans (compile_exact f)).symm⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPureWide
