import ResidualColourPaletteBoundaryGateWitnessBinaryProjection
import ResidualColourPaletteBoundaryGateWitnessBlockerBranchesNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open GuardImplicationTable (Oracle)
open Support (Bank Table Scope Setup)
open WitnessSplit (Covered)
open WitnessDefault (ChoiceRow thin wide)

set_option maxRecDepth 6500
set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev D := GuardImplicationTable.encRows
private abbrev O := GuardImplicationTable.encOracle
private abbrev H := encPair D C
private abbrev X := encPair (encPair D O) D
private abbrev PairCode := encPair L L
private abbrev J := encPair X PairCode
private abbrev Z := encPair O (encPair R R)
private abbrev V := encPair X C
private abbrev Answer := encOption B
private abbrev E := encList C
private abbrev S := encPair H R
private abbrev Q := encPair B S
private abbrev I := encPair (encList (encPair (encPair L L) R)) C

private theorem check_width_poly : ComputableInPolyTime (fun r : ChoiceRow => decide (r.length ≤ 2)) R B :=
  unary_le' (length_list L) (const 2)

private theorem thin_poly : ComputableInPolyTime thin C C :=
  filterWithInput (test := fun (_ : CNF Nat) (r : ChoiceRow) => decide (r.length ≤ 2)) (id' (encIn := C))
    (check_width_poly.comp (snd C R))

private theorem wide_poly : ComputableInPolyTime wide C C :=
  filterWithInput (test := fun (_ : CNF Nat) (r : ChoiceRow) => !(decide (r.length ≤ 2))) (id' (encIn := C))
    (bool_not.comp (check_width_poly.comp (snd C R)))

private theorem ban_poly : ComputableInPolyTime ban L L := by
  let doubled := binary_mul.comp ((const (2 : Nat)).prod (fst N B))
  let bit : ComputableInPolyTime (fun p : Literal Nat => if p.2 then 1 else 0) L N :=
    ((snd N B).ite (const (encOut := N) 1) (const 0)).of_enc_eq (fun ⟨_,b⟩ => by cases b <;> rfl)
  exact ((binary_add' doubled bit).prod (const false)).of_enc_eq (fun _ => rfl)

private theorem profile_poly : ComputableInPolyTime units (encPair H L) R :=
  (ComputableInPolyTime.map ban_poly).comp WitnessBranch.blockers_poly

private theorem letters_poly : ComputableInPolyTime WitnessBranch.letters H R :=
  ((CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)).comp (wide_poly.comp (snd D C))

theorem catalog_poly : ComputableInPolyTime catalog H D := by
  let p := snd H L
  exact mapWithInput (f := fun (s : Scope) p => (p,units (s,p))) letters_poly (p.prod profile_poly)

private theorem base_poly : ComputableInPolyTime base H C :=
  WitnessBinary.formula_poly.comp ((fst D C).prod (thin_poly.comp (snd D C)))

theorem stage_poly : ComputableInPolyTime stage H X :=
  ((fst D C).prod (GuardImplicationTable.build_poly.comp base_poly)).prod catalog_poly

private theorem viable_poly : ComputableInPolyTime viable (encPair X L) B := by
  let batch := fst X L
  let p := snd X L
  let marks := GuardImplicationTable.read_poly.comp (batch.snd'.prod p)
  let kept := bool_not.comp (UnitConsequences.rejects_poly.comp (batch.fst'.snd'.prod marks))
  exact bool_and' (Support.allowed_pair_poly.comp (batch.fst'.fst'.prod (p.prod p))) kept

theorem live_poly : ComputableInPolyTime live X R :=
  filterWithInput (test := fun (q : Batch) p => viable (q,p))
    ((ComputableInPolyTime.map (fst L R)).comp (snd (encPair D O) D)) viable_poly

private theorem supports_units_poly : ComputableInPolyTime Support.compatible (encPair O PairCode) B := by
  let pair := snd O PairCode
  let list := cons' pair.fst' (cons' pair.snd' (const ([] : ChoiceRow)))
  exact (bool_not.comp (UnitConsequences.rejects_poly.comp ((fst O PairCode).prod list))).of_enc_eq (fun _ => rfl)

theorem crosses_poly : ComputableInPolyTime crosses Z B := by
  let side := fst Z L
  let outer := snd Z L
  let job := fst (encPair Z L) L
  let inner := snd (encPair Z L) L
  let test := supports_units_poly.comp (job.fst'.fst'.prod (job.snd'.prod inner))
  let each := allWithInput (test := fun (q : (Oracle × ChoiceRow × ChoiceRow) × Literal Nat) r =>
    Support.compatible (q.1.1,(q.2,r))) side.snd'.snd' test
  exact allWithInput (test := fun (q : Oracle × ChoiceRow × ChoiceRow) p =>
    q.2.2.all fun r => Support.compatible (q.1,(p,r))) (snd O (encPair R R)).fst' each

theorem compatible_poly : ComputableInPolyTime compatible J B := by
  let batch := fst X PairCode
  let pair := snd X PairCode
  let readL := GuardImplicationTable.read_poly.comp (batch.snd'.prod pair.fst')
  let readR := GuardImplicationTable.read_poly.comp (batch.snd'.prod pair.snd')
  let sync := crosses_poly.comp (batch.fst'.snd'.prod (readL.prod readR))
  exact bool_and' (WitnessSeparator.compatible_with_poly.comp
    ((batch.fst'.fst'.prod pair.fst').prod pair.snd')) sync

theorem matrix_poly : ComputableInPolyTime matrix X D := by
  let W := encPair X R
  let request := fst (encPair W L) L
  let target := snd (encPair W L) L
  let test := compatible_poly.comp (request.fst'.fst'.prod (request.snd'.prod target))
  let neighbors := filterWithInput (test := fun (q : (Batch × ChoiceRow) × Literal Nat) l =>
    compatible (q.1.1,(q.2,l))) (fst W L).snd' test
  let rows := mapWithInput (f := fun (q : Batch × ChoiceRow) p =>
    (p,q.2.filter fun l => compatible (q.1,(p,l)))) (snd X R) ((snd W L).prod neighbors)
  exact (rows.comp (id'.prod live_poly)).of_enc_eq (fun _ => rfl)

private theorem decide_projection_poly : ComputableInPolyTime decideProjection V Answer := by
  let build := fst X C
  let dead := build.fst'.snd'.fst'
  let solver := WitnessTriple.solve_poly.comp ((matrix_poly.comp build).prod (snd X C))
  exact (dead.ite (const (some false)) solver).of_enc_eq (fun _ => rfl)

theorem solve_poly : ComputableInPolyTime solve H Answer :=
  (decide_projection_poly.comp (stage_poly.prod (wide_poly.comp (snd D C)))).of_enc_eq (fun _ => rfl)

def direct (s : Scope) : Option Bool :=
  WitnessSeparator.meetAnswers ((WitnessSplit.components s).map fun g => solve (s.1,g))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else direct (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessBranch.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

theorem direct_exact {s : Scope} {b : Bool} (hit : direct s = some b) :
    b = true ↔ ∀ g ∈ WitnessSplit.components s,Covered s.1 g := by
  unfold direct at hit
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    intro each
    obtain ⟨g,hg,bad⟩ := List.mem_map.mp (WitnessSeparator.meet_false hit)
    exact Bool.noConfusion ((solve_exact bad).mpr (each g hg))
  · exact ⟨fun _ g hg => (solve_exact
      (WitnessSeparator.meet_true hit _ (List.mem_map_of_mem hg))).mp rfl,fun _ => rfl⟩

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  unfold attempt at hit
  split at hit
  · rename_i no
    cases hit
    exact ⟨Bool.noConfusion,fun yes => ((WitnessSeparator.board_flag f).mp no)
      ((WitnessSplit.decomposition_exact f).mp yes).1 |>.elim⟩
  · rename_i live
    have sat : (Cones.board f).Satisfiable :=
      not_not.mp (fun no => live ((WitnessSeparator.board_flag f).mpr no))
    exact (direct_exact hit).trans ⟨fun each => (WitnessSplit.decomposition_exact f).mpr ⟨sat,each⟩,
      fun yes => ((WitnessSplit.decomposition_exact f).mp yes).2⟩

theorem run_bank_exact {b : Bank} {r : Bool} (hit : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases h : attempt (WitnessSplit.prepare b.flatten) with
  | none => exact WitnessBranch.run_bank_exact (by simpa [runBank,h] using hit)
  | some v =>
    have same : v = r := by simpa [runBank,h] using hit
    exact same ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (hit : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,found⟩ := Option.bind_eq_some_iff.mp hit
  exact (run_bank_exact found).trans (Leaves.compile_exact hs)

attribute [local irreducible] solve WitnessSplit.components

theorem direct_poly : ComputableInPolyTime direct H Answer := by
  let replies := mapWithInput (f := fun (s : Scope) g => solve (s.1,g)) WitnessSplit.components_poly
    (solve_poly.comp ((fst H C).fst'.prod (snd H C)))
  exact (WitnessSeparator.meet_answers_poly.comp replies).of_enc_eq (fun _ => rfl)

attribute [local irreducible] direct WitnessSplit.trim

theorem attempt_poly : ComputableInPolyTime attempt Q Answer := by
  let scope := (snd B S).fst'
  let staged := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  exact ((fst B S).ite (const (some false)) (direct_poly.comp staged)).of_enc_eq (fun _ => rfl)

theorem run_bank_poly : ComputableInPolyTime runBank E Answer := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  let keep := (optionSome B).comp (snd E B)
  refine (optionElimWithInput (body := fun (_ : Bank) b => some b) main WitnessBranch.run_bank_poly keep).of_enc_eq ?_
  intro b
  unfold runBank
  simp only [Function.comp_def]
  cases attempt (WitnessSplit.prepare b.flatten) <;> rfl

theorem run_poly : ComputableInPolyTime run I Answer := by
  have lift (runner : Bank → Option Bool) (certificate : ComputableInPolyTime runner E Answer) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind runner) I Answer := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => runner b)
      Leaves.compile_poly (const (encOut := Answer) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessProjection
