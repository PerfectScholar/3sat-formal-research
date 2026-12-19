import ResidualColourPaletteBoundaryGateWitnessBlockerBranches
import ResidualColourPaletteBoundaryGateWitnessSharedDefaultNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBranch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Support (Bank Table Scope Setup)
open WitnessSplit (Covered)
open WitnessDefault (ChoiceRow thin wide offRow offRows)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

private abbrev B := encBool
private abbrev L := encPair encNat B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev D := GuardImplicationTable.encRows
private abbrev H := encPair D C
private abbrev K := encPair D R
private abbrev P := encPair H R
private abbrev O := encOption B
private abbrev E := encList C
private abbrev Q := encPair B P
private abbrev I := encPair (encList (encPair (encPair L L) R)) C

private theorem length_ok_poly :
    ComputableInPolyTime (fun r : ChoiceRow => decide (r.length ≤ 2)) R B :=
  unary_le' (length_list L) (const 2)

private theorem fits_poly : ComputableInPolyTime WitnessBinary.fits C B :=
  allWithInput (test := fun (_ : CNF Nat) (r : ChoiceRow) => decide (r.length ≤ 2)) (id' (encIn := C))
    (length_ok_poly.comp (snd C R))

private theorem thin_poly : ComputableInPolyTime thin C C :=
  filterWithInput (test := fun (_ : CNF Nat) (r : ChoiceRow) => decide (r.length ≤ 2)) (id' (encIn := C))
    (length_ok_poly.comp (snd C R))

private theorem wide_poly : ComputableInPolyTime wide C C :=
  filterWithInput (test := fun (_ : CNF Nat) (r : ChoiceRow) => !(decide (r.length ≤ 2))) (id' (encIn := C))
    (bool_not.comp (length_ok_poly.comp (snd C R)))

private theorem alphabet_poly : ComputableInPolyTime WitnessBinary.alphabet C R :=
  (CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)

private theorem off_row_poly : ComputableInPolyTime offRow (encPair R R) R :=
  filterWithInput (test := fun (q : ChoiceRow × ChoiceRow) p => !q.1.contains p) (snd R R)
    (bool_not.comp (contains (fst (encPair R R) L).fst' (snd (encPair R R) L)))

private theorem off_rows_poly : ComputableInPolyTime offRows (encPair C R) C :=
  mapWithInput (f := fun (q : CNF Nat × ChoiceRow) r => offRow (q.2,r)) (thin_poly.comp (fst C R))
    (off_row_poly.comp ((fst (encPair C R) R).snd'.prod (snd (encPair C R) R)))

theorem blockers_poly : ComputableInPolyTime blockers (encPair H L) R := by
  let s := fst H L
  let p := snd H L
  let base := s.fst'.prod (alphabet_poly.comp (thin_poly.comp s.snd'))
  exact (WitnessDefault.blocker_poly.comp (base.prod p)).of_enc_eq (fun _ => rfl)

private theorem letters_poly : ComputableInPolyTime letters H R :=
  alphabet_poly.comp (wide_poly.comp (snd D C))

private theorem alternatives_poly : ComputableInPolyTime alternatives P R := by
  let panel := fst P L
  let lit := snd P L
  let forbidden := blockers_poly.comp (panel.fst'.prod lit)
  let different := bool_not.comp (beq forbidden panel.snd')
  exact filterWithInput (test := fun (q : Panel) p => blockers (q.1,p) != q.2)
    (letters_poly.comp (fst H R)) different

private theorem guaranteed_poly : ComputableInPolyTime guaranteed P R := by
  let panel := fst P L
  let lit := snd P L
  let forbidden := blockers_poly.comp (panel.fst'.prod lit)
  let common := (fst (encPair P L) L).fst'.snd'
  let checked := allWithInput (test := fun (q : Panel × Literal Nat) p => q.1.2.contains p)
    forbidden (contains common (snd (encPair P L) L))
  exact filterWithInput (test := fun (q : Panel) p => (blockers (q.1,p)).all q.2.contains)
    (letters_poly.comp (fst H R)) checked

theorem probe_poly : ComputableInPolyTime probe (encPair P L) B := by
  let panel := fst P L
  let lit := snd P L
  let table := panel.fst'.fst'
  let banned := listAppend' panel.snd' (blockers_poly.comp (panel.fst'.prod lit))
  let board := off_rows_poly.comp (panel.fst'.snd'.prod banned)
  exact bool_and' (Support.allowed_pair_poly.comp (table.prod (lit.prod lit)))
    (WitnessDefault.binary_poly.comp (table.prod board))

theorem possible_poly : ComputableInPolyTime possible P R :=
  filterWithInput (test := fun (q : Panel) p => probe (q,p)) (letters_poly.comp (fst H R)) probe_poly

private theorem restrict_row_poly : ComputableInPolyTime restrictRow (encPair R R) R :=
  filterWithInput (test := fun (q : ChoiceRow × ChoiceRow) p => q.2.contains p) (fst R R)
    (contains ((fst (encPair R R) L).snd') (snd (encPair R R) L))

private theorem restrict_rows_poly : ComputableInPolyTime restrictRows (encPair C R) C :=
  mapWithInput (f := fun (q : CNF Nat × ChoiceRow) r => restrictRow (r,q.2)) (wide_poly.comp (fst C R))
    (restrict_row_poly.comp ((snd (encPair C R) R).prod (fst (encPair C R) R).snd'))

private theorem active_rows_poly : ComputableInPolyTime activeRows P C := by
  let rows := (fst H R).snd'
  exact listAppend' (thin_poly.comp rows) (restrict_rows_poly.comp (rows.prod alternatives_poly))

private theorem base_poly : ComputableInPolyTime (fun q : Panel => offRows (q.1.2,q.2)) P C :=
  off_rows_poly.comp ((fst H R).snd'.prod (snd H R))

private theorem safe_rows_poly : ComputableInPolyTime safeRows P C :=
  listAppend' base_poly (restrict_rows_poly.comp ((fst H R).snd'.prod guaranteed_poly))

theorem pruned_rows_poly : ComputableInPolyTime prunedRows P C :=
  listAppend' base_poly (restrict_rows_poly.comp ((fst H R).snd'.prod possible_poly))

theorem answers_poly : ComputableInPolyTime answers P O := by
  let table := (fst H R).fst'
  let fitsOn := fits_poly.comp active_rows_poly
  let yesOn := WitnessDefault.binary_poly.comp (table.prod active_rows_poly)
  let noBase := bool_not.comp (WitnessDefault.binary_poly.comp (table.prod base_poly))
  let checkSafe := bool_and' (fits_poly.comp (snd D C)) WitnessDefault.binary_poly
  let yesSafe := checkSafe.comp (table.prod safe_rows_poly)
  let yesResidual := (optionSome B).comp WitnessDefault.binary_poly
  let checkResidual := (fits_poly.comp (snd D C)).ite yesResidual (const none)
  let unknown : ComputableInPolyTime (fun _ : Panel => none) P O := const none
  let yes : ComputableInPolyTime (fun _ : Panel => some true) P O := const (some true)
  let no : ComputableInPolyTime (fun _ : Panel => some false) P O := const (some false)
  let residual := checkResidual.comp (table.prod pruned_rows_poly)
  let tryOff := noBase.ite no (yesSafe.ite yes residual)
  exact (fitsOn.ite (yesOn.ite yes tryOff) unknown).of_enc_eq (fun _ => rfl)

private theorem roots_poly : ComputableInPolyTime roots H C := by
  let first := listHeadDWithInput (wide_poly.comp (snd D C)) (const (encOut := R) [])
  let collect := mapWithInput (f := fun (s : Scope) p => blockers (s,p)) first blockers_poly
  exact (CanonicalResidual.AutarkyProfile.dedup_poly R).comp collect

theorem solve_poly : ComputableInPolyTime solve H O := by
  let fits := fits_poly.comp (snd D C)
  let yes := (optionSome B).comp WitnessDefault.binary_poly
  let scan := findSome_poly (offer := fun (s : Scope) b => answers (s,b)) roots_poly answers_poly
  exact (fits.ite yes scan).of_enc_eq (fun _ => rfl)

def direct (s : Scope) : Option Bool :=
  WitnessSeparator.meetAnswers ((WitnessSplit.components s).map fun g => solve (s.1,g))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else direct (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessDefault.runBank b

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
  | none => exact WitnessDefault.run_bank_exact (by simpa [runBank,h] using hit)
  | some v =>
    have same : v = r := by simpa [runBank,h] using hit
    exact same ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (hit : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,found⟩ := Option.bind_eq_some_iff.mp hit
  exact (run_bank_exact found).trans (Leaves.compile_exact hs)

attribute [local irreducible] solve WitnessSplit.components

theorem direct_poly : ComputableInPolyTime direct H O := by
  let replies := mapWithInput (f := fun (s : Scope) g => solve (s.1,g)) WitnessSplit.components_poly
    (solve_poly.comp ((fst H C).fst'.prod (snd H C)))
  exact (WitnessSeparator.meet_answers_poly.comp replies).of_enc_eq (fun _ => rfl)

attribute [local irreducible] direct WitnessSplit.trim

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  let scope := (snd B P).fst'
  let staged := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  exact ((fst B P).ite (const (some false)) (direct_poly.comp staged)).of_enc_eq (fun _ => rfl)

theorem run_bank_poly : ComputableInPolyTime runBank E O := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  let keep := (optionSome B).comp (snd E B)
  refine (optionElimWithInput (body := fun (_ : Bank) b => some b) main WitnessDefault.run_bank_poly keep).of_enc_eq ?_
  intro b
  unfold runBank
  simp only [Function.comp_def]
  cases attempt (WitnessSplit.prepare b.flatten) <;> rfl

theorem run_poly : ComputableInPolyTime run I O := by
  have lift (runner : Bank → Option Bool) (certificate : ComputableInPolyTime runner E O) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind runner) I O := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => runner b)
      Leaves.compile_poly (const (encOut := O) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBranch
