import ResidualColourPaletteBoundaryGateWitnessSharedDefault
import ResidualColourPaletteBoundaryGateWitnessTripleNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessDefault

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Support (Bank Table Scope Setup)
open WitnessSplit (Covered)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

private abbrev B := encBool
private abbrev L := encPair encNat B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev D := GuardImplicationTable.encRows
private abbrev H := encPair D C
private abbrev K := encPair D R
private abbrev J := encPair R L
private abbrev Js := encList J
private abbrev W := encPair (encPair K C) R
private abbrev P := encPair R Js
private abbrev O := encOption B
private abbrev E := encList C
private abbrev S := encPair H R
private abbrev Q := encPair B S
private abbrev I := encPair (encList (encPair (encPair L L) R)) C

private theorem length_ok_poly : ComputableInPolyTime (fun r : ChoiceRow => decide (r.length ≤ 2)) R B :=
  unary_le' (length_list L) (const 2)

private theorem thin_poly : ComputableInPolyTime thin C C :=
  filterWithInput (test := fun (_ : CNF Nat) (r : ChoiceRow) => decide (r.length ≤ 2)) (id' (encIn := C))
    (length_ok_poly.comp (snd C R))

private theorem wide_poly : ComputableInPolyTime wide C C :=
  filterWithInput (test := fun (_ : CNF Nat) (r : ChoiceRow) => !(decide (r.length ≤ 2))) (id' (encIn := C))
    (bool_not.comp (length_ok_poly.comp (snd C R)))

private theorem alphabet_poly : ComputableInPolyTime WitnessBinary.alphabet C R :=
  (CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)

theorem blocker_poly : ComputableInPolyTime blocker (encPair K L) R := by
  let base := (fst (encPair K L) L).fst'
  let p := (fst (encPair K L) L).snd'
  let q := snd (encPair K L) L
  exact filterWithInput (test := fun (a : Base × Literal Nat) x => !WitnessSeparator.compatibleWith ((a.1.1,a.2),x))
    (fst K L).snd' (bool_not.comp (WitnessSeparator.compatible_with_poly.comp ((base.fst'.prod p).prod q)))

private theorem choose_poly : ComputableInPolyTime choose (encPair (encPair K R) R) L := by
  let q := fst (encPair (encPair K R) R) L
  let l := snd (encPair (encPair K R) R) L
  let yes := beq (blocker_poly.comp (q.fst'.fst'.prod l)) q.fst'.snd'
  let picked := findWithInput (test := fun (z : (Base × ChoiceRow) × ChoiceRow) p =>
    blocker (z.1.1,p) == z.1.2) (snd (encPair K R) R) yes
  exact optionGetDWithInput picked (const (0,false))

private theorem picks_poly : ComputableInPolyTime picks W Js := by
  let w := fst W R
  let r := snd W R
  let selected := choose_poly.comp ((w.fst'.fst'.prod w.snd').prod r)
  exact mapWithInput (f := fun (q : Work) row => (row,choose ((q.1.1,q.2),row))) (fst (encPair K C) R).snd'
    (r.prod selected)

private theorem residual_poly : ComputableInPolyTime residual J R :=
  filterWithInput (test := fun (e : Entry) p => p != e.2) (fst R L)
    (bool_not.comp (beq (snd J L) (fst J L).snd'))

private theorem valid_poly : ComputableInPolyTime valid (encPair (encPair K R) J) B := by
  let head := fst (encPair K R) J
  let e := snd (encPair K R) J
  let belongs := contains e.fst' e.snd'
  let equal := beq (blocker_poly.comp (head.fst'.prod e.snd')) head.snd'
  let small := length_ok_poly.comp (residual_poly.comp e)
  exact (bool_and' (bool_and' belongs equal) small).of_enc_eq (fun _ => rfl)

private theorem checked_poly : ComputableInPolyTime checked (encPair (encPair K R) Js) B := by
  let each := allWithInput (test := fun (q : (Base × ChoiceRow) × List Entry) e => valid (q.1,e))
    (snd (encPair K R) Js) (valid_poly.comp ((fst (encPair (encPair K R) Js) J).fst'.prod
      (snd (encPair (encPair K R) Js) J)))
  let table := (fst (encPair K R) Js).fst'.fst'
  let selected := (ComputableInPolyTime.map (snd R L)).comp (snd (encPair K R) Js)
  exact bool_and' each (Witness.clique_poly.comp (table.prod selected))

private theorem trial_poly : ComputableInPolyTime trial W (encOption P) := by
  let common := snd (encPair K C) R
  let base := (fst (encPair K C) R).fst'
  let permit := checked_poly.comp ((base.prod common).prod picks_poly)
  let yes := (optionSome P).comp (common.prod picks_poly)
  exact (permit.ite yes (const none)).of_enc_eq (fun _ => rfl)

theorem discover_poly : ComputableInPolyTime discover H (encOption P) := by
  let rows := snd D C
  let base := (fst D C).prod (alphabet_poly.comp (thin_poly.comp rows))
  let rest := wide_poly.comp rows
  let seed := listHeadDWithInput rest (const (encOut := R) [])
  let q := fst H L
  let p := snd H L
  let block := blocker_poly.comp ((base.comp q).prod p)
  let offer := trial_poly.comp (((base.prod rest).comp q).prod block)
  exact findSome_poly (offer := fun (s : Scope) p =>
    trial (((s.1,WitnessBinary.alphabet (thin s.2)),wide s.2),
      blocker ((s.1,WitnessBinary.alphabet (thin s.2)),p))) seed offer

private theorem off_row_poly : ComputableInPolyTime offRow (encPair R R) R :=
  filterWithInput (test := fun (q : ChoiceRow × ChoiceRow) p => !q.1.contains p) (snd R R)
    (bool_not.comp (contains (fst (encPair R R) L).fst' (snd (encPair R R) L)))

private theorem off_rows_poly : ComputableInPolyTime offRows (encPair C R) C :=
  mapWithInput (f := fun (q : CNF Nat × ChoiceRow) r => offRow (q.2,r)) (thin_poly.comp (fst C R))
    (off_row_poly.comp ((fst (encPair C R) R).snd'.prod (snd (encPair C R) R)))

private theorem on_rows_poly : ComputableInPolyTime onRows (encPair C Js) C :=
  listAppend' (thin_poly.comp (fst C Js)) ((ComputableInPolyTime.map residual_poly).comp (snd C Js))

theorem binary_poly : ComputableInPolyTime binary H B :=
  bool_not.comp (GuardImplicationTable.build_poly.comp WitnessBinary.formula_poly).fst'

theorem resolve_poly : ComputableInPolyTime resolve (encPair H P) B := by
  let s := fst H P
  let plan := snd H P
  let off := binary_poly.comp (s.fst'.prod (off_rows_poly.comp (s.snd'.prod plan.fst')))
  let on := binary_poly.comp (s.fst'.prod (on_rows_poly.comp (s.snd'.prod plan.snd')))
  exact bool_or' off on

theorem solve_poly : ComputableInPolyTime solve H O := by
  let fits := allWithInput (test := fun (_ : Scope) r => decide (r.length ≤ 2)) (snd D C)
    (length_ok_poly.comp (snd H R))
  let yes := (optionSome B).comp binary_poly
  let both := optionMapWithInput (f := fun s plan => resolve (s,plan)) discover_poly resolve_poly
  exact (fits.ite yes both).of_enc_eq (fun _ => rfl)

def direct (s : Scope) : Option Bool :=
  WitnessSeparator.meetAnswers ((WitnessSplit.components s).map fun g => solve (s.1,g))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else direct (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessTriple.runBank b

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
  | none => exact WitnessTriple.run_bank_exact (by simpa [runBank,h] using hit)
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
  let scope := (snd B S).fst'
  let staged := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  exact ((fst B S).ite (const (some false)) (direct_poly.comp staged)).of_enc_eq (fun _ => rfl)

theorem run_bank_poly : ComputableInPolyTime runBank E O := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  let keep := (optionSome B).comp (snd E B)
  refine (optionElimWithInput (body := fun (_ : Bank) b => some b) main WitnessTriple.run_bank_poly keep).of_enc_eq ?_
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

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessDefault
