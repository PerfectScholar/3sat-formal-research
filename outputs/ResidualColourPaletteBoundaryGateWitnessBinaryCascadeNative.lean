import ResidualColourPaletteBoundaryGateWitnessBinaryCascade
import ResidualColourPaletteBoundaryGateWitnessBinaryProjectionNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessCascade

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Bank Table Scope Setup)
open WitnessSplit (Covered)
open WitnessDefault (ChoiceRow thin wide)
open WitnessProjection (stage matrix)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

private abbrev B := encBool
private abbrev L := encPair encNat B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev D := GuardImplicationTable.encRows
private abbrev H := encPair D C
private abbrev F := encOption H
private abbrev J := encPair L R
private abbrev X := encPair (encPair D GuardImplicationTable.encOracle) D
private abbrev A := encOption B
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

private theorem compact_row_poly : ComputableInPolyTime compactRow (encPair D R) R := by
  let p := snd (encPair D R) L
  let keep := Support.allowed_pair_poly.comp ((fst (encPair D R) L).fst'.prod (p.prod p))
  let filter := filterWithInput (test := fun (q : Table × ChoiceRow) p => Support.allowedPair q.1 p p)
    (snd D R) keep
  exact (CanonicalResidual.AutarkyProfile.dedup_poly L).comp filter

theorem compact_poly : ComputableInPolyTime compact H H := by
  let updates := mapWithInput (f := fun (q : Scope) r => compactRow (q.1,r)) (snd D C)
    (compact_row_poly.comp ((fst H R).fst'.prod (snd H R)))
  exact (fst D C).prod updates

private theorem restrict_entry_poly : ComputableInPolyTime restrictEntry (encPair D J) J := by
  let item := snd D J
  let job := fst (encPair D J) L
  let p := snd (encPair D J) L
  let keep := Support.allowed_pair_poly.comp (job.fst'.prod (job.snd'.fst'.prod p))
  let allowed := filterWithInput (test := fun (q : Table × (Literal Nat × ChoiceRow)) p =>
    Support.allowedPair q.1 q.2.1 p) item.snd' keep
  exact item.fst'.prod allowed

theorem restrict_table_poly : ComputableInPolyTime restrictTable (encPair D D) D :=
  mapWithInput (f := fun (q : Table × Table) r => restrictEntry (q.2,r)) (fst D D)
    (restrict_entry_poly.comp ((fst (encPair D D) J).snd'.prod (snd (encPair D D) J)))

attribute [local irreducible] compact WitnessProjection.matrix

theorem reduce_poly : ComputableInPolyTime reduce H F := by
  let short := (listIsEmpty' R).comp (thin_poly.comp (snd D C))
  let ok := optionSome H
  let original := fst H X
  let frame := snd H X
  let denied := frame.fst'.snd'.fst'
  let table := restrict_table_poly.comp (original.fst'.prod (WitnessProjection.matrix_poly.comp frame))
  let remaining := wide_poly.comp original.snd'
  let accepted := ok.comp (table.prod remaining)
  let runProjection := (denied.ite (const none) accepted).comp (id'.prod WitnessProjection.stage_poly)
  exact ((short.ite ok runProjection).comp compact_poly).of_enc_eq (fun _ => rfl)

theorem tick_poly : ComputableInPolyTime tick F F := by
  have machine := optionElimWithInput (body := fun (_ : State) s => reduce s)
    (id' (encIn := F)) (const (encOut := F) none) (reduce_poly.comp (snd F H))
  exact machine.of_enc_eq (fun q => by cases q <;> rfl)

private theorem row_size (q : Table × ChoiceRow) :
    (R (compactRow q)).length ≤ (R q.2).length :=
  length_encList_sublist L (compact_row_sublist q)

private theorem compact_size (s : Scope) :
    (C (compact s).2).length ≤ (C s.2).length := by
  unfold compact
  exact length_encList_map_le R R (fun r _ => row_size (s.1,r))

theorem restrict_table_size (q : Table × Table) :
    (D (restrictTable q)).length ≤ (D q.1).length := by
  apply length_encList_map_le J J
  intro r _
  have keeps : (R (restrictEntry (q.2,r)).2).length ≤ (R r.2).length :=
    length_encList_sublist L List.filter_sublist
  simp only [J,restrictEntry,length_encPair] at keeps ⊢
  omega

theorem tick_size (s : State) : (F (tick s)).length ≤ (F s).length := by
  cases s with
  | none => rfl
  | some input =>
    let t := compact input
    have bound := compact_size input
    change (C t.2).length ≤ (C input.2).length at bound
    have same : t.1 = input.1 := by unfold t compact; rfl
    change (F (reduce input)).length ≤ (F (some input)).length
    by_cases empty : (thin t.2).isEmpty = true
    · have out : reduce input = some t := by rw [reduce_eq,ite_eq_left empty]
      rw [out]
      simp only [F,encOption_some,List.length_cons,H,length_encPair,same]
      omega
    · by_cases bad : (GuardImplicationTable.build (WitnessProjection.base t)).1 = true
      · have out : reduce input = none := by rw [reduce_eq,ite_eq_right empty,ite_eq_left bad]
        rw [out]
        simp [F,encOption_none,encOption_some]
      · have out : reduce input = some (restrictTable (t.1,matrix (stage t)),wide t.2) := by
          rw [reduce_eq,ite_eq_right empty,ite_eq_right bad]
        have tail : (C (wide t.2)).length ≤ (C input.2).length :=
          (length_encList_sublist R (List.filter_sublist : (wide t.2).Sublist t.2)).trans bound
        have head : (D (restrictTable (t.1,matrix (stage t)))).length ≤ (D input.1).length :=
          (restrict_table_size _).trans (by rw [same])
        rw [out]
        simp only [F,encOption_some,List.length_cons,H,length_encPair]
        omega

theorem settle_poly : ComputableInPolyTime settle H F := by
  let init := optionSome H
  let fuel := unary_add' ((length_list R).comp (snd D C)) (const 1)
  exact (iterate_spec (step := tick) fuel init tick_poly
    (fun x _ st => (F st).length ≤ (F (some x)).length)
    (fun _ => le_rfl) (fun _ _ st _ bounded => (tick_size st).trans bounded)
    init.polyBounded_length (fun _ _ _ _ bounded => bounded)).1

theorem solve_poly : ComputableInPolyTime solve H A := by
  have machine := optionElimWithInput (body := fun (_ : Scope) s => WitnessTriple.solve s)
    settle_poly (const (encOut := A) (some false)) (WitnessTriple.solve_poly.comp (snd H H))
  exact machine.of_enc_eq (fun s => by unfold solve answer; cases settle s <;> rfl)

def direct (s : Scope) : Option Bool :=
  WitnessSeparator.meetAnswers ((WitnessSplit.components s).map fun g => solve (s.1,g))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else direct (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessProjection.runBank b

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
  | none => exact WitnessProjection.run_bank_exact (by simpa [runBank,h] using hit)
  | some v =>
    have same : v = r := by simpa [runBank,h] using hit
    exact same ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (hit : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,found⟩ := Option.bind_eq_some_iff.mp hit
  exact (run_bank_exact found).trans (Leaves.compile_exact hs)

attribute [local irreducible] solve WitnessSplit.components

theorem direct_poly : ComputableInPolyTime direct H A := by
  let replies := mapWithInput (f := fun (s : Scope) g => solve (s.1,g)) WitnessSplit.components_poly
    (solve_poly.comp ((fst H C).fst'.prod (snd H C)))
  exact (WitnessSeparator.meet_answers_poly.comp replies).of_enc_eq (fun _ => rfl)

attribute [local irreducible] direct WitnessSplit.trim

theorem attempt_poly : ComputableInPolyTime attempt Q A := by
  let scope := (snd B S).fst'
  let staged := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  exact ((fst B S).ite (const (some false)) (direct_poly.comp staged)).of_enc_eq (fun _ => rfl)

theorem run_bank_poly : ComputableInPolyTime runBank E A := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  let keep := (optionSome B).comp (snd E B)
  refine (optionElimWithInput (body := fun (_ : Bank) b => some b) main WitnessProjection.run_bank_poly keep).of_enc_eq ?_
  intro b
  unfold runBank
  simp only [Function.comp_def]
  cases attempt (WitnessSplit.prepare b.flatten) <;> rfl

theorem run_poly : ComputableInPolyTime run I A := by
  have lift (runner : Bank → Option Bool) (certificate : ComputableInPolyTime runner E A) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind runner) I A := by
    let finish := certificate.comp (snd I E)
    let machine := optionElimWithInput (body := fun (_ : Input) b => runner b)
      Leaves.compile_poly (const (encOut := A) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessCascade
