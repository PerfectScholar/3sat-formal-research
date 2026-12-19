import ResidualScopeAffineFeedbackFixed

namespace CanonicalResidual.ScopeAffineFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (Table value)
open ScopeConsistency (Tables Word)
open ScopeAffineSamples (visible board)
open PhaseJoin.AffineRows (encSystem encEqn)

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption encBool
private abbrev N := encNat
private abbrev NS := encList N
private abbrev W := encList B
private abbrev WS := encList W
private abbrev T := encPair NS WS
private abbrev TS := encList T
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev V := encPair G T

private theorem visible_poly : ComputableInPolyTime visible N N := binary_mul' (const 2) id'

private theorem hidden_poly :
    ComputableInPolyTime (fun p : XORSAT.System × Table => hidden p.1 p.2) V NS := by
  let known := (map visible_poly).comp (snd G T).fst'
  let labels := PhaseJoin.AffineRows.labels_poly.comp (fst G T)
  let exclude := bool_not.comp (contains (known.comp (fst V N)) (snd V N))
  exact filterWithInput (test := fun (p : XORSAT.System × Table) v => !(p.2.1.map visible).contains v)
    labels exclude

set_option maxHeartbeats 2200000 in
theorem projectFor_poly :
    ComputableInPolyTime (fun p : XORSAT.System × Table => projectFor p.1 p.2) V G := by
  have query : ComputableInPolyTime (fun p : XORSAT.System × Table => (p.1,hidden p.1 p.2)) V
      (encPair G NS) := (fst G T).prod hidden_poly
  change ComputableInPolyTime (fun p : XORSAT.System × Table =>
    PhaseJoin.AffineRows.project p.1 (hidden p.1 p.2)) V G
  exact PhaseJoin.AffineRows.project_poly.comp query

private abbrev P := encPair V W

theorem testWord_poly :
    ComputableInPolyTime (fun p : (XORSAT.System × Table) × Word => testWord p.1.1 p.1.2 p.2) P B := by
  let J := encPair P E
  let vars := encAffineEquation_vars_polyTime encNat (snd P E)
  let rhs := encAffineEquation_rhs_polyTime encNat (snd P E)
  let p := (fst J N).fst'
  let index := binary_div' (snd J N) (const 2)
  let lookup := SameScopeTrim.value_poly.comp ((p.fst'.snd'.fst'.prod p.snd').prod index)
  let bits := mapToBitsWithInput (f := fun (p : ((XORSAT.System × Table) × Word) × AffineEquation Nat) v =>
    value p.1.1.2.1 p.1.2 (v/2)) vars lookup
  have checks := decide_eq' (XORSAT.computableInPolyTime_sum.comp bits) rhs
  exact allWithInput (test := fun (p : (XORSAT.System × Table) × Word) (e : AffineEquation Nat) =>
    decide (e.Holds (fun v => value p.1.2.1 p.2 (v/2)))) (fst V W).fst' checks

private abbrev K := encPair (encPair TS G) T

theorem trimWith_poly :
    ComputableInPolyTime (fun p : (Tables × XORSAT.System) × Table => trimWith p.1.1 p.1.2 p.2) K T := by
  let source := fst (encPair TS G) T
  let table := snd (encPair TS G) T
  let X := encPair K W
  let input := fst K W
  let neighbor := input.fst'.fst'
  let constraint := input.fst'.snd'
  let current := input.snd'
  let word := snd K W
  let combined := bool_and' (ScopeConsistency.supported_poly.comp ((neighbor.prod current).prod word))
    (testWord_poly.comp ((constraint.prod current).prod word))
  let rows := filterWithInput (test := fun (p : (Tables × XORSAT.System) × Table) w =>
    ScopeConsistency.supported p.1.1 p.2 w && testWord p.1.2 p.2 w) table.snd' combined
  let prep := (source.fst'.prod (projectFor_poly.comp (source.snd'.prod table))).prod table
  exact (table.fst'.prod rows).comp prep

section

attribute [local irreducible] ScopeAffineSamples.board trimWith

set_option maxHeartbeats 1500000 in
theorem advance_poly : ComputableInPolyTime advance TS TS := by
  have input : ComputableInPolyTime (fun ts : Tables => (ts,board ts)) TS (encPair TS G) :=
    (id' (encIn := TS)).prod ScopeAffineSamples.board_poly
  have pass : ComputableInPolyTime (fun p : Tables × XORSAT.System => p.1.map (trimWith p.1 p.2))
      (encPair TS G) TS := mapWithInput (encA := T) (encB := T)
        (f := fun (p : Tables × XORSAT.System) t => trimWith p.1 p.2 t)
        (fst TS G) trimWith_poly
  unfold advance
  exact pass.comp input

end

private theorem advance_bits (ts : Tables) : (TS (advance ts)).length ≤ (TS ts).length := by
  apply length_encList_map_le
  intro t _
  rw [length_encPair,length_encPair]
  have smaller := length_encList_sublist W (show (retain ts t).2.Sublist t.2 from List.filter_sublist)
  exact Nat.add_le_add_left smaller _

private abbrev S := encPair B TS

private theorem tick_poly : ComputableInPolyTime tick S S := by
  let tables := snd B TS
  let pair := tables.prod (advance_poly.comp tables)
  let compare := (beq (snd TS TS) (fst TS TS)).prod (snd TS TS)
  exact (fst B TS).ite id' (compare.comp pair)

private theorem tick_bits (s : State) : (S (tick s)).length ≤ (S s).length := by
  have smaller := advance_bits s.2
  rcases s with ⟨flag,ts⟩
  cases flag
  · simp only [tick,Bool.false_eq_true,ite_false,length_encPair]
    cases advance ts == ts <;> exact Nat.add_le_add_left smaller _
  · exact le_rfl

private theorem mass_poly : ComputableInPolyTime ScopeConsistency.mass TS encUnary :=
  (length_list W).comp (flatMapWithInput (f := fun (_ : Tables) (t : Table) => t.2) id' (snd TS T).snd')

theorem closeEarly_poly : ComputableInPolyTime closeEarly TS TS := by
  have init : ComputableInPolyTime (fun ts : Tables => (false,ts)) TS S := (const false).prod id'
  have result := (iterate_spec mass_poly init tick_poly
    (fun ts _ s => (S s).length ≤ (S (false,ts)).length) (fun _ => le_rfl)
    (fun _ _ s _ h => (tick_bits s).trans h) (size := fun ts => (S (false,ts)).length)
    init.polyBounded_length (fun _ _ _ _ h => h)).1
  exact (snd B TS).comp result

theorem rejectEarly_poly : ComputableInPolyTime rejectEarly TS B := by
  let empty := anyWithInput (test := fun (_ : Tables) (t : Table) => t.2.isEmpty) id'
    ((listIsEmpty' W).comp (snd TS T).snd')
  exact empty.comp (closeEarly_poly.comp ScopePairLift.lift_poly)

def attempt (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f && rejectEarly (ScopeConsistency.tables f) then some false else none

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) : b = true ↔ f.Satisfiable := by
  unfold attempt at hit
  split at hit
  · rename_i good
    have ⟨shape,dead⟩ := Bool.and_eq_true_iff.mp good
    have width : ∀ r ∈ f, r.length ≤ 3 := by simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using shape
    rw [rejectEarly_exact] at dead
    have no : ¬ f.Satisfiable := by
      rintro ⟨a,model⟩
      exact reject_sound dead a ((ScopeConsistency.tables_exact width a).mpr model)
    obtain rfl := Option.some.inj hit
    simp [no]
  · contradiction

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have width : ComputableInPolyTime NAE.SharedSelectors.widthCheck C B :=
    allWithInput id' (unary_le' ((length_list BatchBinary.encLit).comp (snd C BatchBinary.encRow)) (const 3))
  exact (bool_and' width (rejectEarly_poly.comp ScopeConsistency.tables_poly)).ite (const (some false)) (const none)

def afterAffine (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ScopeConsistency.run f)

def run (f : CNF Nat) : Option Bool := (ScopeAffineSamples.attempt f).orElse (fun _ => afterAffine f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases early : ScopeAffineSamples.attempt f with
  | some _ => exact ScopeAffineSamples.attempt_exact (early.trans (by simpa [run,early] using hit))
  | none =>
    cases later : attempt f with
    | none => exact ScopeConsistency.run_exact (by simpa [run,early,afterAffine,later] using hit)
    | some _ => exact attempt_exact (later.trans (by simpa [run,early,afterAffine,later] using hit))

private theorem afterAffine_poly : ComputableInPolyTime afterAffine C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ScopeConsistency.run_poly
    ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : attempt f <;> simp [afterAffine,h])

theorem run_poly : ComputableInPolyTime run C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) ScopeAffineSamples.attempt_poly afterAffine_poly
    ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : ScopeAffineSamples.attempt f <;> simp [run,h])

private theorem attempt_retains_pair {f : CNF Nat} {b : Bool} (hit : ScopePairLift.attempt f = some b) :
    attempt f = some b := by
  unfold ScopePairLift.attempt at hit
  split at hit
  · rename_i good
    obtain ⟨width,rejected⟩ := Bool.and_eq_true_iff.mp good
    obtain rfl := Option.some.inj hit
    have stronger := rejects_overlap rejected
    simp only [attempt,width,rejectEarly_exact,stronger,Bool.and_self,ite_true]
  · contradiction

theorem retains_preceding {f : CNF Nat} {b : Bool} (known : ScopeAffineSamples.run f = some b) : run f = some b := by
  cases early : ScopeAffineSamples.attempt f with
  | some _ => simpa [run,ScopeAffineSamples.run,early] using known
  | none =>
    cases later : attempt f with
    | some u =>
      have match_ : u = b := Bool.eq_iff_iff.mpr ((attempt_exact later).trans (ScopeAffineSamples.run_exact known).symm)
      simp [run,early,afterAffine,later,match_]
    | none =>
      cases joined : ScopePairLift.attempt f with
      | none =>
        have result : ScopeConsistency.run f = some b := by simpa [ScopeAffineSamples.run,early,ScopePairLift.run,joined] using known
        simp [run,early,afterAffine,later,result]
      | some u =>
        have impossible := later.symm.trans (attempt_retains_pair joined)
        cases impossible

end CanonicalResidual.ScopeAffineFeedback
