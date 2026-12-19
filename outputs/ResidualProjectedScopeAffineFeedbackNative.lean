import ResidualProjectedScopeAffineFeedback

namespace CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel.AffineFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector
open Join (Board Factor overlapAgrees)
open CanonicalResidual.PinSummary.ExteriorScope
open PairProjectionSupport (masks_poly)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 4500000

private abbrev T := Join.encBoard
private abbrev F := Join.encFactor
private abbrev Ns := Join.encNames
private abbrev Ws := encList Ns
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev C := encCNF
private abbrev E := encAffineEquation N
private abbrev S := XORSAT.encoding
private abbrev P := encPair S F

theorem candidates_poly : ComputableInPolyTime candidates F S := by
  let vars := snd F Ns
  let neg := encAffineEquation_mk_polyTime N vars (const false)
  let pos := encAffineEquation_mk_polyTime N vars (const true)
  exact flatMapWithInput (f := fun (_ : Factor) (vs : Names) => ([⟨vs,false⟩,⟨vs,true⟩] : System))
    ((masks_poly 3).comp (fst Ns Ws)) (cons' neg (cons' pos (const [])))

theorem wordHolds_poly : ComputableInPolyTime (fun p : Equation × Names => wordHolds p.1 p.2)
    (encPair E Ns) B := by
  let A := encPair E Ns
  let word := (fst A N).snd'
  have indices := encAffineEquation_vars_polyTime N (fst E Ns)
  have bits := mapToBitsWithInput (f := fun (p : Equation × Names) v => p.2.contains v)
    indices (contains word (snd A N))
  exact beq (XORSAT.computableInPolyTime_sum.comp bits) (encAffineEquation_rhs_polyTime N (fst E Ns))

theorem learned_poly : ComputableInPolyTime learned F S := by
  let A := encPair F E
  let e := (fst A Ns).snd'
  have words := (fst F E).snd'
  have test := allWithInput (test := fun (p : Factor × Equation) w => wordHolds p.2 w)
    words (wordHolds_poly.comp (e.prod (snd A Ns)))
  exact filterWithInput (test := fun (t : Factor) e => t.2.all (wordHolds e)) candidates_poly test

theorem system_poly : ComputableInPolyTime system T S :=
  flatMapWithInput (f := fun (_ : Board) t => learned t) id' (learned_poly.comp (snd T F))

theorem fixes_poly : ComputableInPolyTime (fun p : Names × Names => fixes p.1 p.2)
    (encPair Ns Ns) S := by
  let A := encPair Ns Ns
  let v := snd A N
  let bit := contains (fst A N).snd' v
  exact mapWithInput (f := fun (p : Names × Names) v => (⟨[v],p.2.contains v⟩ : Equation))
    (fst Ns Ns) (encAffineEquation_mk_polyTime N (cons' v (const [])) bit)

theorem extend_poly : ComputableInPolyTime extend (encPair (encPair S Ns) Ns) B := by
  let ctx := fst (encPair S Ns) Ns
  let w := snd (encPair S Ns) Ns
  exact XORSAT.computableInPolyTime_solve.comp
    (listAppend' ctx.fst' (fixes_poly.comp (ctx.snd'.prod w)))

theorem trimWords_poly : ComputableInPolyTime trimWords P F := by
  let p := fst P Ns
  let v := snd P Ns
  let test := extend_poly.comp ((p.fst'.prod p.snd'.fst').prod v)
  exact (snd S F).fst'.prod (filterWithInput
    (test := fun (p : System × Factor) w => extend ((p.1,p.2.1),w)) (snd S F).snd' test)

theorem round_poly : ComputableInPolyTime round T T := by
  have sweep := mapWithInput (f := fun (p : System × Board) t => trimWords (p.1,t)) (snd S T)
    (trimWords_poly.comp ((fst (encPair S T) F).fst'.prod (snd (encPair S T) F)))
  exact sweep.comp (system_poly.prod id')

private theorem trimmed_sublist (s : System) (t : Factor) : (trimWords (s,t)).2.Sublist t.2 :=
  List.filter_sublist

theorem round_bits (ts : Board) : (T (round ts)).length ≤ (T ts).length := by
  apply length_encList_map_le F F
  intro t _
  have small : (Ws (trimWords (system ts,t)).2).length ≤ (Ws t.2).length :=
    length_encList_sublist Ns (trimmed_sublist (system ts) t)
  change (encPair Ns Ws (trimWords (system ts,t))).length ≤ (encPair Ns Ws t).length
  simp only [length_encPair,show (trimWords (system ts,t)).1 = t.1 from rfl]
  omega

/-- Count deleted words even when a variable name takes many bits. -/
def wordCount (ts : Board) : Nat := (ts.map (fun t => t.2.length)).sum

private theorem sweep_count (s : System) (ts : Board) :
    let us := ts.map (fun t => trimWords (s,t))
    wordCount us ≤ wordCount ts ∧ (wordCount us = wordCount ts → us = ts) := by
  induction ts with
  | nil => simp [wordCount]
  | cons t ts ih =>
    let u := trimWords (s,t)
    let us := ts.map (fun t => trimWords (s,t))
    have front : u.2.length ≤ t.2.length := (trimmed_sublist s t).length_le
    obtain ⟨tail,same⟩ := ih
    change wordCount us ≤ wordCount ts at tail
    change (wordCount us = wordCount ts → us = ts) at same
    change u.2.length + wordCount us ≤ t.2.length + wordCount ts ∧
      (u.2.length + wordCount us = t.2.length + wordCount ts → u :: us = t :: ts)
    refine ⟨by omega,fun eq => ?_⟩
    have headEq : u.2.length = t.2.length := by omega
    exact congrArg₂ List.cons
      (Prod.ext rfl ((trimmed_sublist s t).eq_of_length headEq)) (same (by omega))

theorem round_decreases {ts : Board} (changed : round ts ≠ ts) :
    wordCount (round ts) < wordCount ts := by
  obtain ⟨small,same⟩ := sweep_count (system ts) ts
  exact lt_of_le_of_ne small (fun eq => changed (same eq))

def runBudget : Nat → Board → Board
  | 0, ts => ts
  | n + 1, ts =>
    let us := round ts
    if us == ts then ts else runBudget n us

def run (ts : Board) : Board := runBudget (wordCount ts) ts

private theorem runBudget_eq (n : Nat) (ts : Board) : runBudget n ts = (round^[n]) ts := by
  induction n generalizing ts with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases same : round ts = ts
    · have fixed (k : Nat) : (round^[k]) ts = ts := by
        induction k with
        | zero => rfl
        | succ k old => rw [Function.iterate_succ_apply',old,same]
      simp [runBudget,same,fixed]
    · simpa only [runBudget,beq_iff_eq,ite_eq_right same] using ih (round ts)

theorem run_models (ts : Board) (a : Nat → Bool) : Join.Models (run ts) a ↔ Join.Models ts a := by
  have stable (n : Nat) : Join.Models ((round^[n]) ts) a ↔ Join.Models ts a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',round_models,ih]
  rw [run,runBudget_eq]
  exact stable _

private theorem round_fixed_of_count {n : Nat} {ts : Board} (bound : wordCount ts ≤ n) :
    round ((round^[n]) ts) = (round^[n]) ts := by
  induction n generalizing ts with
  | zero =>
    change round ts = ts
    by_contra changed
    have small := round_decreases changed
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases same : round ts = ts
    · have fixed (k : Nat) : (round^[k]) ts = ts := by
        induction k with
        | zero => rfl
        | succ k old => rw [Function.iterate_succ_apply',old,same]
      rw [same,fixed,same]
    · have small := round_decreases same
      exact ih (by omega)

theorem run_fixed (ts : Board) : round (run ts) = run ts := by
  rw [run,runBudget_eq]
  exact round_fixed_of_count (Nat.le_refl _)

private theorem wordCount_poly : ComputableInPolyTime wordCount T encUnary := by
  have words := flatMapWithInput (f := fun (_ : Board) (t : Factor) => t.2) id' (snd T F).snd'
  exact ((length_list Ns).comp words).of_enc_eq (fun ts => by
    simp only [Function.comp_apply,List.length_flatMap,wordCount])

theorem run_poly : ComputableInPolyTime run T T := by
  let move (_ : Board) (t : Board) := round t
  have step : ComputableInPolyTime (fun p : Board × Board => move p.1 p.2) (encPair T T) T :=
    round_poly.comp (snd T T)
  have bounded (ts : Board) (n : Nat) : (T ((round^[n]) ts)).length ≤ (T ts).length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (round_bits _).trans ih
  have machine := iterateWith (step := move) id' wordCount_poly id' step PolyBounded.self
    (fun ts n _ => bounded ts n)
  exact machine.of_enc_eq (fun ts => congrArg T (runBudget_eq _ _))

theorem covered_poly : ComputableInPolyTime covered P B := by
  let J := encPair P Ns
  let p := fst P Ns
  let pick := snd P Ns
  let names := p.snd'.fst'
  let reachable := extend_poly.comp ((p.fst'.prod names).prod pick)
  let q := fst J Ns
  let test := Join.overlap_agrees_poly.comp
    (q.fst'.snd'.fst'.prod (q.snd'.prod (snd J Ns)))
  let listed := anyWithInput
    (test := fun (z : (System × Factor) × Names) y => overlapAgrees z.1.2.1 z.2 y)
    p.snd'.snd' test
  exact allWithInput ((masks_poly 3).comp (snd S F).fst') (bool_or' (bool_not.comp reachable) listed)

theorem finish_poly : ComputableInPolyTime finish T O := by
  let A := encPair T S
  let p := fst A F
  let feasible := XORSAT.computableInPolyTime_solve.comp (snd T S)
  have small : ComputableInPolyTime (fun z : Board × System => narrow z.1) A B :=
    allWithInput (test := fun (_ : Board × System) (t : Factor) => decide (t.1.length ≤ 3))
      (fst T S) (unary_le' ((length_list N).comp (snd A F).fst') (const 3))
  let cover := allWithInput (test := fun (z : Board × System) t => covered (z.2,t))
    (fst T S) (covered_poly.comp (p.snd'.prod (snd A F)))
  let complete := (bool_and' small cover).ite (const (encOut := O) (some true)) (const none)
  exact ((bool_not.comp feasible).ite (const (some false)) complete).comp (id'.prod system_poly)

/-- Preserve prior decisions and use affine feedback only on the remaining board. -/
def solveBoard (ts : Board) : Option Bool :=
  (ScopePeel.finish ts).orElse (fun _ => finish (run ts))

theorem solveBoard_exact {ts : Board} {b : Bool} (hit : solveBoard ts = some b) :
    b = true ↔ Join.Satisfiable ts := by
  cases prior : ScopePeel.finish ts with
  | none =>
    have found : finish (run ts) = some b := by simpa [solveBoard,prior] using hit
    exact (finish_exact found).trans (exists_congr (run_models ts))
  | some v => exact ScopePeel.finish_exact (by simpa [solveBoard,prior] using hit)

theorem solveBoard_poly : ComputableInPolyTime solveBoard T O := by
  let code := optionElimWithInput (body := fun (_ : Board) b => some b)
    ScopePeel.finish_poly (finish_poly.comp run_poly) ((optionSome B).comp (snd T B))
  exact code.of_enc_eq (fun ts => by cases h : ScopePeel.finish ts <;> simp [solveBoard,h])

def raw (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then solveBoard (ScopePeel.run (Join.fromCNF f)) else none

theorem raw_exact {f : CNF Nat} {b : Bool} (hit : raw f = some b) : b = true ↔ f.Satisfiable := by
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · have solved : solveBoard (ScopePeel.run (Join.fromCNF f)) = some b := by simpa [raw,width] using hit
    exact (solveBoard_exact solved).trans
      ((ScopePeel.run_exact _).trans (exists_congr (Join.from_cnf_exact ((width_iff _).mp width))))
  · simp [raw,width] at hit

theorem raw_poly : ComputableInPolyTime raw C O :=
  width_poly.ite ((solveBoard_poly.comp ScopePeel.run_poly).comp Join.from_cnf_poly) (const none)

def finishProjected (f : CNF Nat) : Option Bool :=
  (raw f).orElse (fun _ => GuardFactor.finishSeparable f)

def runProjected (p : Problem) : Option Bool :=
  (GuardFactor.compile (trim p,p.2)).elim none finishProjected

theorem runProjected_exact {p : Problem} {b : Bool} (found : runProjected p = some b) :
    b = true ↔ p.1.Satisfiable := by
  cases produced : GuardFactor.compile (trim p,p.2) with
  | none => simp [runProjected,produced] at found
  | some g =>
    have decided : finishProjected g = some b := by simpa [runProjected,produced] using found
    have answer : b = true ↔ g.Satisfiable := by
      cases hit : raw g with
      | none => exact GuardFactor.finishSeparable_exact (by simpa [finishProjected,hit] using decided)
      | some d => exact raw_exact (by simpa [finishProjected,hit] using decided)
    exact answer.trans ((GuardFactor.compile_sat produced).trans (trim_sat p))

theorem runProjected_poly : ComputableInPolyTime runProjected (encPair C Ns) O := by
  have residual := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    raw_poly GuardFactor.finishSeparable_poly ((optionSome B).comp (snd C B))
  have solve : ComputableInPolyTime finishProjected C O :=
    residual.of_enc_eq (fun g => by cases h : raw g <;> simp [finishProjected,h])
  have compile := GuardFactor.compile_poly.comp (trim_poly.prod (snd C Ns))
  have machine := optionElimWithInput (body := fun (_ : Problem) g => finishProjected g)
    compile (const none) (solve.comp (snd (encPair C Ns) C))
  exact machine.of_enc_eq (fun p => by cases h : GuardFactor.compile (trim p,p.2) <;>
    simp [runProjected,h])

#print axioms round_decreases
#print axioms run_fixed
#print axioms run_models
#print axioms raw_exact
#print axioms raw_poly
#print axioms runProjected_exact
#print axioms runProjected_poly

end CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel.AffineFeedback
