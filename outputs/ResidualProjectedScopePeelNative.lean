import ResidualProjectedScopePeel

namespace CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector
open Join (Board Factor encBoard encFactor encNames common remainder overlapAgrees)
open CanonicalResidual.PinSummary.ExteriorScope
open PairProjectionSupport (masks_poly)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 3500000

private abbrev T := encBoard
private abbrev F := encFactor
private abbrev Ns := encNames
private abbrev Ws := encList Ns
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev OB := encOption T
private abbrev O := encOption B
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev P := encPair T F

theorem boundary_poly : ComputableInPolyTime (fun p : Board × Factor => boundary p.1 p.2) P Ns :=
  Join.common_poly.comp ((snd T F).fst'.prod Join.remainder_poly)

theorem project_poly : ComputableInPolyTime (fun p : Names × Factor => project p.1 p.2)
    (encPair Ns F) F := by
  let A := encPair (encPair Ns F) Ns
  let near := (fst A N).fst'.fst'
  let x := snd A N
  have restrict := filterWithInput (test := fun (p : (Names × Factor) × Names) v => p.1.1.contains v)
    (snd (encPair Ns F) Ns) (contains near x)
  let names := fst Ns F
  let words := (snd Ns F).snd'
  have gather := mapWithInput (f := fun p w => w.filter p.1.contains) words restrict
  exact names.prod ((AutarkyProfile.dedup_poly Ns).comp gather)

private theorem replacement_poly : ComputableInPolyTime
    (fun p : Board × (Factor × Factor) => replace p.1 p.2.1 p.2.2) (encPair T (encPair F F)) T := by
  let A := encPair T (encPair F F)
  let q := fst A F
  let t := snd A F
  exact mapWithInput (f := fun (p : Board × (Factor × Factor)) t => if t == p.2.1 then p.2.2 else t)
    (fst T (encPair F F)) ((beq t q.snd'.fst').ite q.snd'.snd' t)

theorem privateStep_poly : ComputableInPolyTime privateStep T OB := by
  let source := fst T F
  let factor := snd T F
  let lengths := length_list N
  have pick : ComputableInPolyTime (fun ts : Board => ts.find? (fun t => shrinks (ts,t)))
      T (encOption F) := by
    unfold shrinks
    exact findWithInput (test := fun b (t : Factor) => decide ((boundary b t).length < t.1.length))
      id' (unary_lt' (lengths.comp boundary_poly) (lengths.comp factor.fst'))
  let edited := project_poly.comp (boundary_poly.prod factor)
  let update := replacement_poly.comp (source.prod (factor.prod edited))
  let program := optionElimWithInput (body := fun ts (t : Factor) =>
    some (replace ts t (project (boundary ts t) t))) pick (const none) ((optionSome T).comp update)
  exact program.of_enc_eq (fun ts => by cases c : ts.find? (fun t => shrinks (ts,t)) <;>
    simp [privateStep,c])

theorem next_poly : ComputableInPolyTime next T OB := by
  let program := optionElimWithInput (body := fun (_ : Board) s => some s) Join.step_poly
    privateStep_poly ((optionSome T).comp (snd T T))
  exact program.of_enc_eq (fun ts => by cases h : Join.step ts <;> simp [next,h])

theorem advance_poly : ComputableInPolyTime advance T T := optionGetDWithInput next_poly id'

def budget (ts : Board) : Nat := (T ts).length + ts.length

private theorem length_sublist_strict {α : Type} (e : α ↪ List Bool) {l r : List α}
    (sub : l.Sublist r) (small : l.length < r.length) : (encList e l).length < (encList e r).length := by
  induction sub with
  | slnil => simp at small
  | cons a sub _ =>
    have old := length_encList_sublist e sub
    simp only [encList_cons,List.length_append,length_frame]
    omega
  | cons_cons a _ ih =>
    have h := ih (by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using small)
    simp only [encList_cons,List.length_append,length_frame]
    omega

private theorem length_map_strict {α : Type} (e : α ↪ List Bool) (f : α → α)
    {xs : List α} (small : ∀ x ∈ xs,(e (f x)).length ≤ (e x).length)
    (one : ∃ x ∈ xs,(e (f x)).length < (e x).length) :
    (encList e (xs.map f)).length < (encList e xs).length := by
  induction xs with
  | nil => simp at one
  | cons x xs ih =>
    have hx := small x List.mem_cons_self
    have tail (y : α) (hy : y ∈ xs) := small y (List.mem_cons_of_mem _ hy)
    obtain ⟨y,hy,strict⟩ := one
    rcases List.mem_cons.mp hy with rfl | seen
    · have rest := length_encList_map_le e e tail
      simp only [List.map_cons,encList_cons,List.length_append,length_frame]
      omega
    · have rest := ih tail ⟨y,seen,strict⟩
      simp only [List.map_cons,encList_cons,List.length_append,length_frame]
      omega

private theorem narrow_bits (t : Factor) (s : Names) :
    (Ws (project s t).2).length ≤ (Ws t.2).length := by
  unfold project
  exact (length_encList_sublist Ns (List.dedup_sublist _)).trans
    (length_encList_map_le Ns Ns (fun _ _ => length_encList_sublist N List.filter_sublist))

theorem project_bits_strict (ts : Board) (t : Factor) (drop : (boundary ts t).length < t.1.length) :
    (F (project (boundary ts t) t)).length < (F t).length := by
  have names : (Ns (boundary ts t)).length < (Ns t.1).length := length_sublist_strict N
    (show (boundary ts t).Sublist t.1 from List.filter_sublist) drop
  have words := narrow_bits t (boundary ts t)
  simp only [F,length_encPair]
  change (2 * (Ns (boundary ts t)).length + 1 + (Ws (project (boundary ts t) t).2).length) <
    (2 * (Ns t.1).length + 1 + (Ws t.2).length)
  omega

theorem next_budget {ts us : Board} (hit : next ts = some us) :
    budget us < budget ts ∧ (T us).length ≤ (T ts).length := by
  cases done : Join.step ts with
  | some a =>
    have same : a = us := by simpa [next,done] using hit
    have count := Join.step_shorter done
    obtain ⟨x,_,y,_,trial⟩ := Join.step_found done
    have bits : (T a).length ≤ (T ts).length := Join.trial_bits trial
    subst a
    exact ⟨by unfold budget; omega,bits⟩
  | none =>
    obtain ⟨t,seen,small,rfl⟩ := privateStep_found (by simpa [next,done] using hit)
    have strict := project_bits_strict ts t small
    let f (q : Factor) := if q == t then project (boundary ts t) t else q
    have each (q : Factor) (_ : q ∈ ts) : (F (f q)).length ≤ (F q).length := by
      by_cases eq : q = t
      · subst q
        simpa [f] using strict.le
      · simp [f,eq]
    have changed : ∃ q ∈ ts,(F (f q)).length < (F q).length :=
      ⟨t,seen,by simpa [f] using strict⟩
    have bits : (T (ts.map f)).length < (T ts).length := length_map_strict F f each changed
    have count : (ts.map f).length = ts.length := List.length_map _
    exact ⟨by change (T (ts.map f)).length + (ts.map f).length < (T ts).length + ts.length
              omega,bits.le⟩

def runBudget : Nat → Board → Board
  | 0, ts => ts
  | n + 1, ts =>
    match next ts with
    | none => ts
    | some us => runBudget n us

def run (ts : Board) : Board := runBudget (budget ts) ts

private theorem runBudget_eq (n : Nat) (ts : Board) : runBudget n ts = (advance^[n]) ts := by
  induction n generalizing ts with
  | zero => rfl
  | succ n ih =>
    cases h : next ts with
    | none =>
      have same (k : Nat) : (advance^[k]) ts = ts := by
        induction k with
        | zero => rfl
        | succ k fixed => rw [Function.iterate_succ_apply',fixed]; simp [advance,h]
      rw [same]
      simp [runBudget,h]
    | some us =>
      rw [Function.iterate_succ_apply,show advance ts = us by simp [advance,h]]
      simpa only [runBudget,h] using ih us

theorem run_exact (ts : Board) : Join.Satisfiable (run ts) ↔ Join.Satisfiable ts := by
  have stable (n : Nat) : Join.Satisfiable ((advance^[n]) ts) ↔ Join.Satisfiable ts := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  rw [run,runBudget_eq]
  exact stable _

private theorem next_fixed_of_budget {n : Nat} {ts : Board} (bound : budget ts ≤ n) :
    next ((advance^[n]) ts) = none := by
  induction n generalizing ts with
  | zero =>
    change next ts = none
    cases h : next ts with
    | none => rfl
    | some s =>
      have small := (next_budget h).1
      omega
  | succ n ih =>
    cases h : next ts with
    | none =>
      have same (k : Nat) : (advance^[k]) ts = ts := by
        induction k with
        | zero => rfl
        | succ k old => rw [Function.iterate_succ_apply',old]; simp [advance,h]
      rw [same,h]
    | some s =>
      have small := (next_budget h).1
      have first : advance ts = s := by simp [advance,h]
      rw [Function.iterate_succ_apply,first]
      exact ih (by omega)

theorem run_fixed (ts : Board) : next (run ts) = none := by
  rw [run,runBudget_eq]
  exact next_fixed_of_budget (Nat.le_refl _)

theorem run_poly : ComputableInPolyTime run T T := by
  have fuel : ComputableInPolyTime budget T U :=
    unary_add' (encoding_length T) (length_list F)
  let move (_ : Board) (t : Board) := advance t
  have step : ComputableInPolyTime (fun p : Board × Board => move p.1 p.2) (encPair T T) T :=
    advance_poly.comp (snd T T)
  have bounded (ts : Board) (n : Nat) : (T ((advance^[n]) ts)).length ≤ (T ts).length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let y := (advance^[n]) ts
      have nextSmall : (T (advance y)).length ≤ (T y).length := by
        cases h : next y with
        | none => simp [advance,h]
        | some s => simpa [advance,h] using (next_budget h).2
      exact nextSmall.trans ih
  have machine := iterateWith (step := move) id' fuel id' step PolyBounded.self (fun ts n _ => bounded ts n)
  exact machine.of_enc_eq (fun ts => congrArg T (runBudget_eq _ _))

private theorem deny_poly : ComputableInPolyTime (fun p : Names × Names => deny p.1 p.2)
    (encPair Ns Ns) R := by
  let A := encPair Ns Ns
  let name := snd A N
  let value := bool_not.comp (contains (fst A N).snd' name)
  exact mapWithInput (f := fun (p : Names × Names) v => (v,!p.2.contains v))
    (fst Ns Ns) (name.prod value)

private theorem emit_poly : ComputableInPolyTime emit F C := by
  let A := encPair F Ns
  let arg := fst A Ns
  let argWord := snd A Ns
  let test := Join.overlap_agrees_poly.comp (arg.fst'.fst'.prod (arg.snd'.prod argWord))
  have accepted := anyWithInput (test := fun (p : Factor × Names) w => overlapAgrees p.1.1 p.2 w)
    (fst F Ns).snd' test
  have rejects := filterWithInput (test := fun (p : Factor) w => !(p.2.any (overlapAgrees p.1 w)))
    ((masks_poly 2).comp (fst Ns Ws)) (bool_not.comp accepted)
  exact mapWithInput (f := fun (p : Factor) w => deny p.1 w) rejects
    (deny_poly.comp ((fst F Ns).fst'.prod (snd F Ns)))

theorem finish_poly : ComputableInPolyTime finish T O := by
  have narrow : ComputableInPolyTime allBinary T B :=
    allWithInput (test := fun (_ : Board) (t : Factor) => decide (t.1.length ≤ 2)) id'
      (unary_le' ((length_list N).comp (snd T F).fst') (const 2))
  have output : ComputableInPolyTime toBinary T C := by
    exact flatMapWithInput (f := fun (_ : Board) t => emit t) id' (emit_poly.comp (snd T F))
  exact narrow.ite ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp output)) Join.finish_poly

def raw (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then finish (run (Join.fromCNF f)) else none

theorem raw_exact {f : CNF Nat} {b : Bool} (hit : raw f = some b) : b = true ↔ f.Satisfiable := by
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · have solved : finish (run (Join.fromCNF f)) = some b := by simpa [raw,width] using hit
    exact (finish_exact solved).trans ((run_exact _).trans (exists_congr (Join.from_cnf_exact ((width_iff _).mp width))))
  · simp [raw,width] at hit

theorem raw_poly : ComputableInPolyTime raw C O :=
  width_poly.ite ((finish_poly.comp run_poly).comp Join.from_cnf_poly) (const none)

def finishProjected (f : CNF Nat) : Option Bool :=
  (raw f).orElse (fun _ => GuardFactor.finishSeparable f)

def runProjected (p : Problem) : Option Bool :=
  match GuardFactor.compile (trim p,p.2) with
  | none => none
  | some g => finishProjected g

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

#print axioms next_budget
#print axioms run_fixed
#print axioms raw_exact
#print axioms raw_poly
#print axioms runProjected_exact
#print axioms runProjected_poly

end CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel
