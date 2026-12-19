import ResidualGuardedLayerBankBranchSeparator
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparator

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (either either_true either_false)

set_option maxHeartbeats 1350000

abbrev Status := Bool × Bool
abbrev Profile := Option Bool × Option Bool
abbrev Capture := Nat × Status
abbrev Arm := Capture × Query

def pickPhase {A : Type} (pair : A × A) (bit : Bool) : A := if bit then pair.2 else pair.1

def cofactors (p : Request) : Query × Query := (cut p.1 (p.2,false),cut p.1 (p.2,true))

def live (p : Request) : Status :=
  let pair := cofactors p
  (!impossible pair.1,!impossible pair.2)

def askBoth (k : Nat) (pair : Query × Query) : Profile :=
  let answer := Board.run k pair.1
  if pair.1 == pair.2 then (answer,answer) else (answer,Board.run k pair.2)

def ask (k : Nat) (p : Arm) : Profile :=
  let v := p.1.1
  let bits := p.1.2
  if bits.1 then
    if bits.2 then askBoth k (cofactors (p.2,v)) else (Board.run k (cut p.2 (v,false)),none)
  else
    if bits.2 then (none,Board.run k (cut p.2 (v,true))) else (none,none)

def answers (k : Nat) (p : Capture × List Query) : List Profile :=
  p.2.map (fun arm => ask k (p.1,arm))

def collect (alive : Status) (rs : List Profile) (bit : Bool) : Option Bool :=
  if pickPhase alive bit then meet (rs.map (fun r => pickPhase r bit)) else some false

def finish (k : Nat) (p : Nat × Prepared) : Profile :=
  let flags := live (p.2.1,p.1)
  let rs := answers k ((p.1,flags),p.2.2)
  (collect flags rs false,collect flags rs true)

def inspect (k : Nat) (p : Request) : Profile := finish k (p.2,prepare p)

def probe (k : Nat) (p : Request) : Option Bool :=
  let pair := inspect k p
  either [pair.1,pair.2]

def candidates (q : Query) : Names := (scopes q).distinctVars

def scan (k : Nat) (q : Query) : Option Bool := (candidates q).findSome? (fun v => probe k (q,v))

def run (k : Nat) (q : Query) : Option Bool :=
  (Components.run k q).orElse (fun _ => scan k q)

def solve (k : Nat) (q : Query) : Option Bool := run k (normalize q)

def checked (k : Nat) (p : CNF Nat × Query) : Option Bool :=
  if p.1 == source p.2 then solve k p.2 else none

theorem askBoth_values (k : Nat) (pair : Query × Query) :
    askBoth k pair = (Board.run k pair.1,Board.run k pair.2) := by
  by_cases same : pair.1 = pair.2
  · simp [askBoth,same]
  · simp [askBoth,same]

theorem ask_live (k : Nat) (p : Arm) (bit : Bool) (ready : pickPhase p.1.2 bit = true) :
    pickPhase (ask k p) bit = Board.run k (cut p.2 (p.1.1,bit)) := by
  rcases p with ⟨⟨v,⟨zero,one⟩⟩,q⟩
  cases bit <;> cases zero <;> cases one <;> simp_all [ask,pickPhase,cofactors,askBoth_values]

theorem live_iff (p : Request) (bit : Bool) :
    pickPhase (live p) bit = true ↔ impossible (cut p.1 (p.2,bit)) = false := by
  cases bit <;> simp [live,cofactors,pickPhase]

private theorem meet_result {xs : List (Option Bool)} {s : Bool} (hit : meet xs = some s) :
    if s then ∀ w ∈ xs,w = some true else some false ∈ xs := by
  cases s with
  | false =>
    unfold meet at hit
    split at hit
    · rename_i no
      exact List.contains_iff_mem.mp no
    · split at hit <;> contradiction
  | true =>
    unfold meet at hit
    split at hit
    · contradiction
    · split at hit
      · rename_i all
        exact fun w used => beq_iff_eq.mp (List.all_eq_true.mp all w used)
      · contradiction

theorem inspect_exact {k : Nat} {q : Query} {v : Nat} {bit result : Bool}
    (hit : pickPhase (inspect k (q,v)) bit = some result) :
    result = true ↔ ∃ a,Holds (cut q (v,bit)) a := by
  let flags := live (header q v,v)
  let arms := (prepare (q,v)).2
  let rs := answers k ((v,flags),arms)
  have eq : pickPhase (inspect k (q,v)) bit = collect flags rs bit := by
    cases bit <;> rfl
  rw [eq] at hit
  rw [phase_exact]
  by_cases ready : pickPhase flags bit = true
  · have headerReady := (live_iff (header q v,v) bit).mp ready
    rw [and_iff_right headerReady]
    have origin : (rs.map (fun r => pickPhase r bit)) =
        arms.map (fun p => Board.run k (cut p (v,bit))) := by
      simp only [rs,answers,List.map_map]
      exact List.map_congr_left (fun p _ => ask_live k ((v,flags),p) bit ready)
    have answer : meet (arms.map (fun p => Board.run k (cut p (v,bit)))) = some result := by
      simpa only [collect,ready,ite_true,origin] using hit
    cases result with
    | false =>
      obtain ⟨p,present,rejected⟩ := List.mem_map.mp (meet_result answer)
      exact ⟨fun yes => (Bool.false_ne_true yes).elim,fun all =>
        (Board.run_exact rejected).mpr (all p present)⟩
    | true =>
      refine ⟨fun _ p present => ?_,fun _ => rfl⟩
      have there := (meet_result answer) _ (List.mem_map_of_mem present)
      exact (Board.run_exact there).mp rfl
  · have no : ¬impossible (cut (header q v) (v,bit)) = false :=
      fun headerReady => ready ((live_iff (header q v,v) bit).mpr headerReady)
    have out : false = result := Option.some.inj (by simpa [collect,ready] using hit)
    exact ⟨fun yes => (Bool.false_ne_true (out.trans yes)).elim,fun h => (no h.1).elim⟩

theorem probe_exact {k : Nat} {q : Query} {v : Nat} {result : Bool} (hit : probe k (q,v) = some result) :
    result = true ↔ ∃ a,Holds q a := by
  let p := inspect k (q,v)
  change either [p.1,p.2] = some result at hit
  rw [← branch_exact q v]
  cases result with
  | false =>
    have both := (either_false _).mp hit
    have left := inspect_exact (q := q) (v := v) (bit := false) (both p.1 (by simp))
    have right := inspect_exact (q := q) (v := v) (bit := true) (both p.2 (by simp))
    exact ⟨fun yes => (Bool.false_ne_true yes).elim,fun h => h.elim left.mpr right.mpr⟩
  | true =>
    have one : some true ∈ [p.1,p.2] := (either_true _).mp hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at one
    exact ⟨fun _ => one.elim
      (fun h => .inl ((inspect_exact (bit := false) h.symm).mp rfl))
      (fun h => .inr ((inspect_exact (bit := true) h.symm).mp rfl)),fun _ => rfl⟩

theorem run_exact {k : Nat} {q : Query} {b : Bool} (hit : run k q = some b) :
    b = true ↔ ∃ a,Holds q a := by
  cases prior : Components.run k q with
  | none =>
    have picked : scan k q = some b := by simpa [run,prior] using hit
    obtain ⟨v,_,cert⟩ := List.exists_of_findSome?_eq_some picked
    exact probe_exact cert
  | some value =>
    have eq : value = b := Option.some.inj (by simpa only [run,prior,Option.orElse_some] using hit)
    exact eq ▸ Components.run_exact prior

theorem prior_preserved {k : Nat} {q : Query} {b : Bool} (hit : Components.solve k q = some b) :
    solve k q = some b := by
  have before : Components.run k (normalize q) = some b := hit
  simp [solve,run,before]

theorem used_probe {k : Nat} {q : Query} {v : Nat} {b : Bool}
    (listed : v ∈ candidates q) (picked : probe k (q,v) = some b) : run k q = some b := by
  have total : ∃ ans,run k q = some ans := by
    cases p : Components.run k q with
    | some ans => exact ⟨ans,by simp [run,p]⟩
    | none =>
      cases h : scan k q with
      | some ans => exact ⟨ans,by simp [run,p,h]⟩
      | none =>
        have never := List.findSome?_eq_none_iff.mp h v listed
        rw [picked] at never
        contradiction
  obtain ⟨ans,good⟩ := total
  have agree := (run_exact good).trans (probe_exact picked).symm
  exact (Bool.eq_iff_iff.mpr agree) ▸ good

theorem solve_exact {k : Nat} {q : Query} {b : Bool} (hit : solve k q = some b) :
    b = true ↔ (source q).Satisfiable :=
  (run_exact hit).trans ((exists_congr (normalize_exact q)).trans (source_sat q).symm)

theorem checked_exact {k : Nat} {p : CNF Nat × Query} {b : Bool} (hit : checked k p = some b) :
    b = true ↔ p.1.Satisfiable := by
  unfold checked at hit
  split at hit
  · rename_i layout
    rw [beq_iff_eq.mp layout]
    exact solve_exact hit
  · contradiction

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator
