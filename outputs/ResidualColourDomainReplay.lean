import ResidualColourDomainPairs

/-! Replay binary menu probes using checked assignments or two implication paths. -/
namespace CanonicalResidual.ColourApexFold.ColourDomain.Replay

open Cslib.Logic.PL Cslib.Complexity

abbrev Lit := Literal Nat

inductive Evidence where
  | empty
  | model (positive : List Nat)
  | cycle (start : Lit) (forward backward : List Lit)

def walk (f : CNF Nat) (destination : Lit) : Lit → List Lit → Bool
  | source,[] => source == destination
  | source,next::rest => TwoSAT.hasImpEdge f source next && walk f destination next rest

private theorem walk_sound {f : CNF Nat} {destination source : Lit} {path : List Lit}
    (ok : walk f destination source path = true) : Relation.ReflTransGen f.Implies source destination := by
  induction path generalizing source with
  | nil =>
    have eq : source = destination := beq_iff_eq.mp ok
    subst destination
    exact .refl
  | cons next rest ih =>
    obtain ⟨edge,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact (Relation.ReflTransGen.single ((TwoSAT.hasImpEdge_eq_true_iff f source next).mp edge)).trans (ih tail)

def checkBinary (f : CNF Nat) : Evidence → Option Bool
  | .empty => none
  | .model active => if f.eval active.contains then some true else none
  | .cycle start forward backward =>
    if walk f start.negate start forward && walk f start start.negate backward then some false else none

theorem check_binary_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) {c : Evidence} {b : Bool}
    (found : checkBinary f c = some b) : TwoSAT.solve f = b := by
  cases c with
  | empty => contradiction
  | model positive =>
    by_cases yes : f.eval positive.contains = true
    · have same : true = b := by simpa [checkBinary,yes] using found
      rw [← same]
      exact (TwoSAT.solve_eq_true_iff f).mpr ⟨width,positive.contains,yes⟩
    · simp [checkBinary,yes] at found
  | cycle start forward backward =>
    let valid := walk f start.negate start forward && walk f start start.negate backward
    by_cases yes : valid = true
    · have passes : (walk f start.negate start forward && walk f start start.negate backward) = true := yes
      have same : false = b := by simpa [checkBinary,passes] using found
      rw [← same]
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨there,back⟩ := Bool.and_eq_true_iff.mp yes
      exact CNF.not_satisfiable_of_reach (walk_sound there) (walk_sound back) ((TwoSAT.solve_eq_true_iff f).mp h).2
    · have no : (walk f start.negate start forward && walk f start start.negate backward) ≠ true := yes
      simp [checkBinary,no] at found

def checkInspect (q : State) (c : Evidence) : Option (Option Bool) :=
  if emptyDomain q then some (some false)
  else
    let b := binary q
    (checkBinary (BinaryMenus.compile b) c).map fun feasible =>
      if feasible then if b.1.1.length == q.1.1.length then some true else none else some false

theorem check_inspect_exact {q : State} {c : Evidence} {r : Option Bool}
    (found : checkInspect q c = some r) : inspect q = r := by
  by_cases empty : emptyDomain q = true
  · simpa [inspect,inspectWith,checkInspect,empty] using found
  · simp only [checkInspect,ite_eq_right empty] at found
    cases h : checkBinary (BinaryMenus.compile (binary q)) c with
    | none => rw [h,Option.map_none] at found; contradiction
    | some b =>
      have computed : BinaryMenus.solve (binary q) = b := check_binary_exact (BinaryMenus.width _) h
      simpa only [h,Option.map_some,Option.some.injEq,inspect,inspectWith,ite_eq_right empty,computed] using found

def checkRows (g : Graph) (u : Table) : Table → List Evidence → Option Table
  | [],[] => some []
  | row::later,c::cs => do
    let verdict ← checkInspect (g,forced (g,pin u row)) c
    let rest ← checkRows g u later cs
    if verdict == some false then some rest else some (row::rest)
  | _,_ => none

theorem check_rows_exact {g : Graph} {u rows after : Table} {checks : List Evidence}
    (found : checkRows g u rows checks = some after) : rows.filter (probe (g,u)) = after := by
  induction rows generalizing checks after with
  | nil =>
    cases checks with
    | nil => exact Option.some.inj found
    | cons => contradiction
  | cons row later ih =>
    cases checks with
    | nil => contradiction
    | cons c cs =>
      cases h : checkInspect (g,forced (g,pin u row)) c with
      | none => simp [checkRows,h] at found
      | some r =>
        cases tail : checkRows g u later cs with
        | none => simp [checkRows,h,tail] at found
        | some rest =>
          have correct := check_inspect_exact h
          have tailCorrect := ih tail
          simp only [checkRows,h,tail] at found
          change (if r == some false then some rest else some (row::rest)) = some after at found
          rw [List.filter_cons,tailCorrect]
          change (if (inspect (g,forced (g,pin u row)) != some false) then row::rest else rest) = after
          rw [correct]
          cases r with
          | none => simpa using found
          | some value => cases value <;> simpa using found

structure Round where
  full : Table
  check : Evidence
  probes : List Evidence

def checkRound (q : State) (r : Round) : Option Table :=
  if forced q == r.full then do
    let result ← checkInspect (q.1,r.full) r.check
    if result.isSome then some r.full else checkRows q.1 r.full r.full r.probes
  else none

theorem check_round_exact {q : State} {r : Round} {next : Table}
    (found : checkRound q r = some next) : tighten q = next := by
  by_cases fits : forced q = r.full
  · simp only [checkRound,beq_iff_eq.mpr fits,ite_true] at found
    rw [tighten,tightenWith]
    rw [fits]
    cases h : checkInspect (q.1,r.full) r.check with
    | none => simp [h] at found
    | some result =>
      rw [check_inspect_exact h]
      simp only [h] at found
      change (if result.isSome then some r.full else checkRows q.1 r.full r.full r.probes) = some next at found
      cases result with
      | none =>
        simp only [Option.isSome_none,Bool.false_eq_true,ite_false] at found ⊢
        exact check_rows_exact found
      | some v => simpa only [Option.isSome_some,ite_true,Option.some.injEq] using found
  · simp [checkRound,fits] at found

theorem tick_checked {g : Graph} {t next : Table} {r : Round}
    (found : checkRound (g,t) r = some next) :
    tick (fun p => tighten (g,p)) (true,t) = (next.length != t.length,next) := by
  simp [tick,check_round_exact found]

theorem decided_from_trace {g : Graph} {t last : Table} {i : Nat} {c : Evidence} {b : Option Bool}
    (fits : i ≤ t.length+1)
    (steps : ((tick (fun u => tighten (g,u)))^[i] (true,t)) = (false,last))
    (result : checkInspect (g,last) c = some b) : decideState (g,t) = b := by
  have halt : tick (fun u => tighten (g,u)) (false,last) = (false,last) := rfl
  change inspect (g,((tick (fun u => tighten (g,u)))^[t.length+1] (true,t)).2) = b
  rw [show t.length+1 = (t.length+1-i)+i by omega,Function.iterate_add_apply,steps,Function.iterate_fixed halt]
  exact check_inspect_exact result

end CanonicalResidual.ColourApexFold.ColourDomain.Replay
