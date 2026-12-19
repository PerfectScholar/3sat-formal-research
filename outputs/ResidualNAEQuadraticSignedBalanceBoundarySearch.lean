import ResidualNAEQuadraticSignedBalanceBoundaryDiscover
import ResidualNAEQuadraticSignedBalanceArticulationClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundarySearch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encBalances encVertices)
open Feedback (State Models)
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def parts (rs : Balances) (p : Key) : List Balances := BoundaryDiscover.split [p.1,p.2] rs

def probeAt (k : Nat) (rs : Balances) (p : Key) : Option Bool :=
  if p.1==p.2 then none
  else
    let banks := parts rs p
    if 1<banks.length then BoundaryAgreement.decideTwo k p.1 p.2 banks else none

theorem probe_at_exact (k : Nat) (rs : Balances) (p : Key) (b : Bool)
    (hit : probeAt k rs p=some b) : b=true↔∃ a : Nat→Bool,HoldsBalances a rs := by
  by_cases same : p.1=p.2
  · simp [probeAt,same] at hit
  · by_cases useful : 1<(parts rs p).length
    · have ans : BoundaryAgreement.decideTwo k p.1 p.2 (parts rs p)=some b := by
        simpa [probeAt,same,useful] using hit
      exact BoundaryAgreement.decide_two_exact k rs _ p.1 p.2 same
        (BoundaryDiscover.valid [p.1,p.2] rs) b ans
    · simp [probeAt,same,useful] at hit

def candidates (rs : Balances) : List Key := CliqueBalance.pairs (CNF.distinctVars rs)

def step (k : Nat) (rs : Balances) (acc : Option Bool) (p : Key) : Option Bool :=
  acc.orElse fun _=>probeAt k rs p

def scan (k : Nat) (rs : Balances) (ps : List Key) : Option Bool :=
  ps.foldl (step k rs) none

theorem scan_sound (k : Nat) (rs : Balances) (ps : List Key) (acc : Option Bool)
    (prior : ∀ b,acc=some b→(b=true↔∃ a : Nat→Bool,HoldsBalances a rs)) :
    ∀ b,ps.foldl (step k rs) acc=some b→(b=true↔∃ a : Nat→Bool,HoldsBalances a rs) := by
  induction ps generalizing acc with
  | nil => exact prior
  | cons p ps ih =>
    apply ih (step k rs acc p)
    intro b hit
    cases h : acc with
    | none => exact probe_at_exact k rs p b (by simpa [step,h] using hit)
    | some v => exact prior b (by simpa [step,h] using hit)

theorem scan_exact (k : Nat) (rs : Balances) (ps : List Key) (b : Bool) (hit : scan k rs ps=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a rs :=
  scan_sound k rs ps none (by intro v h; contradiction) b hit

theorem scan_found (k : Nat) (rs : Balances) (ps : List Key) (acc : Option Bool)
    (h : acc.isSome=true∨∃ p∈ps,(probeAt k rs p).isSome=true) :
    (ps.foldl (step k rs) acc).isSome=true := by
  induction ps generalizing acc with
  | nil => simpa using h
  | cons p ps ih =>
    apply ih (step k rs acc p)
    rcases h with ha|⟨q,qm,hq⟩
    · left
      cases acc <;> simp_all [step]
    · rcases List.mem_cons.mp qm with rfl|tail
      · left
        cases acc <;> simp_all [step]
      · exact Or.inr ⟨q,tail,hq⟩

def solveRows (k : Nat) (rs : Balances) : Option Bool := scan k rs (candidates rs)

theorem solve_rows_exact (k : Nat) (rs : Balances) (b : Bool) (hit : solveRows k rs=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a rs := scan_exact k rs _ b hit

theorem solve_rows_covered (k : Nat) (rs : Balances) (p : Key)
    (pm : p∈candidates rs) (hit : (probeAt k rs p).isSome=true) :
    (solveRows k rs).isSome=true := scan_found k rs _ none (Or.inr ⟨p,pm,hit⟩)

def solve (k : Nat) (s : State) : Option Bool := solveRows k (Components.prepare (Gram.rows s))

theorem solve_exact (k : Nat) (s : State) (b : Bool) (hit : solve k s=some b) :
    b=true↔∃ a,Models s a :=
  (solve_rows_exact k _ b hit).trans (exists_congr (fun a=>
    (Components.prepare_exact (Gram.rows s) a).trans (Gram.models_rows s a)))

private abbrev N := encNat
private abbrev B := encBool
private abbrev RS := encBalances
private abbrev P := encList RS
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev Ns := encList N
private abbrev S := Feedback.encState
private abbrev O := encOption B
private abbrev J := encPair RS K

theorem parts_poly : ComputableInPolyTime (fun p : Balances×Key=>parts p.1 p.2) J P := by
  let key := snd RS K
  let ports := cons' key.fst' (cons' key.snd' (const (encOut:=Ns) []))
  exact BoundaryDiscover.split_poly.comp (ports.prod (fst RS K))

attribute [local irreducible] parts BoundaryAgreement.decideTwo in
theorem probe_at_poly (k : Nat) : ComputableInPolyTime (fun p : Balances×Key=>probeAt k p.1 p.2) J O := by
  let key := snd RS K
  let prepared := key.prod parts_poly
  let run := (binary_lt' (const 1) ((length_list_binary RS).comp (snd K P))).ite
    (BoundaryAgreement.decide_two_poly k) (const (encOut:=O) none)
  refine ((beq key.fst' key.snd').ite (const none) (run.comp prepared)).of_enc_eq ?_
  intro p
  by_cases h : p.2.1=p.2.2 <;> simp [probeAt,h,Function.comp_apply]

theorem candidates_poly : ComputableInPolyTime candidates RS Ks :=
  (CliqueBalance.pairs_poly N).comp (CNF.computableInPolyTime_distinctVars N)

attribute [local irreducible] probeAt in
theorem step_poly (k : Nat) : ComputableInPolyTime
    (fun p : (Balances×Option Bool)×Key=>step k p.1.1 p.1.2 p.2) (encPair (encPair RS O) K) O := by
  let ctx := fst (encPair RS O) K
  let acc := ctx.snd'
  refine ((optionIsSome acc).ite acc ((probe_at_poly k).comp (ctx.fst'.prod (snd (encPair RS O) K)))).of_enc_eq ?_
  intro p
  cases p.1.2 <;> simp [step,Function.comp_apply]

theorem solve_rows_poly (k : Nat) : ComputableInPolyTime (solveRows k) RS O := by
  exact foldlWith_of_bounded_growth (step:=step k) id' candidates_poly (const none) (step_poly k)
    (growth:=fun _=>2) (PolyBounded.const 2)
    (fun rs acc p _=>by cases step k rs acc p with
      | none => simp [O]
      | some b => simp [O,encOption_some,encBool_apply])

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) S O :=
  (solve_rows_poly k).comp (Components.prepare_poly.comp Gram.rows_poly)

#print axioms probe_at_exact
#print axioms solve_rows_exact
#print axioms solve_rows_covered
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundarySearch
