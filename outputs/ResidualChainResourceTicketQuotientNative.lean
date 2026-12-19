import ResidualChainResourceTicketQuotientImage
import ResidualSemanticSupportBinaryQuotientNative
import ResidualChainResourceLiveDemandNative
import ResidualHornOrientationNative
import ResidualTernaryTableNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

set_option maxHeartbeats 770000

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B
private abbrev N := encNat
private abbrev Ns := encList N

theorem board_poly : ComputableInPolyTime board C C :=
  listAppend' collisionTable_poly (positiveRows_poly.comp demands_poly)

theorem prepare_poly : ComputableInPolyTime prepare C C := BinaryQuotient.prepare_poly.comp board_poly

def smallDecision (cap : Nat) (f : CNF Nat) : Bool :=
  (TernaryTable.samples cap f.distinctVars).any fun s => f.eval (TernaryTable.assignment s)

theorem smallDecision_exact (cap : Nat) {f : CNF Nat} (fits : f.distinctVars.length ≤ cap) :
    smallDecision cap f = true ↔ f.Satisfiable := by
  rw [smallDecision,List.any_eq_true]
  constructor
  · rintro ⟨s,_,model⟩
    exact ⟨_,model⟩
  · rintro ⟨a,model⟩
    obtain ⟨s,hs,agree⟩ := TernaryTable.samples_complete fits (CNF.nodup_distinctVars f) a
    have same : f.eval (TernaryTable.assignment s) = f.eval a :=
      CNF.eval_congr fun v used => agree v (CNF.mem_distinctVars.mpr used)
    exact ⟨s,hs,same.trans model⟩

theorem smallDecision_poly (cap : Nat) : ComputableInPolyTime (smallDecision cap) C B := by
  let pool := (TernaryTable.samples_poly cap).comp (CNF.computableInPolyTime_distinctVars N)
  have eval : ComputableInPolyTime (fun p : CNF Nat × TernaryTable.Sample => p.1.eval (TernaryTable.assignment p.2))
      (encPair C Ns) B :=
    CNF.computableInPolyTime_eval (fst C Ns) (contains (fst (encPair C Ns) N).snd' (snd (encPair C Ns) N))
  exact anyWithInput (test := fun (f : CNF Nat) s => f.eval (TernaryTable.assignment s)) pool eval

def terminal (cap : Nat) (f : CNF Nat) : Option Bool :=
  if f.distinctVars.length ≤ cap then some (smallDecision cap f) else Orientation.decideHorn f

theorem terminal_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : terminal cap f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold terminal at hit
  split at hit
  · rename_i mild
    rw [← Option.some.inj hit]
    exact smallDecision_exact cap mild
  · exact ((Orientation.decideHorn_spec f b).mp hit).2

theorem terminal_poly (cap : Nat) : ComputableInPolyTime (terminal cap) C O := by
  let len := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  exact ((unary_le' len (const cap)).ite ((optionSome B).comp (smallDecision_poly cap))
    Orientation.decideHorn_poly).of_enc_eq (fun f => by simp [terminal,Function.comp_apply])

def inspect (cap : Nat) (f : CNF Nat) : Option Bool := (terminal cap (prepare f)).elim none (DemandTrim.accept f)

attribute [local irreducible] terminal prepare checked in
theorem inspect_exact {cap : Nat} {f : CNF Nat} {answer : Bool} (found : inspect cap f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases result : terminal cap (prepare f) with
  | none => simp [inspect,result] at found
  | some b =>
    have correct := (terminal_exact result).trans (prepare_project f)
    cases b
    · have no : ¬ f.Satisfiable := fun ⟨a,yes⟩ => Bool.false_ne_true (correct.mpr ⟨a,project_model yes⟩)
      have same : answer = false := by simpa [inspect,result,DemandTrim.accept] using found.symm
      simp [same,no]
    · by_cases ready : checked f = true
      · have same : answer = true := by simpa [inspect,result,DemandTrim.accept,ready] using found.symm
        rw [same]
        exact correct.trans (checked_sat ready)
      · simp [inspect,result,DemandTrim.accept,ready] at found

attribute [local irreducible] terminal prepare checked in
theorem inspect_poly (cap : Nat) : ComputableInPolyTime (inspect cap) C O := by
  let entered := (terminal_poly cap).comp prepare_poly
  let ok := checked_poly.comp (fst C B)
  let yes := ok.ite (const (encOut := O) (some true)) (const none)
  let no := const (encIn := encPair C B) (encOut := O) (some false)
  exact optionElimWithInput (body := fun f b => DemandTrim.accept f b) entered (const none) ((snd C B).ite yes no)

attribute [local irreducible] prepare checked smallDecision in
theorem inspect_small {cap : Nat} {f : CNF Nat} (ready : checked f = true)
    (fits : (prepare f).distinctVars.length ≤ cap) : (inspect cap f).isSome = true := by
  cases h : smallDecision cap (prepare f) <;> simp [inspect,terminal,fits,h,DemandTrim.accept,ready]

def solve (cap : Nat) (f : CNF Nat) : Option Bool := (inspect cap f).orElse (fun _ => LiveDemand.solve f)

attribute [local irreducible] inspect LiveDemand.solve in
theorem solve_exact {cap : Nat} {f : CNF Nat} {answer : Bool} (found : solve cap f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases h : inspect cap f with
  | none => exact LiveDemand.solve_exact (by simpa [solve,h] using found)
  | some b =>
    have same : b = answer := by simpa [solve,h] using found
    exact same ▸ inspect_exact h

attribute [local irreducible] inspect LiveDemand.solve in
theorem solve_extends {cap : Nat} {f : CNF Nat} {answer : Bool} (old : LiveDemand.solve f = some answer) :
    solve cap f = some answer := by
  cases h : inspect cap f with
  | none => simp [solve,h,old]
  | some b =>
    have same : b = answer := Bool.eq_iff_iff.mpr ((inspect_exact h).trans (LiveDemand.solve_exact old).symm)
    simp [solve,h,same]

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) C O :=
  BinaryTorsoPath.Mixed.orElse_poly (inspect_poly cap) LiveDemand.solve_poly

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient
