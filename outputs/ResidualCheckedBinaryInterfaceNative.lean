import ResidualCheckedBinaryInterface
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.PinSummary.ExteriorScope.CheckedBinaryInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block Query)
open TwoNameComponentQuotient (Names localPass exterior_poly local_pass_poly blocks_poly)
open BinaryComponentInterface (inside forbid inside_poly candidates_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks
  (findSome_poly)

set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev KS := encList K
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encList (encPair R R)
private abbrev TS := encList T
private abbrev Q := encPair C K
private abbrev P := encPair K C
private abbrev Task := encPair U C
private abbrev Result := encOption C
private abbrev Verdict := encOption B

private abbrev AgreeInput := encPair (encPair K K) K

private theorem agrees_poly :
    ComputableInPolyTime (fun p : (Names × Names) × Names => agrees p.1.1 p.1.2 p.2)
      AgreeInput B := by
  let ctx := fst AgreeInput N
  let name := snd AgreeInput N
  exact allWithInput
    (test := fun (p : (Names × Names) × Names) v => p.1.2.contains v == p.2.contains v)
    (fst (encPair K K) K).fst' (beq (contains ctx.fst'.snd' name) (contains ctx.snd' name))

private abbrev PossibleInput := encPair (encPair K K) KS

private theorem possible_poly :
    ComputableInPolyTime (fun p : (Names × Names) × Patterns => possible p.1.1 p.1.2 p.2)
      PossibleInput B := by
  let ctx := fst PossibleInput K
  exact anyWithInput
    (test := fun (p : (Names × Names) × Patterns) r => agrees p.1.1 p.1.2 r)
    (snd (encPair K K) KS) (agrees_poly.comp (ctx.fst'.prod (snd PossibleInput K)))

private theorem forbid_poly :
    ComputableInPolyTime (fun p : Names × Names => forbid p.1 p.2) (encPair K K) R := by
  let ctx := fst (encPair K K) N
  let name := snd (encPair K K) N
  let sign := bool_not.comp (contains ctx.snd' name)
  exact mapWithInput (f := fun (p : Names × Names) v => (v,!(p.2.contains v)))
    (fst K K) (name.prod sign)

private abbrev EnvelopeInput := encPair K KS

private theorem forbidden_poly :
    ComputableInPolyTime (fun p : Names × Patterns => forbidden p.1 p.2) EnvelopeInput C := by
  let ctx := fst EnvelopeInput K
  let r := snd EnvelopeInput K
  let search := possible_poly.comp ((ctx.fst'.prod r).prod ctx.snd')
  let choices := interior_poly.comp ((const (encOut := U) 4).prod (fst K KS))
  let bad := filterWithInput (test := fun (p : Names × Patterns) r => !(possible p.1 r p.2))
    choices (bool_not.comp search)
  exact mapWithInput (f := fun (p : Names × Patterns) r => forbid p.1 r) bad
    (forbid_poly.comp (ctx.fst'.prod r))

theorem envelope_poly :
    ComputableInPolyTime (fun p : Names × Patterns => envelope p.1 p.2) EnvelopeInput C := by
  let scopes := (ConsequenceClosure.shortWords_poly N 2).comp (fst K KS)
  exact flatMapWithInput (f := fun (p : Names × Patterns) s => forbidden s p.2) scopes
    (forbidden_poly.comp ((snd EnvelopeInput K).prod (fst EnvelopeInput K).snd'))

theorem cost_poly : ComputableInPolyTime cost T N :=
  binary_two_pow.comp
    (unary_add' ((length_list N).comp inside_poly) ((length_list N).comp exterior_poly))

theorem work_poly : ComputableInPolyTime work TS N := binary_sum.comp (map cost_poly)

private theorem clause_eval_poly :
    ComputableInPolyTime (fun p : Names × Clause Nat => p.2.eval p.1.contains) (encPair K R) B := by
  let ctx := fst (encPair K R) L
  let lit := snd (encPair K R) L
  exact anyWithInput (test := fun (p : Names × Clause Nat) (l : Literal Nat) => l.eval p.1.contains)
    (snd K R) (beq (contains ctx.fst' lit.fst') lit.snd')

private theorem eval_poly :
    ComputableInPolyTime (fun p : Names × CNF Nat => p.2.eval p.1.contains) (encPair K C) B :=
  allWithInput (test := fun (p : Names × CNF Nat) c => Clause.eval p.1.contains c) (snd K C)
    (clause_eval_poly.comp ((fst (encPair K C) R).fst'.prod (snd (encPair K C) R)))

private abbrev BlockTask := encPair U T
private abbrev TableInput := encPair BlockTask KS

private theorem valid_rows_poly :
    ComputableInPolyTime (fun p : (Nat × Block) × Patterns => validRows p.1.1 p.1.2 p.2)
      TableInput KS := by
  let task := (fst TableInput K).fst'
  let row := snd TableInput K
  exact filterWithInput
    (test := fun (p : (Nat × Block) × Patterns) r => localPass p.1.1 r p.1.2)
    (snd BlockTask KS) (local_pass_poly.comp ((task.fst'.prod row).prod task.snd'))

private abbrev CheckInput := encPair (encPair K KS) KS
private abbrev ValidationInput := encPair CheckInput C

private theorem validate_poly :
    ComputableInPolyTime
      (fun p : ((Names × Patterns) × Patterns) × CNF Nat => validate p.1.1.1 p.1.1.2 p.1.2 p.2)
      ValidationInput B := by
  let ctx := fst ValidationInput K
  let row := snd ValidationInput K
  let pred := possible_poly.comp ((ctx.fst'.fst'.fst'.prod row).prod ctx.fst'.snd')
  let projected := eval_poly.comp (row.prod ctx.snd')
  exact allWithInput
    (test := fun (p : ((Names × Patterns) × Patterns) × CNF Nat) r =>
      p.2.eval r.contains == possible p.1.1.1 r p.1.2)
    (fst CheckInput C).fst'.snd' (beq projected pred)

theorem checked_poly :
    ComputableInPolyTime (fun p : Nat × Block => checked p.1 p.2) BlockTask Result := by
  let names := inside_poly.comp (snd U T)
  let full := interior_poly.comp ((fst U T).prod names)
  let table := valid_rows_poly.comp ((id' (encIn := BlockTask)).prod full)
  let inputs : ComputableInPolyTime
      (fun p : Nat × Block => ((inside p.2,interior p.1 (inside p.2)),
        validRows p.1 p.2 (interior p.1 (inside p.2)))) BlockTask CheckInput :=
    (names.prod full).prod table
  let result := envelope_poly.comp ((fst (encPair K KS) KS).fst'.prod (snd (encPair K KS) KS))
  let keep := (optionSome C).comp (snd CheckInput C)
  let verify := validate_poly.ite keep (const none)
  let fits := binary_le' (cost_poly.comp (snd U T)) (unary_to_binary.comp (fst U T))
  apply (fits.ite ((verify.comp ((id' (encIn := CheckInput)).prod result)).comp inputs)
    (const none)).of_enc_eq
  intro p
  simp only [checked,Function.comp_apply,decide_eq_true_eq]

private abbrev Answers := encList Result

theorem combine_poly : ComputableInPolyTime combine Answers Result := by
  let all := allWithInput (test := fun (_ : List (Option (CNF Nat))) e => e.isSome)
    (id' (encIn := Answers)) (optionIsSome (snd Answers Result))
  let cnf := flatMapWithInput
    (f := fun (_ : List (Option (CNF Nat))) e => e.getD [])
    (id' (encIn := Answers)) (optionGetDWithInput (snd Answers Result) (const (encOut := C) []))
  exact all.ite ((optionSome C).comp ((AutarkyProfile.dedup_poly R).comp cnf)) (const none)

private abbrev CutBlocks := encPair K TS
private abbrev PrepareInput := encPair U CutBlocks

theorem prepare_poly :
    ComputableInPolyTime (fun p : (Nat × CNF Nat) × Names => prepare p.1.1 (p.1.2,p.2))
      (encPair Task K) (encOption P) := by
  let old := fst Task K
  let cut := snd Task K
  let parts := blocks_poly.comp (old.snd'.prod cut)
  let input := old.fst'.prod (cut.prod parts)
  let bs := (snd U CutBlocks).snd'
  let cap := (fst PrepareInput T).fst'
  let checkedBlocks := mapWithInput (f := fun (p : Nat × (Names × List Block)) b => checked p.1 b)
    bs (checked_poly.comp (cap.prod (snd PrepareInput T)))
  let cnf := combine_poly.comp checkedBlocks
  let out := optionMapWithInput (f := fun (p : Nat × (Names × List Block)) e => (p.2.1,e)) cnf
    ((fst PrepareInput C).snd'.fst'.prod (snd PrepareInput C))
  let fits := binary_le' (work_poly.comp bs) (unary_to_binary.comp (fst U CutBlocks))
  apply ((fits.ite out (const none)).comp input).of_enc_eq
  intro p
  simp only [prepare,Function.comp_apply,decide_eq_true_eq]

theorem locate_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => locate p.1 p.2) Task (encOption P) :=
  findSome_poly (candidates_poly.comp (snd U C)) prepare_poly

attribute [local irreducible] locate in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  have action : ComputableInPolyTime (fun p : (Nat × CNF Nat) × Plan => TwoSAT.solve p.2.2)
      (encPair Task P) B := TwoSAT.computableInPolyTime_solve.comp (snd Task P).snd'
  exact optionMapWithInput (f := fun (_ : Nat × CNF Nat) p => TwoSAT.solve p.2) locate_poly action

theorem budget_poly : ComputableInPolyTime budget C U :=
  unary_mul' (const 4) TwoNameComponentQuotient.budget_poly

attribute [local irreducible] solveWith budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict := by
  let pack (f : CNF Nat) : Nat × CNF Nat := (budget f,f)
  have packed : ComputableInPolyTime pack C Task := budget_poly.prod (id' (encIn := C))
  have machine : ComputableInPolyTime ((fun p : Nat × CNF Nat => solveWith p.1 p.2) ∘ pack) C Verdict :=
    ComputableInPolyTime.comp solve_with_poly packed
  exact machine.of_enc_eq (fun _ => rfl)

theorem solve_exact {f : CNF Nat} {b : Bool} (got : solve f = some b) :
    b = true ↔ f.Satisfiable := solve_with_exact got

end CanonicalResidual.PinSummary.ExteriorScope.CheckedBinaryInterface
