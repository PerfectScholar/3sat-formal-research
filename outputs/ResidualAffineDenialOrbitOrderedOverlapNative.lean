import ResidualAffineDenialOrbitOrderedOverlapBanks
import ResidualAffineDenialOrbitTwoKernelsNative
import ResidualAffineBinaryPacketsNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn encSystem)
open AffineCoverLeaf (Query SAT)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine
  (parallel_poly)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (present_poly)

set_option maxRecDepth 20500
set_option maxHeartbeats 4300000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev W := encBits
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev T := encPair G (encList W)
private abbrev Ts := encList T
private abbrev O := encOption N
private abbrev Os := encList O
private abbrev Ns := encList N
private abbrev Us := encList U
private abbrev M := encPair N (encPair Ns (encList Ns))
private abbrev J := encPair M U
private abbrev K := encPair J U
private abbrev P := encPair G Ts

theorem loss_poly : ComputableInPolyTime (fun p : Matrix × Nat => loss p.1 p.2) J N :=
  listGetDWithInput (fst M U).snd'.fst' (snd M U) 0

theorem pair_poly : ComputableInPolyTime (fun p : (Matrix × Nat) × Nat => pair p.1.1 p.1.2 p.2) K N := by
  let input := fst J U
  let row := listGetDWithInput input.fst'.snd'.snd' input.snd' ([] : List Nat)
  exact listGetDWithInput row (snd J U) 0

private theorem neighbours_poly :
    ComputableInPolyTime (fun p : Matrix × Nat => neighbours p.1 p.2) J Us :=
  filterWithInput (test := fun (p : Matrix × Nat) i => 0 < pair p.1 p.2 i)
    (unary_range' (snd M U)) (binary_lt' (const 0) pair_poly)

private theorem separated_poly :
    ComputableInPolyTime (fun p : Matrix × List Nat => separated p.1 p.2) (encPair M Us) B := by
  let S := encPair M Us
  let A := encPair S U
  let outer := fst A U
  let inner := snd A U
  let ij := outer.snd'
  let mk := outer.fst'.fst'.prod inner
  let mass := pair_poly.comp (mk.prod ij)
  let test := bool_not.comp (bool_and' (unary_lt' ij inner) (binary_lt' (const 0) mass))
  let allK := allWithInput
    (test := fun (p : (Matrix × List Nat) × Nat) k => !(p.2 < k && 0 < pair p.1.1 k p.2))
    (fst S U).snd' test
  exact allWithInput (test := fun (p : Matrix × List Nat) i =>
    p.2.all fun k => !(i < k && 0 < pair p.1 k i)) (snd M Us) allK

attribute [local irreducible] neighbours separated in
private theorem credit_poly :
    ComputableInPolyTime (fun p : Matrix × Nat => credit p.1 p.2) J O := by
  let S := encPair J Us
  let ctx := fst S U
  let xs := ctx.snd'
  let q := ctx.fst'
  let mass := pair_poly.comp (q.prod (snd S U))
  let own := loss_poly.comp q
  let whole := anyWithInput (test := fun (p : (Matrix × Nat) × List Nat) i =>
    pair p.1.1 p.1.2 i == loss p.1.1 p.1.2) (snd J Us) (beq mass own)
  let total := binary_sum.comp (mapWithInput
    (f := fun (p : (Matrix × Nat) × List Nat) i => pair p.1.1 p.1.2 i) (snd J Us) mass)
  let sep := separated_poly.comp (((fst J Us).fst').prod (snd J Us))
  let current := loss_poly.comp (fst J Us)
  let someN := optionSome N
  let dec := whole.ite (someN.comp current) (sep.ite (someN.comp total) (const none))
  exact dec.comp ((id' (encIn := J)).prod neighbours_poly)

attribute [local irreducible] credit in
private theorem audit_poly : ComputableInPolyTime audit M Os :=
  mapWithInput (f := fun (m : Matrix) i => credit m i)
    (unary_range' ((length_list N).comp (snd N _).fst')) credit_poly

attribute [local irreducible] audit in
theorem tally_poly : ComputableInPolyTime tally M (encOption B) := by
  let S := encPair M Os
  let bs := snd M Os
  let inp := fst M Os
  let all := allWithInput (test := fun (_ : Matrix × List (Option Nat)) o => o.isSome)
    bs (optionIsSome (snd S O))
  let credits := binary_sum.comp ((map (optionGetDWithInput (id' (encIn := O)) (const 0))).comp bs)
  let bound := binary_add' inp.fst' credits
  let losses := binary_sum.comp inp.snd'.fst'
  let out := all.ite ((optionSome B).comp (binary_lt' losses bound)) (const none)
  exact out.comp ((id' (encIn := M)).prod audit_poly)

attribute [local irreducible] audit in
theorem remainingMass_poly : ComputableInPolyTime remainingMass M O := by
  let S := encPair M Os
  let bs := snd M Os
  let inp := fst M Os
  let all := allWithInput (test := fun (_ : Matrix × List (Option Nat)) o => o.isSome)
    bs (optionIsSome (snd S O))
  let credits := binary_sum.comp ((map (optionGetDWithInput (id' (encIn := O)) (const 0))).comp bs)
  let bound := binary_add' inp.fst' credits
  let losses := binary_sum.comp inp.snd'.fst'
  let out := all.ite ((optionSome N).comp (binary_sub' bound losses)) (const none)
  exact out.comp ((id' (encIn := M)).prod audit_poly)

private theorem group_poly :
    ComputableInPolyTime (fun p : (Equations × List Equations) × Equations =>
      group p.1 p.1.2 p.2) (encPair Q G) Q := by
  let X := encPair Q G
  let src := fst X G
  let check := parallel_poly.comp
    ((listAppend' src.fst'.fst' src.snd').prod (listAppend' src.fst'.fst' (snd X G)))
  let filtered := filterWithInput (test := fun (p : Query × Equations) d =>
    Parallels.parallel (p.1.1 ++ p.2) (p.1.1 ++ d)) (fst Q G).snd' check
  exact (fst Q G).fst'.prod filtered

attribute [local irreducible] Cells.compile liveDenials in
private theorem attempts_poly : ComputableInPolyTime attempts Q (encList (encOption T)) := by
  let step := mapWithInput (f := fun (p : Query) pivot => Cells.compile (group p p.2 pivot))
    (snd G D) (Cells.compile_poly.comp group_poly)
  exact step.comp ((fst G D).prod Cells.liveDenials_poly)

attribute [local irreducible] attempts in
theorem compileBanks_poly : ComputableInPolyTime compileBanks Q Ts :=
  (AutarkyProfile.dedup_poly T).comp ((present_poly T).comp attempts_poly)

theorem precision_poly : ComputableInPolyTime precision Ts U := by
  let rows := (flatten E).comp (map (fst G (encList W)))
  let n := (length_list E).comp rows
  exact (unary_add' n n).of_enc_eq (fun tbl => by
    simp [precision, List.length_flatten, List.map_map, Function.comp_def, Nat.two_mul])

private theorem singleMass_poly :
    ComputableInPolyTime (fun p : (Nat × Equations) × Table => singleMass p.1.1 p.1.2 p.2)
      (encPair (encPair U G) T) N := by
  let param := fst (encPair U G) T
  let table := snd (encPair U G) T
  let unit := TwoKernels.weight_poly.comp (param.fst'.prod (param.snd'.prod table.fst'))
  exact binary_mul' (unary_to_binary.comp ((length_list W).comp table.snd')) unit

private theorem jointMass_poly :
    ComputableInPolyTime
      (fun p : ((Nat × Equations) × Table) × Table => jointMass p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair U G) T) T) N := by
  let ctx := fst (encPair (encPair U G) T) T
  let a := ctx.snd'
  let b := snd (encPair (encPair U G) T) T
  let both := listAppend' a.fst' b.fst'
  let unit := TwoKernels.weight_poly.comp (ctx.fst'.fst'.prod (ctx.fst'.snd'.prod both))
  let tags := TwoKernels.marked_poly.comp (ctx.fst'.snd'.prod (a.prod b))
  exact binary_mul' (TwoKernels.joined_poly.comp tags) unit

attribute [local irreducible] precision singleMass jointMass in
theorem matrix_poly :
    ComputableInPolyTime (fun p : Equations × List Table => matrix p.1 p.2) P M := by
  let S := encPair (encPair U G) Ts
  let data := (precision_poly.comp (snd G Ts)).prod (fst G Ts)
  let cap := binary_two_pow.comp (fst (encPair U G) Ts).fst'
  let each := fst S T
  let step := each.fst'.prod (snd S T)
  let counts := mapWithInput (f := fun (p : (Nat × Equations) × List Table) t =>
    singleMass p.1.1 p.1.2 t) (snd (encPair U G) Ts) (singleMass_poly.comp step)
  let row := mapWithInput (f := fun (p : ((Nat × Equations) × List Table) × Table) u =>
    jointMass p.1.1.1 p.1.1.2 p.2 u) each.snd'
    (jointMass_poly.comp ((step.comp (fst (encPair S T) T)).prod (snd (encPair S T) T)))
  let pairs := mapWithInput (f := fun (p : (Nat × Equations) × List Table) t =>
    p.2.map (jointMass p.1.1 p.1.2 t)) (snd (encPair U G) Ts) row
  exact (cap.prod (counts.prod pairs)).comp (data.prod (snd G Ts))

attribute [local irreducible] tally matrix compileBanks in
theorem run_poly : ComputableInPolyTime run Q (encOption B) := by
  let base := fst G D
  exact (XORSAT.computableInPolyTime_solve.comp base).ite
    (tally_poly.comp (matrix_poly.comp (base.prod compileBanks_poly))) (const (some false))


def afterTwo (q : Query) : Option Bool := (run q).orElse fun _ => Aligned.afterClosure q

def afterOne (q : Query) : Option Bool := (TwoKernels.run q).orElse fun _ => afterTwo q

def finish (q : Query) : Option Bool := (Cells.run q).orElse fun _ => afterOne q

theorem finish_exact {q : Query} {b : Bool} (hit : finish q = some b) : b = true ↔ SAT q := by
  cases h1 : Cells.run q with
  | some v =>
    have he : some v = some b := by simpa only [finish,h1,Option.orElse_some] using hit
    exact Cells.run_exact (h1.trans he)
  | none =>
    cases h2 : TwoKernels.run q with
    | some v =>
      have he : some v = some b := by simpa only [finish,h1,afterOne,h2,Option.orElse_none,Option.orElse_some] using hit
      exact TwoKernels.run_exact (h2.trans he)
    | none =>
      cases h3 : run q with
      | some v =>
        have he : some v = some b := by
          simpa only [finish,h1,afterOne,h2,afterTwo,h3,Option.orElse_none,Option.orElse_some] using hit
        exact run_exact (h3.trans he)
      | none =>
        exact Aligned.afterClosure_exact (by
          simpa only [finish,h1,afterOne,h2,afterTwo,h3,Option.orElse_none] using hit)

theorem finish_retains {q : Query} {b : Bool} (prior : TwoKernels.finish q = some b) :
    finish q = some b := by
  cases h1 : Cells.run q with
  | some v => simpa only [finish,TwoKernels.finish,h1,Option.orElse_some] using prior
  | none =>
    cases h2 : TwoKernels.run q with
    | some v =>
      simpa only [finish,afterOne,TwoKernels.finish,TwoKernels.afterOne,h1,h2,
        Option.orElse_none,Option.orElse_some] using prior
    | none =>
      have old : Aligned.afterClosure q = some b := by
        simpa only [TwoKernels.finish,TwoKernels.afterOne,h1,h2,Option.orElse_none] using prior
      cases h3 : run q with
      | none => simpa only [finish,afterOne,afterTwo,h1,h2,h3,Option.orElse_none] using old
      | some v =>
        have hv : v = b := Bool.eq_iff_iff.mpr ((run_exact h3).trans (Aligned.afterClosure_exact old).symm)
        simp only [finish,afterOne,afterTwo,h1,h2,h3,Option.orElse_none,Option.orElse_some,hv]

private theorem orElse_poly {a b : Query → Option Bool}
    (p : ComputableInPolyTime a Q (encOption B))
    (r : ComputableInPolyTime b Q (encOption B)) :
    ComputableInPolyTime (fun q => (a q).orElse fun _ => b q) Q (encOption B) := by
  let out := optionElimWithInput (body := fun (_ : Query) yes => some yes)
    p r ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun q => by cases a q <;> rfl

attribute [local irreducible] Cells.run TwoKernels.run run Aligned.afterClosure in
theorem finish_poly : ComputableInPolyTime finish Q (encOption B) :=
  orElse_poly Cells.run_poly
    (orElse_poly TwoKernels.run_poly (orElse_poly run_poly Aligned.afterClosure_poly))

#print axioms finish_exact
#print axioms finish_retains
#print axioms finish_poly

#print axioms compileBanks_poly
#print axioms matrix_poly
#print axioms remainingMass_poly
#print axioms run_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap
