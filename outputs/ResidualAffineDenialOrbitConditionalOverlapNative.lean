
import ResidualAffineDenialOrbitConditionalOverlap
import ResidualAffineDenialOrbitOrderedOverlapNative
import ResidualAffineCoverLeafNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ConditionalOverlap

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encEqn)
open AffineCoverLeaf (Query SAT)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev J := encPair G (encPair G D)
private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev W := encBits
private abbrev T := encPair G (encList W)
private abbrev Ts := encList T
private abbrev Tn := encPair U N
private abbrev TL := encList Tn
private abbrev O := encOption Tn
private abbrev Os := encList O
private abbrev S := encOption B

private theorem condition_poly : ComputableInPolyTime condition J Q :=
  (listAppend' (snd G (encPair G D)).fst' (fst G (encPair G D))).prod (snd G (encPair G D)).snd'

private theorem job_poly :
    ComputableInPolyTime (fun p : Query × Nat => job p.1 p.2) (encPair Q U) J := by
  let src := fst Q U
  let i := snd Q U
  exact src.fst'.prod ((listGetDWithInput src.snd' i []).prod (listTakeWithInput src.snd' i))

attribute [local irreducible] condition OrderedOverlap.matrix OrderedOverlap.compileBanks
  OrderedOverlap.precision OrderedOverlap.remainingMass in
theorem branch_poly : ComputableInPolyTime branch J O := by
  let C := encPair J Q
  let ctx := fst C Ts
  let tabs := snd C Ts
  let base := ctx.snd'.fst'
  let raw := ctx.fst'
  let d := raw.snd'.fst'
  let width := (length_list E).comp d
  let cap := OrderedOverlap.precision_poly.comp tabs
  let scale := AffineCoverLeaf.mass_poly.comp (width.prod (raw.fst'.prod d))
  let compute := OrderedOverlap.remainingMass_poly.comp (OrderedOverlap.matrix_poly.comp (base.prod tabs))
  let args := fst (encPair C Ts) N
  let n := snd (encPair C Ts) N
  let resume := (unary_add' (width.comp args) (cap.comp args)).prod (binary_mul' (scale.comp args) n)
  let yieldValue := optionMapWithInput
    (f := fun (p : (Job × Query) × List Table) k =>
      (p.1.1.2.1.length + OrderedOverlap.precision p.2,
        SmallCoverage.mass p.1.1.2.1.length (p.1.1.1,p.1.1.2.1) * k)) compute resume
  let withBanks := (id' (encIn := C)).prod (OrderedOverlap.compileBanks_poly.comp (snd J Q))
  let live := XORSAT.computableInPolyTime_solve.comp (snd J Q).fst'
  let step := live.ite (yieldValue.comp withBanks) (const (some (0,0)))
  exact step.comp ((id' (encIn := J)).prod condition_poly)

attribute [local irreducible] branch job in
private theorem attempts_poly : ComputableInPolyTime attempts Q Os :=
  mapWithInput (f := fun (q : Query) j => branch (job q j))
    (unary_range' ((length_list G).comp (snd G D))) (branch_poly.comp job_poly)

private theorem sumUnary_poly : ComputableInPolyTime (List.sum (α := Nat)) (encList U) U := by
  have size (xs : List Nat) : xs.sum ≤ (encList U xs).length := by
    rw [length_encList]
    induction xs with
    | nil => simp
    | cons n ns ih =>
      rw [List.sum_cons,List.map_cons,List.sum_cons]
      have h : (U n).length = n := by simp [encUnary_apply]
      omega
  have fold := foldl' (encA := U) (encL := encList U) (encB := U)
    (list := fun l => l) (init := fun _ => 0) (step := (· + ·))
    id' (const 0) unary_add (B := fun l => (encList U l).length) .self (fun l i _ => by
      simp only [← List.sum_eq_foldl_nat,encUnary_apply,List.length_replicate]
      apply Nat.le_trans _ (size l)
      calc
        (l.take i).sum ≤ (l.take i).sum + (l.drop i).sum := Nat.le_add_right _ _
        _ = l.sum := by rw [← List.sum_append,List.take_append_drop])
  simpa only [← List.sum_eq_foldl_nat,id_eq] using fold

private theorem commonExponent_poly : ComputableInPolyTime commonExponent TL U :=
  sumUnary_poly.comp (map (fst U N))

private theorem normalize_poly :
    ComputableInPolyTime (fun p : Nat × Dyadic => normalize p.1 p.2) (encPair U Tn) N :=
  binary_mul' (snd U Tn).snd' (binary_two_pow.comp (unary_sub' (fst U Tn) (snd U Tn).fst'))

attribute [local irreducible] commonExponent normalize in
private theorem decision_poly : ComputableInPolyTime decision TL B := by
  let C := encPair U TL
  let cap := fst U TL
  let contribution := normalize_poly.comp ((fst C Tn).fst'.prod (snd C Tn))
  let contributions := mapWithInput (f := fun (p : Nat × List Dyadic) x => normalize p.1 x)
    (snd U TL) contribution
  let compare := binary_lt' (binary_sum.comp contributions) (binary_two_pow.comp cap)
  exact compare.comp (commonExponent_poly.prod id')

attribute [local irreducible] decision in
private theorem collect_poly : ComputableInPolyTime collect Os S := by
  let test := allWithInput (test := fun (_ : List (Option Dyadic)) x => x.isSome) id'
    (optionIsSome (snd Os O))
  let val := optionGetDWithInput (id' (encIn := O)) (const (0,0))
  let complete := (optionSome B).comp (decision_poly.comp (map val))
  exact test.ite complete (const none)

attribute [local irreducible] collect attempts in
theorem run_poly : ComputableInPolyTime run Q S :=
  (XORSAT.computableInPolyTime_solve.comp (fst G D)).ite
    (collect_poly.comp attempts_poly) (const (some false))


def afterOrdered (q : Query) : Option Bool := (run q).orElse fun _ => Aligned.afterClosure q

def afterTwo (q : Query) : Option Bool := (OrderedOverlap.run q).orElse fun _ => afterOrdered q

def afterOne (q : Query) : Option Bool := (TwoKernels.run q).orElse fun _ => afterTwo q

def finish (q : Query) : Option Bool := (Cells.run q).orElse fun _ => afterOne q

private theorem orElse_exact {q : Query} {a c : Option Bool} {b : Bool}
    (left : ∀ {v}, a = some v → (v = true ↔ SAT q))
    (right : ∀ {v}, c = some v → (v = true ↔ SAT q))
    (hit : a.orElse (fun _ => c) = some b) : b = true ↔ SAT q := by
  cases a with
  | none => exact right hit
  | some v => exact left hit

theorem finish_exact {q : Query} {b : Bool} (hit : finish q = some b) : b = true ↔ SAT q := by
  exact orElse_exact Cells.run_exact
    (orElse_exact TwoKernels.run_exact
      (orElse_exact OrderedOverlap.run_exact
        (orElse_exact run_exact Aligned.afterClosure_exact))) hit

theorem finish_retains {q : Query} {b : Bool} (prior : OrderedOverlap.finish q = some b) :
    finish q = some b := by
  cases h1 : Cells.run q with
  | some v => simpa only [finish,OrderedOverlap.finish,h1,Option.orElse_some] using prior
  | none =>
    cases h2 : TwoKernels.run q with
    | some v =>
      simpa only [finish,afterOne,OrderedOverlap.finish,OrderedOverlap.afterOne,h1,h2,
        Option.orElse_none,Option.orElse_some] using prior
    | none =>
      cases h3 : OrderedOverlap.run q with
      | some v =>
        simpa only [finish,afterOne,afterTwo,OrderedOverlap.finish,OrderedOverlap.afterOne,
          OrderedOverlap.afterTwo,h1,h2,h3,Option.orElse_none,Option.orElse_some] using prior
      | none =>
        have prev : Aligned.afterClosure q = some b := by
          simpa only [OrderedOverlap.finish,OrderedOverlap.afterOne,OrderedOverlap.afterTwo,
            h1,h2,h3,Option.orElse_none] using prior
        cases result : run q with
        | none => simpa only [finish,afterOne,afterTwo,afterOrdered,h1,h2,h3,result,Option.orElse_none] using prev
        | some v =>
          have same : v = b :=
            Bool.eq_iff_iff.mpr ((run_exact result).trans (Aligned.afterClosure_exact prev).symm)
          simp only [finish,afterOne,afterTwo,afterOrdered,h1,h2,h3,result,Option.orElse_none,Option.orElse_some,same]

private theorem orElse_poly {a b : Query → Option Bool}
    (p : ComputableInPolyTime a Q S) (r : ComputableInPolyTime b Q S) :
    ComputableInPolyTime (fun q => (a q).orElse fun _ => b q) Q S := by
  let out := optionElimWithInput (body := fun (_ : Query) yes => some yes)
    p r ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun q => by cases a q <;> rfl

attribute [local irreducible] Cells.run TwoKernels.run OrderedOverlap.run run Aligned.afterClosure in
theorem finish_poly : ComputableInPolyTime finish Q S :=
  orElse_poly Cells.run_poly (orElse_poly TwoKernels.run_poly
    (orElse_poly OrderedOverlap.run_poly (orElse_poly run_poly Aligned.afterClosure_poly)))

#print axioms finish_exact
#print axioms finish_retains
#print axioms finish_poly

#print axioms branch_poly
#print axioms run_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ConditionalOverlap
