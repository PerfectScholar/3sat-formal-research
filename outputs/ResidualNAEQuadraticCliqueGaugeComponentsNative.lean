import ResidualNAEQuadraticCliqueGaugeComponents
import ResidualNAEQuadraticCliqueGaugeNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.ComponentMinimum

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep rep_poly)
open Scaled (Factors)

set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Ns := encList N
private abbrev V := encPair N N
private abbrev Vs := encList V
private abbrev F := encPair N Vs
private abbrev E := encEnergy
private abbrev O := encOption B
private abbrev M := encOption I
private abbrev T := encPair N W
private abbrev Ts := encList T
private abbrev Ms := encList M

private theorem difference_poly : ComputableInPolyTime (fun p : Nat × Nat => difference p.1 p.2) V N := by
  let t := intBin_natCast.comp (fst N N)
  let s := intBin_natCast.comp (snd N N)
  exact intBin_natAbs.comp (intBin_sub' (intBin_mul' (const 2) s) t)

private theorem best_difference_poly : ComputableInPolyTime (fun q : List Nat × Nat => bestDifference q.1 q.2)
    (encPair Ns U) N := by
  let P := encPair Ns U
  let xs := fst Ns U
  let cap := snd Ns U
  let total := binary_sum.comp xs
  have bound : ComputableInPolyTime (fun p : List Nat × Nat => min p.1.sum p.2) P U :=
    (binary_min_unary' cap total).of_enc_eq (fun p => by simp [min_comm])
  have box : ComputableInPolyTime (fun p : List Nat × Nat => List.range (min p.1.sum p.2+1)) P Ns :=
    (unary_to_binary.map.comp (unary_range' (unary_add' bound (const 1)))).of_enc_eq (fun p => by simp)
  let reached := Scaled.reach_poly.comp (box.prod xs)
  let imbalances := mapWithInput (f := fun (p : List Nat × Nat) s => difference p.1.sum s) reached
    (difference_poly.comp ((total.comp (fst P N)).prod (snd P N)))
  exact foldl_of_bounded_growth (step := min) imbalances total (binary_min' (fst N N) (snd N N))
    (growth := 0) (fun before w => by simpa only [Nat.add_zero] using length_encNat_mono (min_le_left before w))

private theorem unscale_poly : ComputableInPolyTime (fun p : Nat × Int => unscale p.1 p.2) (encPair N I) I := by
  let x := snd N I
  let d := fst N I
  let mag := intBin_natCast.comp (binary_div' (intBin_natAbs.comp x) (binary_mul' (const 2) d))
  exact (intBin_le' (const 0) x).ite_decide mag (intBin_neg.comp mag)

private theorem positive_minimum_poly : ComputableInPolyTime (fun p : Nat × Factors => positiveMinimum p.1 p.2)
    (encPair U F) I := by
  let fs := snd U F
  let weights := (map (snd N N)).comp fs.snd'
  let best := intBin_natCast.comp (best_difference_poly.comp (weights.prod (fst U F)))
  let diag := intBin_natCast.comp (diagonal_poly.comp fs.snd')
  have value := unscale_poly.comp (fs.fst'.prod (intBin_sub' (intBin_mul' best best) diag))
  exact value.of_enc_eq (fun p => by simp [positiveMinimum,pow_two])

attribute [local irreducible] Gauge.switchable Scaled.recoverOn liveNames

private theorem minimize_found_poly : ComputableInPolyTime (fun p : Nat × Factors =>
    let cap := Scaled.limit p.1 p.2.2.length
    if (p.2.2.map Prod.snd).sum ≤ cap then some (positiveMinimum cap p.2) else none) (encPair U F) M := by
  let fs := snd U F
  let weights := (map (snd N N)).comp fs.snd'
  let cap := Scaled.limit_poly.comp ((fst U F).prod ((length_list V).comp fs.snd'))
  let yes := binary_le' (binary_sum.comp weights) (unary_to_binary.comp cap)
  let value := positive_minimum_poly.comp (cap.prod fs)
  exact yes.ite_decide ((optionSome I).comp value) (const none)

theorem minimize_poly : ComputableInPolyTime (fun p : Nat × List Coupling => minimize p.1 p.2) (encPair U Ws) M := by
  let P := encPair U Ws
  let es := snd U Ws
  let negative := Gauge.switchable_poly.comp ((const true).prod es)
  let positive := Gauge.switchable_poly.comp ((const false).prod es)
  let minimum := (optionSome I).comp (Budget.floor_poly.comp es)
  have proposal : ComputableInPolyTime (fun p : Nat × List Coupling =>
      Scaled.recoverOn (Gauge.magnitudes p.2) (liveNames p.2)) P (encOption F) := by
    have machine := Scaled.live_recovery_poly.comp (Gauge.magnitudes_poly.comp es)
    exact machine.of_enc_eq (fun p => by simp [Function.comp_def])
  let found := minimize_found_poly.comp ((fst P F).fst'.prod (snd P F))
  have raw := optionElimWithInput (body := fun (p : Nat × List Coupling) (fs : Factors) =>
    let cap := Scaled.limit p.1 fs.2.length
    if (fs.2.map Prod.snd).sum ≤ cap then some (positiveMinimum cap fs) else none) proposal (const none) found
  have fallback : ComputableInPolyTime (fun p : Nat × List Coupling =>
      (Scaled.recoverOn (Gauge.magnitudes p.2) (liveNames p.2)).bind (fun fs =>
        let cap := Scaled.limit p.1 fs.2.length
        if (fs.2.map Prod.snd).sum ≤ cap then some (positiveMinimum cap fs) else none)) P M :=
    raw.of_enc_eq (fun p => by cases Scaled.recoverOn (Gauge.magnitudes p.2) (liveNames p.2) <;> rfl)
  exact negative.ite minimum (positive.ite fallback (const none))

attribute [local irreducible] rep in
private theorem annotate_poly : ComputableInPolyTime annotate Ws Ts := by
  let K := encPair Ns (encList encKey)
  let P := encPair K Ws
  let C := encPair P W
  let r := snd P W
  have root : ComputableInPolyTime (fun p : ((List Nat × List Key) × List Coupling) × Coupling =>
      rep p.1.1.1 p.1.1.2 p.2.1.1) C N := rep_poly.comp ((fst P W).fst'.prod r.fst'.fst')
  have record : ComputableInPolyTime (fun p : ((List Nat × List Key) × List Coupling) × Coupling =>
      (rep p.1.1.1 p.1.1.2 p.2.1.1,p.2)) C T := root.prod r
  have attach := mapWithInput (f := fun (p : (List Nat × List Key) × List Coupling) (r : Coupling) =>
    (rep p.1.1 p.1.2 r.1.1,r)) (snd K Ws) record
  exact attach.comp ((live_poly.prod (map (fst encKey I))).prod id')

theorem groups_poly : ComputableInPolyTime groups Ts Ns := by
  let tags := (map (fst N W)).comp (id' (encIn := Ts))
  exact eraseDupsByWithInput (r := fun (_ : Tagged) x y => x == y) tags
    (beq (fst (encPair Ts N) N).snd' (snd (encPair Ts N) N))

theorem piece_poly : ComputableInPolyTime (fun p : Tagged × Nat => piece p.1 p.2) (encPair Ts N) Ws := by
  let P := encPair Ts N
  let matchKey := beq (snd P T).fst' (fst P T).snd'
  let matching := filterWithInput (test := fun (p : Tagged × Nat) r => r.1 == p.2) (fst Ts N) matchKey
  exact (map (snd N W)).comp matching

theorem sum_answers_poly : ComputableInPolyTime sumAnswers Ms M := by
  let s := snd Ms M
  have isPresent := optionElimWithInput (body := fun (_ : List (Option Int) × Option Int) (_ : Int) => true)
      s (const (encOut := B) false) (const (encOut := B) true)
  have check : ComputableInPolyTime (fun p : List (Option Int) × Option Int => p.2.isSome) (encPair Ms M) B :=
    isPresent.of_enc_eq (fun p => by cases p.2 <;> rfl)
  have read := optionElimWithInput (body := fun (_ : List (Option Int) × Option Int) (v : Int) => v)
      s (const 0) (snd (encPair Ms M) I)
  have value : ComputableInPolyTime (fun p : List (Option Int) × Option Int => p.2.getD 0) (encPair Ms M) I :=
    read.of_enc_eq (fun p => by cases p.2 <;> rfl)
  let ok := allWithInput (test := fun (_ : List (Option Int)) v => v.isSome) id' check
  let values := mapWithInput (f := fun (_ : List (Option Int)) v => v.getD 0) id' value
  exact ok.ite ((optionSome I).comp (intBin_sum.comp values)) (const none)

theorem component_minimum_poly : ComputableInPolyTime (fun p : Nat × List Coupling => componentMinimum p.1 p.2)
    (encPair U Ws) M := by
  let P := encPair U Ts
  let ctx := fst P N
  let k := snd P N
  let piece := piece_poly.comp (ctx.snd'.prod k)
  let attempt := minimize_poly.comp (ctx.fst'.prod piece)
  let minima := mapWithInput (f := fun (p : Nat × Tagged) k => minimize p.1 (ComponentMinimum.piece p.2 k))
    (groups_poly.comp (snd U Ts)) attempt
  exact (sum_answers_poly.comp minima).comp ((fst U Ws).prod (annotate_poly.comp (snd U Ws)))

attribute [local irreducible] componentMinimum in
theorem fast_canonical_poly : ComputableInPolyTime (fun p : Nat × Energy => fastCanonical p.1 p.2) (encPair U E) O := by
  let P := encPair U E
  let e := snd U E
  have optimum : ComputableInPolyTime (fun p : Nat × Energy => componentMinimum p.1 p.2.2) P M :=
    component_minimum_poly.comp ((fst U E).prod e.snd')
  let compare := (optionSome B).comp (intBin_le' (snd P I) (fst P I).snd'.fst')
  have raw := optionElimWithInput (body := fun p : (Nat × Energy) =>
    fun v : Int => some (decide (v ≤ p.2.1))) optimum (const none) compare
  exact raw.of_enc_eq (fun p => by unfold fastCanonical; cases componentMinimum p.1 p.2.2 <;> rfl)

attribute [local irreducible] fastCanonical in
theorem fast_poly : ComputableInPolyTime (fun p : Nat × Energy => fast p.1 p.2) (encPair U E) O :=
  fast_canonical_poly.comp ((fst U E).prod (normalize_poly.comp (snd U E)))

theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let P := encPair encCNF E
  let e := snd encCNF E
  have size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let initial := fast_poly.comp ((size.comp (fst encCNF E)).prod e)
  let remainder := (Recover.run_poly 1).comp e
  have ordered := optionElimWithInput (body := fun (_ : CNF Nat × Energy) b => some b)
    initial remainder ((optionSome B).comp (snd P B))
  have dispatch : ComputableInPolyTime (fun p : CNF Nat × Energy =>
      (fast p.1.length p.2).orElse (fun _ => Recover.run 1 p.2)) P O :=
    ordered.of_enc_eq (fun p => by cases h : fast p.1.length p.2 <;> simp [h])
  have raw := optionElimWithInput (body := fun (f : CNF Nat) e =>
    (fast f.length e).orElse (fun _ => Recover.run 1 e)) compile_poly (const none) dispatch
  exact raw.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms minimize_poly
#print axioms component_minimum_poly
#print axioms fast_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.ComponentMinimum
