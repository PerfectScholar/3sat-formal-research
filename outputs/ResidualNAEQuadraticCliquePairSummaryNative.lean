import ResidualNAEQuadraticCliquePairSummarySweep
import ResidualNAEQuadraticCliquePairBoundaryNative
import CslibFrontier.Computability.PolyTime.Int.ExactDiv

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary.Summary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1650000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Bs := encList Ws
private abbrev E := encEnergy
private abbrev Es := encList E
private abbrev M := encOption I
private abbrev R := encOption E
private abbrev O := encOption B
private abbrev P := encPair U K
private abbrev Q := encPair P Ws

private theorem encode_minima_poly : ComputableInPolyTime (fun x : Key × Int × Int => encodeMinima x.1 x.2.1 x.2.2)
    (encPair K (encPair I I)) E := by
  let key := fst K (encPair I I)
  let v := snd K (encPair I I)
  let halfSum := intBin_div' (intBin_add' v.fst' v.snd') (const 2)
  let halfDifference := intBin_div' (intBin_sub' v.fst' v.snd') (const 2)
  exact halfSum.prod (cons' (key.prod halfDifference) (const []))

attribute [local irreducible] localCost encodeMinima in
private theorem patch_poly : ComputableInPolyTime (fun x : (Nat × Key) × List Coupling => patch x.1.1 x.1.2 x.2) Q E := by
  let data := fst P Ws
  let rows := snd P Ws
  have same : ComputableInPolyTime (fun x : (Nat × Key) × List Coupling => localCost x.1.1 x.1.2 false x.2) Q M :=
    local_cost_poly.comp (data.prod ((const false).prod rows))
  have opp : ComputableInPolyTime (fun x : (Nat × Key) × List Coupling => localCost x.1.1 x.1.2 true x.2) Q M :=
    local_cost_poly.comp (data.prod ((const true).prod rows))
  let keep := (const (encOut := I) 0).prod rows
  let G := encPair Q I
  let x := (fst G I).fst'
  let u := (fst G I).snd'
  let v := snd G I
  have emit : ComputableInPolyTime (fun z : (((Nat × Key) × List Coupling) × Int) × Int =>
      encodeMinima z.1.1.1.2 z.1.2 z.2) (encPair G I) E :=
    encode_minima_poly.comp (x.fst'.snd'.prod (u.prod v))
  have right := optionElimWithInput (body := fun (z : ((Nat × Key) × List Coupling) × Int) (v : Int) =>
    encodeMinima z.1.1.2 z.2 v) (opp.comp (fst Q I)) (keep.comp (fst Q I)) emit
  have result := optionElimWithInput (body := fun (z : (Nat × Key) × List Coupling) (u : Int) =>
    (localCost z.1.1 z.1.2 true z.2).elim (0,z.2) (encodeMinima z.1.2 u)) same keep right
  refine result.of_enc_eq ?_
  intro x
  cases first : localCost x.1.1 x.1.2 false x.2 <;>
    cases second : localCost x.1.1 x.1.2 true x.2 <;> simp [patch,first,second]

attribute [local irreducible] pieces patch in
private theorem patches_poly : ComputableInPolyTime (fun x : (Nat × Key) × List Coupling => patches x.1.1 x.1.2 x.2) Q Es := by
  let data := fst P Ws
  let stage := pieces_poly.comp (data.snd'.prod (snd P Ws))
  have applyPatch : ComputableInPolyTime (fun z : ((Nat × Key) × List Coupling) × List Coupling =>
      patch z.1.1.1 z.1.1.2 z.2) (encPair Q Ws) E := patch_poly.comp ((fst Q Ws).fst'.prod (snd Q Ws))
  exact mapWithInput (f := fun (z : (Nat × Key) × List Coupling) ys => patch z.1.1 z.1.2 ys) stage applyPatch

private theorem assemble_poly : ComputableInPolyTime (fun x : Int × List Energy => assemble x.1 x.2) (encPair I Es) E := by
  let rs := snd I Es
  let constants := (map (fst I Ws)).comp rs
  have flat := flatMapWithInput (f := fun (_ : Int × List Energy) (r : Energy) => r.2) rs (snd (encPair I Es) E).snd'
  exact (intBin_sub' (fst I Es) (intBin_sum.comp constants)).prod flat

attribute [local irreducible] patches assemble in
private theorem raw_rewrite_poly : ComputableInPolyTime (fun x : (Nat × Energy) × Key => rawRewrite x.1.1 x.2 x.1.2)
    (encPair (encPair U E) K) E := by
  let x := fst (encPair U E) K
  let p := snd (encPair U E) K
  exact assemble_poly.comp (x.snd'.fst'.prod (patches_poly.comp ((x.fst'.prod p).prod x.snd'.snd')))

attribute [local irreducible] rawRewrite Budget.normalize in
private theorem rewrite_at_poly : ComputableInPolyTime (fun x : (Nat × Energy) × Key => rewriteAt x.1.1 x.1.2 x.2)
    (encPair (encPair U E) K) R := by
  let F := encPair U E
  let ready := normalize_poly.comp raw_rewrite_poly
  let G := encPair E E
  let out := fst E E
  let old := snd E E
  let shorter := binary_lt' ((length_list_binary W).comp out.snd') ((length_list_binary W).comp old.snd')
  have choose : ComputableInPolyTime (fun x : Energy × Energy => if x.1.2.length < x.2.2.length then some x.1 else none) G R :=
    shorter.ite_decide ((optionSome E).comp out) (const none)
  exact choose.comp (ready.prod (fst F K).snd')

attribute [local irreducible] rewriteAt candidates in
theorem next_poly : ComputableInPolyTime (fun x : Nat × Energy => next x.1 x.2) (encPair U E) R :=
  findSome_poly (offer := fun (x : Nat × Energy) p => rewriteAt x.1 x.2 p)
    (candidates_poly.comp (snd U E).snd') rewrite_at_poly

attribute [local irreducible] next in
private theorem step_poly : ComputableInPolyTime (fun x : Nat × Energy => step x.1 x.2) (encPair U E) E :=
  optionGetDWithInput next_poly (snd U E)

attribute [local irreducible] step Budget.normalize in
theorem close_poly : ComputableInPolyTime (fun x : Nat × Energy => close x.1 x.2) (encPair U E) E := by
  let e := snd U E
  let count := (length_list W).comp e.snd'
  exact iterateWith (par := Prod.fst) (step := step) (fst U E) count (normalize_poly.comp e) step_poly
    (bound := fun x : Nat × Energy => Budget.cap (E x.2).length) (Budget.cap_poly.comp e.polyBounded_length)
    (fun x i _ => by
      obtain ⟨mass,short,names⟩ := iterate_resources x.1 x.2 i
      have size := Budget.storage_bound mass short names
      simp only [encOption_some,List.length_cons] at size
      exact (Nat.le_succ _).trans size)

attribute [local irreducible] close PairBoundary.run in
theorem run_poly : ComputableInPolyTime (fun x : Nat × Energy => run x.1 x.2) (encPair U E) O := by
  let F := encPair U E
  have rest := PairBoundary.run_poly.comp ((fst U E).prod close_poly)
  have result := optionElimWithInput (body := fun (_ : Nat × Energy) (v : Bool) => some v) PairBoundary.run_poly rest
    ((optionSome B).comp (snd F B))
  exact result.of_enc_eq (fun x => by cases h : PairBoundary.run x.1 x.2 <;> simp [run,h])

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let F := encPair encCNF E
  have size : ComputableInPolyTime (fun x : CNF Nat => x.length) encCNF U := length_list _
  have call : ComputableInPolyTime (fun x : CNF Nat × Energy => run x.1.length x.2) F O :=
    run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms next_poly
#print axioms close_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary.Summary
