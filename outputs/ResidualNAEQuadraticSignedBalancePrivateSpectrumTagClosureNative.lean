import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagClosure
import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointShadowNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyRows TallyState encTallyRow encTallyRows encTallyState)
open Global (MaskState encMaskState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations encEqn)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
open JointShadow (Tags Form forms)
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encPair B B
private abbrev Ks := encList K
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev R := encPair T (encPair T Ks)
private abbrev Rs := encList R
private abbrev L := encPair G G
private abbrev X := encPair U S
private abbrev O := encOption B

theorem reports_poly : ComputableInPolyTime (fun z : Nat×TallyState=>reports z.1 z.2) X Rs := by
  let P := encPair T T
  have pairs : ComputableInPolyTime (fun z : Nat×TallyState=>CliqueBalance.pairs z.2.2) X (encList P) :=
    (CliqueBalance.pairs_poly T).comp (snd U S).snd'
  let row := snd X P
  let img := JointShadow.image_poly.comp ((fst X P).fst'.prod row)
  exact mapWithInput (f:=fun (z : Nat×TallyState) p=>(p.1,p.2,JointShadow.image z.1 p.1 p.2))
    pairs (row.fst'.prod (row.snd'.prod img))

theorem admitted_poly : ComputableInPolyTime (fun z : (Equations×Report)×Tags=>admitted z.1.1 z.1.2 z.2)
    (encPair (encPair G R) K) B := by
  let p := fst (encPair G R) K
  let b := snd (encPair G R) K
  let e1 := TallyAffine.equation_poly.comp (p.snd'.fst'.fst'.prod b.fst')
  let e2 := TallyAffine.equation_poly.comp (p.snd'.snd'.fst'.fst'.prod b.snd')
  exact XORSAT.computableInPolyTime_solve.comp (cons' e1 (cons' e2 p.fst'))

theorem filtered_poly : ComputableInPolyTime (fun z : Equations×Report=>filtered z.1 z.2) (encPair G R) Ks :=
  filterWithInput (test:=fun (z : Equations×Report) b=>admitted z.1 z.2 b) (snd G R).snd'.snd' admitted_poly

theorem offers_of_poly : ComputableInPolyTime (fun z : Equations×Report=>offersOf z.1 z.2) (encPair G R) G := by
  let p := snd G R
  let stage := p.fst'.prod (p.snd'.fst'.prod filtered_poly)
  let c := fst R K
  let args := c.fst'.prod (c.snd'.fst'.prod (c.snd'.snd'.prod (snd R K)))
  let finish := flatMapWithInput (f:=fun (p : Report) f=>JointShadow.formShadow p.1 p.2.1 p.2.2 f)
    (const (encOut:=Ks) forms) (JointShadow.form_shadow_poly.comp args)
  exact finish.comp stage

attribute [local irreducible] offersOf in
theorem offers_poly : ComputableInPolyTime (fun z : Equations×Reports=>offers z.1 z.2) (encPair G Rs) G := by
  have body : ComputableInPolyTime
      (fun z : (Equations×Reports)×Report=>offersOf z.1.1 z.2) (encPair (encPair G Rs) R) G :=
    offers_of_poly.comp ((fst (encPair G Rs) R).fst'.prod (snd (encPair G Rs) R))
  exact flatMapWithInput (encB:=E) (f:=fun (z : Equations×Reports) r=>offersOf z.1 r) (snd G Rs) body

theorem candidate_of_poly : ComputableInPolyTime candidateOf R G := by
  let p := fst R K
  let args := p.fst'.prod (p.snd'.fst'.prod (snd R K))
  let a := JointShadow.form_equation_poly.comp (args.prod (const false))
  let b := JointShadow.form_equation_poly.comp (args.prod (const true))
  exact flatMapWithInput (f:=fun (p : Report) f=>[JointShadow.formEquation p.1 p.2.1 f false,JointShadow.formEquation p.1 p.2.1 f true])
    (const (encOut:=Ks) forms) (cons' a (cons' b (const [])))

theorem candidates_poly : ComputableInPolyTime candidates Rs G := by
  exact flatMapWithInput (encB:=E) (f:=fun (_ : Reports) r=>candidateOf r) (id' (encIn:=Rs)) (candidate_of_poly.comp (snd Rs R))

attribute [local irreducible] offers in
theorem step_poly : ComputableInPolyTime (fun z : Reports×Ledger=>step z.1 z.2) (encPair Rs L) L := by
  let st := snd Rs L
  let live := offers_poly.comp (st.fst'.prod (fst Rs L))
  let A := encPair L G
  let ctx := fst A E
  let test := contains ctx.snd' (snd A E)
  let learn := filterWithInput (test:=fun (z : Ledger×Equations) e=>z.2.contains e) (fst L G).snd' test
  let remain := filterWithInput (test:=fun (z : Ledger×Equations) e=> !z.2.contains e) (fst L G).snd' (bool_not.comp test)
  exact ((listAppend' (fst L G).fst' learn).prod remain).comp (st.prod live)

def preparedClose (z : Reports×Equations) : Ledger :=
  (step z.1)^[(candidates z.1).length+1] (z.2,candidates z.1)

theorem storage_bound (rs : Reports) (g : Equations) (n : Nat) :
    (L ((step rs)^[n] (g,candidates rs))).length ≤ 2*((G g).length+(G (candidates rs)).length)+1 := by
  let out := (step rs)^[n] (g,candidates rs)
  have perm := iterate_partition rs (g,candidates rs) n
  have mass : (G (out.1++out.2)).length=(G (g++candidates rs)).length := by
    change (encList E _).length=(encList E _).length
    simp only [length_encList]
    exact (perm.map _).sum_eq
  have appendLen (a b : Equations) : (G (a++b)).length=(G a).length+(G b).length := by
    change (encList E _).length=(encList E _).length+(encList E _).length
    simp only [length_encList,List.map_append,List.sum_append]
  rw [appendLen,appendLen] at mass
  rw [length_encPair]
  change 2*(G out.1).length+1+(G out.2).length≤_
  omega

theorem prepared_close_poly : ComputableInPolyTime preparedClose (encPair Rs G) L := by
  let c := candidates_poly.comp (fst Rs G)
  let bound := ((PolyBounded.const 2).mul ((snd Rs G).polyBounded_length.add c.polyBounded_length)).add (.const 1)
  exact iterateWith (par:=Prod.fst) (step:=step) (fst Rs G)
    (unary_add' ((length_list E).comp c) (const 1)) ((snd Rs G).prod c) step_poly bound
    (fun z n _=>storage_bound z.1 z.2 n)

attribute [local irreducible] reports TallyShadow.shadow in
theorem close_poly : ComputableInPolyTime (fun z : Nat×TallyState=>close z.1 z.2) X L :=
  prepared_close_poly.comp (reports_poly.prod TallyShadow.shadow_poly)

theorem solve_poly : ComputableInPolyTime (fun z : Nat×TallyState=>solve z.1 z.2) X O := by
  let stage := (fst U S).prod (close_poly.fst'.prod (snd U S).snd')
  let A := encPair U (encPair G Ts)
  let src := fst A T
  let row := snd A T
  let args := src.fst'.prod (src.snd'.fst'.prod row)
  let keep := filterWithInput (test:=fun (q : Nat×Equations×TallyRows) r=> !TallyShadow.universal q.1 q.2.1 r)
    (snd U (encPair G Ts)).snd' (bool_not.comp (TallyShadow.universal_poly.comp args))
  let out := mapWithInput (f:=fun (q : Nat×Equations×TallyRows) r=>TallyShadow.shrink q.1 q.2.1 r) keep (TallyShadow.shrink_poly.comp args)
  exact TallyAffine.decide_affine_poly.comp (((snd U (encPair G Ts)).fst'.prod out).comp stage)

def solveMask (s : MaskState) : Option Bool := solve (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (s : MaskState) (b : Bool) (hit : solveMask s=some b) : b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact _ _ b (CombinedJoint.mask_run_valid s) hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly : ComputableInPolyTime solveMask encMaskState O :=
  solve_poly.comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (s : State) : Option Bool := solveMask (Global.reduce s)

theorem solve_bank_exact (s : State) (b : Bool) (hit : solveBank s=some b) : b=true↔∃ a,Models s a :=
  (solve_mask_exact (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly : ComputableInPolyTime solveBank (encPair XORSAT.encoding encBalances) O := solve_mask_poly.comp Global.reduce_poly

#print axioms reports_poly
#print axioms step_poly
#print axioms storage_bound
#print axioms close_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagClosure

