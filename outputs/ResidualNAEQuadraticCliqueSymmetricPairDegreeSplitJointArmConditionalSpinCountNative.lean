import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalSpinCountBound
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberRangeNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Is := encList I
private abbrev Row := encPair I N
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev C := encPair Ds D
private abbrev K := encPair Is Ds
private abbrev Up := encPair (encPair K D) Tab
private abbrev Budget := encPair K N
private abbrev S := encPair (encPair Budget OT) D
private abbrev Run := encPair Budget Ds
private abbrev Q := encPair (encPair K Ds) I

theorem spin_allows_poly :
    ComputableInPolyTime (fun p : SpinConditions×(Nat×Int)=>spinAllows p.1 p.2.1 p.2.2) C B := by
  let env := fst C D
  let c := snd C D
  let test := bool_or' (bne c.fst' env.snd'.fst') (beq c.snd' env.snd'.snd')
  exact allWithInput (test := fun (p : SpinConditions×(Nat×Int)) c=>c.1!=p.2.1 || c.2==p.2.2)
    (fst Ds D) test

theorem count_branch_poly :
    ComputableInPolyTime (fun p : ((SpinConditions×(Nat×Int))×Int)×Nat=>
      countBranch p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair (encPair C I) N) N := by
  let env := fst (encPair C I) N
  let args := env.fst'
  let u := args.snd'.fst'
  let val := env.snd'
  let allow := spin_allows_poly.comp (args.fst'.prod (u.prod val))
  exact allow.ite (snd (encPair C I) N) (const 0)

theorem fiber_count_lookup_poly :
    ComputableInPolyTime (fun p : FiberCountTable×Int=>fiberCountLookup p.1 p.2) (encPair Tab I) N := by
  let P := encPair Tab I
  let env := fst P Row
  let row := snd P Row
  let found := findWithInput (test := fun (p : FiberCountTable×Int) e=>e.1==p.2)
    (fst Tab I) (beq row.fst' env.snd')
  exact (optionElimWithInput (body := fun (_ : FiberCountTable×Int) e=>e.2)
    found (const 0) row.snd').of_enc_eq (fun p=>by
      unfold fiberCountLookup
      cases p.1.find? (fun e=>e.1==p.2) <;> rfl)

theorem fiber_count_start_poly : ComputableInPolyTime fiberCountStart Is Tab := by
  let q := id' (encIn:=I)
  let value := (beq q (const 0)).ite (const (encOut:=N) 1) (const 0)
  exact (map (q.prod value)).of_enc_eq (fun p=>by simp [fiberCountStart,fiberCountTable])

theorem fiber_count_update_poly :
    ComputableInPolyTime (fun p : ((List Int×SpinConditions)×(Nat×Int))×FiberCountTable=>
      fiberCountUpdate p.1.1.1 p.1.1.2 p.1.2 p.2) Up Tab := by
  let env := fst Up I
  let q := snd Up I
  let old := env.snd'
  let d := env.fst'.snd'
  let cs := env.fst'.fst'.snd'
  let req := cs.prod d
  let same := fiber_count_lookup_poly.comp (old.prod q)
  let left := fiber_count_lookup_poly.comp (old.prod (intBin_sub' q d.snd'))
  let right := fiber_count_lookup_poly.comp (old.prod (intBin_add' q d.snd'))
  let b0 := count_branch_poly.comp ((req.prod (const 0)).prod same)
  let b1 := count_branch_poly.comp ((req.prod (const 1)).prod left)
  let b2 := count_branch_poly.comp ((req.prod (const (-1))).prod right)
  exact mapWithInput (f := fun (p : ((List Int×SpinConditions)×(Nat×Int))×FiberCountTable) q=>
    (q,countBranch p.1.1.2 p.1.2 0 (fiberCountLookup p.2 q)+
      countBranch p.1.1.2 p.1.2 1 (fiberCountLookup p.2 (q-p.1.2.2))+
      countBranch p.1.1.2 p.1.2 (-1) (fiberCountLookup p.2 (q+p.1.2.2))))
    (fst (encPair K D) Tab).fst'.fst' (q.prod (binary_add' (binary_add' b0 b1) b2))

theorem bounded_fiber_count_step_poly :
    ComputableInPolyTime (fun p : (FiberCountBudget×Option FiberCountTable)×(Nat×Int)=>
      boundedFiberCountStep p.1.1 p.1.2 p.2) S OT := by
  let env := fst S Tab
  let ctx := env.fst'.fst'
  let table := snd S Tab
  let d := env.snd'
  let out := fiber_count_update_poly.comp ((ctx.fst'.prod d).prod table)
  let lim := ctx.snd'
  let guard := allWithInput (test := fun (p : ((FiberCountBudget×Option FiberCountTable)×(Nat×Int))×FiberCountTable) row=>
    decide (row.2≤p.1.1.1.2)) out
    (binary_le' (snd (encPair S Tab) Row).snd' (lim.comp (fst (encPair S Tab) Row)))
  have body : ComputableInPolyTime (fun p : ((FiberCountBudget×Option FiberCountTable)×(Nat×Int))×FiberCountTable=>
      let out := fiberCountUpdate p.1.1.1.1.1 p.1.1.1.1.2 p.1.2 p.2
      if out.all (fun row=>decide (row.2≤p.1.1.1.2)) then some out else none) (encPair S Tab) OT :=
    guard.ite ((optionSome Tab).comp out) (const none)
  exact (optionElimWithInput (body := fun (p : (FiberCountBudget×Option FiberCountTable)×(Nat×Int)) tab=>
    let out := fiberCountUpdate p.1.1.1.1 p.1.1.1.2 p.2 tab
    if out.all (fun row=>decide (row.2≤p.1.1.2)) then some out else none)
    (fst (encPair Budget OT) D).snd' (const none) body).of_enc_eq
    (fun p=>by cases p.1.2 <;> simp [boundedFiberCountStep])

private def fiberCountStateBound (n : Nat) : Nat := n*(2*(3*n+1)+1)+1

private theorem fiber_count_state_bound_poly : PolyBounded
    (fun p : FiberCountBudget×Charges=>(Run p).length) (fun p=>fiberCountStateBound (Run p).length) := by
  unfold fiberCountStateBound
  exact (PolyBounded.self.mul (((PolyBounded.const 2).mul
    (((PolyBounded.const 3).mul PolyBounded.self).add (.const 1))).add (.const 1))).add (.const 1)

private theorem bounded_fiber_count_growth (p : FiberCountBudget×Charges) (st : Option FiberCountTable)
    (d : Nat×Int) (_ : d∈p.2.reverse) :
    (OT (boundedFiberCountStep p.1 st d)).length≤(OT st).length+fiberCountStateBound (Run p).length := by
  let n := (Run p).length
  have keysBits : (Is p.1.1.1).length≤n :=
    ((length_le_encPair_left Is Ds p.1.1).trans (length_le_encPair_left K N p.1)).trans
      (length_le_encPair_left Budget Ds p)
  have cnt : p.1.1.1.length≤n := (length_le_length_encList I _).trans keysBits
  have lim : (N p.1.2).length≤n :=
    (length_le_encPair_right K N p.1).trans (length_le_encPair_left Budget Ds p)
  cases st with
  | none => simp [boundedFiberCountStep,encOption_none]
  | some tab =>
    change (OT (if (fiberCountUpdate p.1.1.1 p.1.1.2 d tab).all (fun row=>decide (row.2≤p.1.2)) then
      some (fiberCountUpdate p.1.1.1 p.1.1.2 d tab) else none)).length≤_
    split
    next pass =>
      let out := fiberCountUpdate p.1.1.1 p.1.1.2 d tab
      have rowSize (row : Int×Nat) (mem : row∈out) : (Row row).length≤3*n+1 := by
        have key : row.1∈p.1.1.1 := by
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
          exact hq
        have keySize : (I row.1).length≤n := by
          have h : (I row.1).length∈p.1.1.1.map (fun x=>(I x).length) := List.mem_map_of_mem key
          exact ((List.single_le_sum (fun _ _=>Nat.zero_le _) _ h).trans (sum_length_le_length_encList I _)).trans keysBits
        have val : row.2≤p.1.2 := of_decide_eq_true (List.all_eq_true.mp pass row mem)
        have valSize : (N row.2).length≤n := (length_encNat_mono val).trans lim
        rw [length_encPair]
        omega
      have len : out.length≤n := by simpa [out,fiberCountUpdate,fiberCountTable] using cnt
      have size := (length_encList_le Row out rowSize).trans (Nat.mul_le_mul_right _ len)
      change (Tab out).length≤n*(2*(3*n+1)+1) at size
      rw [encOption_some,List.length_cons]
      change (Tab out).length+1≤(OT (some tab)).length+fiberCountStateBound n
      unfold fiberCountStateBound
      omega
    next => simp only [encOption_none,List.length_nil]; omega

theorem bounded_fiber_count_run_poly : ComputableInPolyTime boundedFiberCountRun Run OT := by
  let ctx := fst Budget Ds
  let start := (optionSome Tab).comp (fiber_count_start_poly.comp ctx.fst'.fst')
  have run := foldlWith_of_bounded_growth (step := boundedFiberCountStep) ctx
    ((listReverse D).comp (snd Budget Ds)) start bounded_fiber_count_step_poly
    fiber_count_state_bound_poly bounded_fiber_count_growth
  exact run.of_enc_eq (fun p=>by simp only [boundedFiberCountRun,List.foldr_eq_foldl_reverse,Function.comp_def])

theorem computed_fiber_count_poly :
    ComputableInPolyTime (fun p : ((List Int×SpinConditions)×Charges)×Int=>
      computedFiberCount p.1.1.1 p.1.1.2 p.1.2 p.2) Q N := by
  let ctx := fst (encPair K Ds) I
  let bs := ctx.snd'
  let lim := binary_pow' (const 3) ((length_list D).comp bs)
  let run := bounded_fiber_count_run_poly.comp ((ctx.fst'.prod lim).prod bs)
  let read := fiber_count_lookup_poly.comp ((snd Q Tab).prod (fst Q Tab).snd')
  exact (optionElimWithInput (body := fun (p : ((List Int×SpinConditions)×Charges)×Int) tab=>
    fiberCountLookup tab p.2) run (const 0) read).of_enc_eq (fun p=>by
      unfold computedFiberCount
      change N (((boundedFiberCountRun ((p.1.1,3^p.1.2.length),p.1.2)).map (fun t=>fiberCountLookup t p.2)).getD 0) =
        N ((boundedFiberCountRun ((p.1.1,3^p.1.2.length),p.1.2)).elim 0 (fun t=>fiberCountLookup t p.2))
      cases boundedFiberCountRun ((p.1.1,3^p.1.2.length),p.1.2) <;> rfl)

#print axioms fiber_count_update_poly
#print axioms bounded_fiber_count_run_poly
#print axioms computed_fiber_count_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
