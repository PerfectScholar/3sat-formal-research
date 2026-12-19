import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseUnitStart
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitFiberNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev Row := encPair I Vs
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev C := encPair (encPair U Is) N
private abbrev CN := encPair C N
private abbrev Q := encPair CN Vs

theorem unit_fiber_start_radius_poly :
    ComputableInPolyTime (fun p : List Int×Nat=>unitFiberStartRadius p.1 p.2) (encPair Is N) Tab := by
  let A := encPair Is N
  let q := snd A I
  let r := intBin_natCast.comp (fst A I).snd'
  let interval := (intBin_neg.comp r).prod (intBin_add' r (const 1))
  let values := (beq q (const 0)).ite (cons' interval (const [])) (const [])
  exact mapWithInput (f := fun (p : List Int×Nat) (q : Int)=>
    (q,if q=0 then [(-(p.2:Int),(p.2:Int)+1)] else [])) (fst Is N)
    ((q.prod values).of_enc_eq (fun p=>by simp))

private def denseUnitStateBound (n : Nat) : Nat := n*(2*(2*n+1+n*(2*(3*(n+1)+1)+1))+1)+1

private theorem dense_unit_state_bound_poly : PolyBounded (fun p : (UnitFiberBudget×Nat)×List JointPoint=>(Q p).length)
    (fun p=>denseUnitStateBound (Q p).length) := by
  unfold denseUnitStateBound
  exact (PolyBounded.self.mul (((PolyBounded.const 2).mul
    ((((PolyBounded.const 2).mul .self).add (.const 1)).add
      (PolyBounded.self.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 3).mul (PolyBounded.self.add (.const 1))).add (.const 1))).add (.const 1))))).add (.const 1))).add (.const 1)

private theorem unit_fiber_update_keys (keys : List Int) (v : JointPoint) (table : UnitFiberTable) :
    (unitFiberUpdate keys v table).map Prod.fst=keys := by
  simp [unitFiberUpdate,unitFiberTable,List.map_map,Function.comp_def]

private theorem unit_fiber_update_length (keys : List Int) (v : JointPoint) (table : UnitFiberTable) :
    (unitFiberUpdate keys v table).length=keys.length := by simp [unitFiberUpdate,unitFiberTable]

private theorem bounded_unit_radius_step_growth (p : (UnitFiberBudget×Nat)×List JointPoint) (st : UnitFiberState) (v : JointPoint)
    (_ : v∈p.2.reverse) :
    (OT (boundedUnitFiberStep p.1.1 st v)).length≤(OT st).length+denseUnitStateBound (Q p).length := by
  let n := (Q p).length
  have b1 := (length_le_encPair_left (encPair U Is) N p.1.1).trans ((length_le_encPair_left C N p.1).trans (length_le_encPair_left CN Vs p))
  have cap : p.1.1.1.1≤n := by
    have h := (length_le_encPair_left U Is p.1.1.1).trans b1
    simpa only [encUnary_apply,List.length_replicate] using h
  have keyBits : (Is p.1.1.1.2).length≤n := (length_le_encPair_right U Is p.1.1.1).trans b1
  have count : p.1.1.1.2.length≤n := (length_le_length_encList I _).trans keyBits
  have lim : (N p.1.1.2).length≤n := (length_le_encPair_right (encPair U Is) N p.1.1).trans ((length_le_encPair_left C N p.1).trans (length_le_encPair_left CN Vs p))
  cases st with
  | none => simp [boundedUnitFiberStep,encOption_none]
  | some tab =>
    change (OT (if (unitFiberUpdate p.1.1.1.2 v tab).all (unitFiberGuard p.1.1.1.1 p.1.1.2) then
      some (unitFiberUpdate p.1.1.1.2 v tab) else none)).length≤_
    split
    next pass =>
      let out := unitFiberUpdate p.1.1.1.2 v tab
      have h : ∀ row∈out,row.2.length≤p.1.1.1.1 ∧ ∀ p'∈row.2,thickEndpointOK p.1.1.2 p'=true := by
        intro row mem
        simpa only [unitFiberGuard,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using List.all_eq_true.mp pass row mem
      have key (q : Int) (hq : q∈p.1.1.1.2) : (I q).length≤n := by
        have hit : (I q).length∈p.1.1.1.2.map (fun x=>(I x).length) := List.mem_map_of_mem hq
        exact ((List.single_le_sum (fun _ _=>Nat.zero_le _) _ hit).trans (sum_length_le_length_encList I _)).trans keyBits
      have endpoint (z : Int) (hz : z.natAbs≤p.1.1.2) : (I z).length≤n+1 := by
        have le := (length_encNat_mono hz).trans lim
        rw [length_encNat_eq_size] at le
        rw [length_encIntBin]
        omega
      have rowSize (row : Int×List FieldInterval) (mem : row∈out) :
          (Row row).length≤2*n+1+n*(2*(3*(n+1)+1)+1) := by
        have hkey : row.1∈p.1.1.1.2 := by
          have q := List.mem_map_of_mem mem (f:=Prod.fst)
          rwa [unit_fiber_update_keys] at q
        have qSize := key row.1 hkey
        have guard := h row mem
        have width (x : FieldInterval) (hx : x∈row.2) : (V x).length≤3*(n+1)+1 := by
          have both := guard.2 x hx
          simp only [thickEndpointOK,Bool.and_eq_true,decide_eq_true_eq] at both
          have a := endpoint x.1 both.1
          have b := endpoint x.2 both.2
          rw [length_encPair]
          omega
        have len : (Vs row.2).length≤n*(2*(3*(n+1)+1)+1) :=
          (length_encList_le V row.2 width).trans (Nat.mul_le_mul_right _ (guard.1.trans cap))
        rw [length_encPair]
        omega
      have len : out.length≤n := by rw [unit_fiber_update_length]; exact count
      have size := (length_encList_le Row out rowSize).trans (Nat.mul_le_mul_right _ len)
      change (Tab out).length≤n*(2*(2*n+1+n*(2*(3*(n+1)+1)+1))+1) at size
      rw [encOption_some,List.length_cons]
      change (Tab out).length+1≤(OT (some tab)).length+denseUnitStateBound n
      unfold denseUnitStateBound
      omega
    next => simp only [encOption_none,List.length_nil]; omega


theorem bounded_unit_fiber_run_radius_poly : ComputableInPolyTime boundedUnitFiberRunRadius Q OT := by
  let env := fst CN Vs
  let ctx := env.fst'
  let start := (optionSome Tab).comp (unit_fiber_start_radius_poly.comp (ctx.fst'.snd'.prod env.snd'))
  have run := foldlWith_of_bounded_growth (step := boundedUnitFiberStep) ctx
    ((listReverse V).comp (snd CN Vs)) start bounded_unit_fiber_step_poly dense_unit_state_bound_poly bounded_unit_radius_step_growth
  exact run.of_enc_eq (fun p=>by simp only [boundedUnitFiberRunRadius,List.foldr_eq_foldl_reverse,Function.comp_def])

#print axioms unit_fiber_start_radius_poly
#print axioms bounded_unit_fiber_run_radius_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
