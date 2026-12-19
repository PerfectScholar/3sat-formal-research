import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitFiberBounded

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev Row := encPair I Vs
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev C := encPair (encPair U Is) N
private abbrev Q := encPair C Vs
private abbrev S := encPair (encPair C OT) V
private abbrev A := encPair (encPair Is V) Tab

theorem unit_fiber_lookup_poly :
    ComputableInPolyTime (fun p : UnitFiberTable×Int=>unitFiberLookup p.1 p.2) (encPair Tab I) Vs := by
  let T := encPair Tab I
  let find := findWithInput (test := fun (p : UnitFiberTable×Int) row=>row.1==p.2)
    (fst Tab I) (beq (snd T Row).fst' (fst T Row).snd')
  exact (optionElimWithInput (body := fun (_ : UnitFiberTable×Int) row=>row.2)
    find (const []) (snd T Row).snd').of_enc_eq (fun p=>by
      unfold unitFiberLookup
      cases p.1.find? (fun row=>row.1==p.2) <;> rfl)

theorem unit_fiber_start_poly : ComputableInPolyTime unitFiberStart Is Tab := by
  let q := snd Is I
  let entry := q.prod ((beq q (const 0)).ite (const (encOut:=Vs) [(0,1)]) (const []))
  exact mapWithInput (f := fun (_ : List Int) (q : Int)=>(q,if q=0 then [(0,1)] else []))
    (id' (encIn:=Is)) (entry.of_enc_eq (fun p=>by simp))

theorem unit_interval_shift_poly :
    ComputableInPolyTime (fun p : Int×List FieldInterval=>shiftFieldIntervals p.1 p.2) (encPair I Vs) Vs := by
  let T := encPair I Vs
  let w := (fst T V).fst'
  let item := snd T V
  exact mapWithInput (f := fun (p : Int×List FieldInterval) (r : FieldInterval)=>(r.1+p.1,r.2+p.1))
    (snd I Vs) ((intBin_add' item.fst' w).prod (intBin_add' item.snd' w))

theorem unit_fiber_update_poly :
    ComputableInPolyTime (fun p : (List Int×JointPoint)×UnitFiberTable=>unitFiberUpdate p.1.1 p.1.2 p.2) A Tab := by
  let ctx := fst A I
  let q := snd A I
  let v := ctx.fst'.snd'
  let table := ctx.snd'
  let same := unit_fiber_lookup_poly.comp (table.prod q)
  let plus := unit_fiber_lookup_poly.comp (table.prod (intBin_sub' q v.fst'))
  let minus := unit_fiber_lookup_poly.comp (table.prod (intBin_add' q v.fst'))
  let low := unit_interval_shift_poly.comp (v.snd'.prod plus)
  let high := unit_interval_shift_poly.comp ((intBin_neg.comp v.snd').prod minus)
  let merged := interval_normalize_poly.comp (listAppend' (listAppend' same low) high)
  exact mapWithInput (f := fun (p : (List Int×JointPoint)×UnitFiberTable) (q : Int)=>
    (q,normalizeFieldIntervals (unitFiberLookup p.2 q++
      shiftFieldIntervals p.1.2.2 (unitFiberLookup p.2 (q-p.1.2.1))++
      shiftFieldIntervals (-p.1.2.2) (unitFiberLookup p.2 (q+p.1.2.1)))))
    (fst (encPair Is V) Tab).fst' (q.prod merged)

theorem unit_fiber_guard_poly :
    ComputableInPolyTime (fun p : (Nat×Nat)×(Int×List FieldInterval)=>unitFiberGuard p.1.1 p.1.2 p.2)
      (encPair (encPair U N) Row) B := by
  let T := encPair (encPair U N) Row
  let ctx := fst T V
  let p := snd T V
  let all := allWithInput (test := fun (p : (Nat×Nat)×(Int×List FieldInterval)) (r : FieldInterval)=>thickEndpointOK p.1.2 r)
    (snd (encPair U N) Row).snd' (thick_endpoint_ok_poly.comp (ctx.fst'.snd'.prod p))
  let size := (length_list V).comp (snd (encPair U N) Row).snd'
  exact bool_and' (unary_le' size (fst (encPair U N) Row).fst') all

theorem bounded_unit_fiber_step_poly :
    ComputableInPolyTime (fun p : (UnitFiberBudget×UnitFiberState)×JointPoint=>boundedUnitFiberStep p.1.1 p.1.2 p.2)
      S OT := by
  let frame := fst S Tab
  let ctx := frame.fst'.fst'
  let out := unit_fiber_update_poly.comp ((ctx.fst'.snd'.prod frame.snd').prod (snd S Tab))
  let budget := ctx.fst'.fst'.prod ctx.snd'
  have guard := allWithInput (test := fun (p : ((UnitFiberBudget×UnitFiberState)×JointPoint)×UnitFiberTable)
      (row : Int×List FieldInterval)=>unitFiberGuard p.1.1.1.1.1 p.1.1.1.2 row) out
    (unit_fiber_guard_poly.comp ((budget.comp (fst (encPair S Tab) Row)).prod (snd (encPair S Tab) Row)))
  have body : ComputableInPolyTime (fun p : ((UnitFiberBudget×UnitFiberState)×JointPoint)×UnitFiberTable=>
      let out := unitFiberUpdate p.1.1.1.1.2 p.1.2 p.2
      if out.all (unitFiberGuard p.1.1.1.1.1 p.1.1.1.2) then some out else none)
      (encPair S Tab) OT := guard.ite ((optionSome Tab).comp out) (const none)
  exact (optionElimWithInput (body := fun (p : (UnitFiberBudget×UnitFiberState)×JointPoint) tab=>
      let out := unitFiberUpdate p.1.1.1.2 p.2 tab
      if out.all (unitFiberGuard p.1.1.1.1 p.1.1.2) then some out else none)
    (fst (encPair C OT) V).snd' (const none) body).of_enc_eq
    (fun p=>by cases p.1.2 <;> simp [boundedUnitFiberStep])

private def unitStateBound (n : Nat) : Nat := n*(2*(2*n+1+n*(2*(3*(n+1)+1)+1))+1)+1

private theorem unit_state_bound_poly : PolyBounded (fun p : UnitFiberBudget×List JointPoint=>(Q p).length)
    (fun p=>unitStateBound (Q p).length) := by
  unfold unitStateBound
  exact (PolyBounded.self.mul (((PolyBounded.const 2).mul
    ((((PolyBounded.const 2).mul .self).add (.const 1)).add
      (PolyBounded.self.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 3).mul (PolyBounded.self.add (.const 1))).add (.const 1))).add (.const 1))))).add (.const 1))).add (.const 1)

private theorem unit_fiber_update_keys (keys : List Int) (v : JointPoint) (table : UnitFiberTable) :
    (unitFiberUpdate keys v table).map Prod.fst=keys := by
  simp [unitFiberUpdate,unitFiberTable,List.map_map,Function.comp_def]

private theorem unit_fiber_update_length (keys : List Int) (v : JointPoint) (table : UnitFiberTable) :
    (unitFiberUpdate keys v table).length=keys.length := by simp [unitFiberUpdate,unitFiberTable]

private theorem bounded_unit_fiber_step_growth (p : UnitFiberBudget×List JointPoint) (st : UnitFiberState) (v : JointPoint)
    (_ : v∈p.2.reverse) :
    (OT (boundedUnitFiberStep p.1 st v)).length≤(OT st).length+unitStateBound (Q p).length := by
  let n := (Q p).length
  have b1 := (length_le_encPair_left (encPair U Is) N p.1).trans (length_le_encPair_left C Vs p)
  have cap : p.1.1.1≤n := by
    have h := (length_le_encPair_left U Is p.1.1).trans b1
    simpa only [encUnary_apply,List.length_replicate] using h
  have keyBits : (Is p.1.1.2).length≤n := (length_le_encPair_right U Is p.1.1).trans b1
  have count : p.1.1.2.length≤n := (length_le_length_encList I _).trans keyBits
  have lim : (N p.1.2).length≤n := (length_le_encPair_right (encPair U Is) N p.1).trans (length_le_encPair_left C Vs p)
  cases st with
  | none => simp [boundedUnitFiberStep,encOption_none]
  | some tab =>
    change (OT (if (unitFiberUpdate p.1.1.2 v tab).all (unitFiberGuard p.1.1.1 p.1.2) then
      some (unitFiberUpdate p.1.1.2 v tab) else none)).length≤_
    split
    next pass =>
      let out := unitFiberUpdate p.1.1.2 v tab
      have h : ∀ row∈out,row.2.length≤p.1.1.1 ∧ ∀ p'∈row.2,thickEndpointOK p.1.2 p'=true := by
        intro row mem
        simpa only [unitFiberGuard,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using List.all_eq_true.mp pass row mem
      have key (q : Int) (hq : q∈p.1.1.2) : (I q).length≤n := by
        have hit : (I q).length∈p.1.1.2.map (fun x=>(I x).length) := List.mem_map_of_mem hq
        exact ((List.single_le_sum (fun _ _=>Nat.zero_le _) _ hit).trans (sum_length_le_length_encList I _)).trans keyBits
      have endpoint (z : Int) (hz : z.natAbs≤p.1.2) : (I z).length≤n+1 := by
        have le := (length_encNat_mono hz).trans lim
        rw [length_encNat_eq_size] at le
        rw [length_encIntBin]
        omega
      have rowSize (row : Int×List FieldInterval) (mem : row∈out) :
          (Row row).length≤2*n+1+n*(2*(3*(n+1)+1)+1) := by
        have hkey : row.1∈p.1.1.2 := by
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
      change (Tab out).length+1≤(OT (some tab)).length+unitStateBound n
      unfold unitStateBound
      omega
    next => simp only [encOption_none,List.length_nil]; omega

theorem bounded_unit_fiber_run_poly : ComputableInPolyTime boundedUnitFiberRun Q OT := by
  let ctx := fst C Vs
  let start := (optionSome Tab).comp (unit_fiber_start_poly.comp ctx.fst'.snd')
  have run := foldlWith_of_bounded_growth (step := boundedUnitFiberStep) ctx
    ((listReverse V).comp (snd C Vs)) start bounded_unit_fiber_step_poly unit_state_bound_poly bounded_unit_fiber_step_growth
  exact run.of_enc_eq (fun p=>by simp only [boundedUnitFiberRun,List.foldr_eq_foldl_reverse,Function.comp_def])

#print axioms unit_fiber_update_poly
#print axioms bounded_unit_fiber_run_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
