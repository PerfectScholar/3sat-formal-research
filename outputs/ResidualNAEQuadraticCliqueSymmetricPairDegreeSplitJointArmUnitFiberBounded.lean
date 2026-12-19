import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitFiberIntervals
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFieldQueryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

abbrev UnitFiberBudget := (Nat×List Int)×Nat
abbrev UnitFiberState := Option UnitFiberTable

def unitFiberGuard (cap lim : Nat) (row : Int×List FieldInterval) : Bool :=
  decide (row.2.length≤cap) && row.2.all (thickEndpointOK lim)

def boundedUnitFiberStep (ctx : UnitFiberBudget) (st : UnitFiberState) (v : JointPoint) : UnitFiberState :=
  st.bind fun table=>
    let out := unitFiberUpdate ctx.1.2 v table
    if out.all (unitFiberGuard ctx.1.1 ctx.2) then some out else none

def boundedUnitFiberRun (p : UnitFiberBudget×List JointPoint) : UnitFiberState :=
  p.2.foldr (fun v st=>boundedUnitFiberStep p.1 st v) (some (unitFiberStart p.1.1.2))

theorem bounded_unit_fiber_sound {ctx : UnitFiberBudget} {vs : List JointPoint} {table : UnitFiberTable}
    (hit : boundedUnitFiberRun (ctx,vs)=some table) : table=unitFiberRun ctx.1.2 vs := by
  induction vs generalizing table with
  | nil => exact (Option.some.inj hit).symm
  | cons v vs ih =>
    change boundedUnitFiberStep ctx (boundedUnitFiberRun (ctx,vs)) v=some table at hit
    cases prev : boundedUnitFiberRun (ctx,vs) with
    | none => simp [boundedUnitFiberStep,prev] at hit
    | some old =>
      have e := ih prev
      by_cases guard : (unitFiberUpdate ctx.1.2 v old).all (unitFiberGuard ctx.1.1 ctx.2)=true
      · have eq : unitFiberUpdate ctx.1.2 v old=table := by simpa [boundedUnitFiberStep,prev,guard] using hit
        rw [← eq,e]
        rfl
      · simp [boundedUnitFiberStep,prev,guard] at hit

def UnitFiberPrefixBound (cap : Nat) (keys : List Int) : List JointPoint→Prop
  | [] => True
  | v::vs => (∀ row∈unitFiberRun keys (v::vs),row.2.length≤cap) ∧ UnitFiberPrefixBound cap keys vs

theorem bounded_unit_fiber_complete {ctx : UnitFiberBudget} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈ctx.1.2)
    (limit : jointRadius vs+1≤ctx.2) (width : UnitFiberPrefixBound ctx.1.1 ctx.1.2 vs) :
    boundedUnitFiberRun (ctx,vs)=some (unitFiberRun ctx.1.2 vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have sub : ∀ q∈fieldValues (vs.map Prod.fst),q∈ctx.1.2 := by
      intro q h
      exact cover q ((extend_values_mem v.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    have rad : jointRadius (v::vs)=max v.1.natAbs v.2.natAbs+jointRadius vs := rfl
    have tail := ih sub (by omega) width.2
    have guard : (unitFiberRun ctx.1.2 (v::vs)).all (unitFiberGuard ctx.1.1 ctx.2)=true := by
      apply List.all_eq_true.mpr
      intro row mem
      simp only [unitFiberGuard,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      refine ⟨width.1 row mem,?_⟩
      intro p hp
      have bounds := unit_fiber_endpoint_bound mem cover hp
      simp [thickEndpointOK,bounds.1.trans limit,bounds.2.trans limit]
    change boundedUnitFiberStep ctx (boundedUnitFiberRun (ctx,vs)) v=_
    rw [tail]
    change (unitFiberUpdate ctx.1.2 v (unitFiberRun ctx.1.2 vs)).all
      (unitFiberGuard ctx.1.1 ctx.2)=true at guard
    simp [boundedUnitFiberStep,unitFiberRun,guard]
theorem bounded_unit_fiber_exact {ctx : UnitFiberBudget} {vs : List JointPoint} {table : UnitFiberTable}
    (hit : boundedUnitFiberRun (ctx,vs)=some table)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈ctx.1.2) :
    ∀ q x,unitIntervalUnion (unitFiberLookup table q) x↔pointScore vs q x := by
  rw [bounded_unit_fiber_sound hit]
  exact unit_fiber_run_exact ctx.1.2 vs cover

theorem unit_fiber_controls :
    boundedUnitFiberRun (((1,[0]),1000000),(List.range 16).reverse.map (fun i=>((0:Int),((2^i:Nat):Int))))=
      some [(0,[(-65535,65536)])] ∧
    boundedUnitFiberRun (((1,[0]),10),[(0,2)])=none ∧
    boundedUnitFiberRun (((3,[0]),10),[(0,2)])=some [(0,[(-2,-1),(0,1),(2,3)])] := by decide

#print axioms bounded_unit_fiber_sound
#print axioms bounded_unit_fiber_complete
#print axioms bounded_unit_fiber_exact
#print axioms unit_fiber_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

