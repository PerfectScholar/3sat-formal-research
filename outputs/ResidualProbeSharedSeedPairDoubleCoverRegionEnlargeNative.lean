import ResidualProbeSharedSeedPairDoubleCoverRegionEnlarge

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Function

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev Z := encPair N (encPair Ns Ns)
private abbrev R := encPair N Z
private abbrev A := encPair R B
private abbrev S := encOption A

theorem zero_block_poly : ComputableInPolyTime zeroBlock Es (encOption Z) := by
  let g := fst Es E
  let p := snd Es E
  let size := unary_to_binary.comp ((length_list N).comp (vertices_poly.comp g))
  let test := beq p.snd' size
  let block := recovered_block_poly.comp (g.prod p.fst')
  have offer : ComputableInPolyTime (fun i : Edges × Price => zeroChoice i.1 i.2) (encPair Es E) (encOption Z) :=
    test.ite ((optionSome Z).comp block) (const none)
  have run := optionElimWithInput (body := zeroChoice) (cheapest_poly.comp prices_poly) (const none) offer
  exact run.of_enc_eq (fun g => by cases found : cheapest (prices g) <;> simp [zeroBlock,found])

theorem absorb_poly : ComputableInPolyTime (fun p : Block × Block => absorb p.1 p.2) (encPair Z Z) Z := by
  let old := fst Z Z
  let added := snd Z Z
  let sides := listAppend' old.snd'.fst' added.snd'.fst'
  let heads := listAppend' old.snd'.snd' added.snd'.snd'
  exact old.fst'.prod (sides.prod heads)

private theorem fill_active_poly : ComputableInPolyTime
    (fun p : Edges × (RegionPlan × Bool) => fillStep p.1 (some p.2)) (encPair Es A) S := by
  let ctx := fst (encPair Es A) Z
  let extra := snd (encPair Es A) Z
  let params := snd Es A
  let dropped := Components.drop_poly.comp ((fst Es A).prod params.fst'.snd'.snd'.snd')
  let find := zero_block_poly.comp dropped
  let keep := (optionSome A).comp (params.fst'.prod (const true))
  let joined := absorb_poly.comp (ctx.snd'.fst'.snd'.prod extra)
  let changePlan := ctx.snd'.fst'.fst'.prod joined
  let use := (optionSome A).comp (changePlan.prod (const false))
  have trial := optionElimWithInput (body := fun (p : Edges × (RegionPlan × Bool)) extra =>
    some ((p.2.1.1,absorb p.2.1.2 extra),false)) find keep use
  let done := (optionSome A).comp params
  exact (params.snd'.ite done trial).of_enc_eq (fun ⟨g,p,finished⟩ => by
    cases finished <;> cases found : zeroBlock (Pivot.drop g p.2.2.2) <;> simp [fillStep,found])

attribute [local irreducible] fillStep

theorem fill_step_poly : ComputableInPolyTime (fun p : Edges × FillState => fillStep p.1 p.2) (encPair Es S) S := by
  let context := fst (encPair Es S) A
  let someData := snd (encPair Es S) A
  have active : ComputableInPolyTime (fun p : (Edges × FillState) × (RegionPlan × Bool) =>
      fillStep p.1.1 (some p.2)) (encPair (encPair Es S) A) S :=
    fill_active_poly.comp (context.fst'.prod someData)
  have run := optionElimWithInput (body := fun (p : Edges × FillState) state => fillStep p.1 (some state))
    (snd Es S) (const none) active
  exact run.of_enc_eq (fun ⟨g,state⟩ => by cases state <;> simp [fillStep])

private theorem fill_start_poly : ComputableInPolyTime fillStart Es S :=
  optionMapWithInput (f := fun (_ : Edges) (p : RegionPlan) => (p,false)) plan_poly
    ((snd Es R).prod (const false))

private def fillBound (g : Edges) : Nat :=
  let names := (vertices g).length
  let bits := (Ns (vertices g)).length
  8*((N names).length+bits+names*(2*bits+1))+10

private theorem state_bound {g : Edges} {i : Nat} {s : FillState}
    (state : ((fillStep g)^[i]) (fillStart g) = s) : (S s).length ≤ fillBound g := by
  cases s with
  | none => simp [fillBound,encOption_none]
  | some a =>
    obtain ⟨p,done⟩ := a
    have valid := fill_state_valid state
    let names := (vertices g).length
    let bits := (Ns (vertices g)).length
    have name {v : Nat} (live : v ∈ vertices g) : (N v).length ≤ bits := length_le_encList_of_mem N live
    have lenI : p.2.2.1.length ≤ names := valid.sideUnique.length_le_of_subset valid.sideLive
    have lenH : p.2.2.2.length ≤ names := valid.headUnique.length_le_of_subset valid.headLive
    have dCap : p.1 ≤ names := by have len := valid.headLength; omega
    have anchorCap : (N p.2.1).length ≤ bits := name (valid.sideLive valid.anchor)
    have dBits : (N p.1).length ≤ (N names).length := length_encNat_mono dCap
    have sideBits : (Ns p.2.2.1).length ≤ names*(2*bits+1) :=
      (length_encList_le N _ (fun v used => name (valid.sideLive used))).trans (Nat.mul_le_mul_right _ lenI)
    have headBits : (Ns p.2.2.2).length ≤ names*(2*bits+1) :=
      (length_encList_le N _ (fun v used => name (valid.headLive used))).trans (Nat.mul_le_mul_right _ lenH)
    unfold S A R Z at ⊢
    simp only [encOption_some,List.length_cons,length_encPair,B,encBool_apply,List.length_nil]
    change _ ≤ 8*((N names).length+bits+names*(2*bits+1))+10
    omega

theorem fill_run_poly : ComputableInPolyTime fillRun Es S := by
  let count := (length_list N).comp vertices_poly
  let fuel := unary_add' count (const 1)
  have len : PolyBounded (fun g : Edges => (Es g).length) (fun g => (vertices g).length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using count.polyBounded_length
  have names := vertices_poly.polyBounded_length
  have labels := (unary_to_binary.comp count).polyBounded_length
  have envelope : PolyBounded (fun g : Edges => (Es g).length) fillBound := by
    unfold fillBound
    exact ((PolyBounded.const 8).mul
      ((labels.add names).add (len.mul (((PolyBounded.const 2).mul names).add (.const 1))))).add (.const 10)
  exact (iterateWith_spec (step := fillStep) id' fuel fill_start_poly fill_step_poly
    (fun g i now => ((fillStep g)^[i]) (fillStart g) = now)
    (fun _ => rfl)
    (fun g i now _ inv => by rw [iterate_succ_apply',inv])
    envelope (fun _ _ _ _ inv => state_bound inv)).1

theorem enlarged_plan_poly : ComputableInPolyTime enlargedPlan Es (encOption R) :=
  optionMapWithInput (f := fun (_ : Edges) (p : RegionPlan × Bool) => p.1) fill_run_poly (snd Es A).fst'

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
