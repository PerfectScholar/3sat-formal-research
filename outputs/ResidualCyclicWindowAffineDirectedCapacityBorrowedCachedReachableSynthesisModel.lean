import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open GuardImplicationTable (Oracle)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def setBit (o : Oracle) (ps : Clause Nat) (v : Nat) : Clause Nat :=
  (v,!Shared.extend o (v,false) ps) :: ps

def readBit (ps : Clause Nat) (v : Nat) : Bool := ps.contains (v,true)

/-- Read a model of a binary formula from one implication table. -/
def chooseModel (f : CNF Nat) : Option (Clause Nat) :=
  let o := GuardImplicationTable.build f
  if o.1 then none else some (f.distinctVars.foldl (setBit o) [])

private theorem set_bit_extendable {f : CNF Nat} (width : Binary f) {ps : Clause Nat}
    (old : viable f ps = true) (v : Nat) :
    viable f (setBit (GuardImplicationTable.build f) ps v) = true := by
  unfold setBit
  cases test : Shared.extend (GuardImplicationTable.build f) (v,false) ps with
  | true =>
    simp only [Bool.not_true]
    exact (Shared.extend_exact width old).symm.trans test
  | false =>
    have impossible : viable f ((v,false) :: ps) = false :=
      (Shared.extend_exact width old).symm.trans test
    obtain ⟨a,body,kept⟩ := (viable_exact width ps).mp old
    have on : a v = true := Bool.eq_true_of_not_eq_false fun off => by
      have yes := (viable_exact width ((v,false) :: ps)).mpr
        ⟨a,body,fun l used => (List.mem_cons.mp used).elim (fun h => h ▸ off) (kept l)⟩
      exact Bool.false_ne_true (impossible.symm.trans yes)
    simp only [Bool.not_false]
    exact (viable_exact width ((v,true) :: ps)).mpr
      ⟨a,body,fun l used => (List.mem_cons.mp used).elim (fun h => h ▸ on) (kept l)⟩

private theorem staged_model {f : CNF Nat} (width : Binary f) (todo : List Nat) (ps : Clause Nat)
    (old : viable f ps = true) :
    let done := todo.foldl (setBit (GuardImplicationTable.build f)) ps
    viable f done = true ∧ ps ⊆ done ∧ ∀ v ∈ todo, ∃ b : Bool, (v,b) ∈ done := by
  induction todo generalizing ps with
  | nil => exact ⟨old,fun _ h => h,fun _ h => (List.not_mem_nil h).elim⟩
  | cons v rest ih =>
    obtain ⟨viable,stays,found⟩ :=
      ih (setBit (GuardImplicationTable.build f) ps v) (set_bit_extendable width old v)
    refine ⟨viable,fun l h => stays (List.mem_cons_of_mem _ h),?_⟩
    intro w seen
    rcases List.mem_cons.mp seen with rfl | past
    · exact ⟨_,stays List.mem_cons_self⟩
    · exact found w past

theorem choose_model_sound {f : CNF Nat} (width : Binary f) {ps : Clause Nat}
    (hit : chooseModel f = some ps) : f.eval (readBit ps) = true := by
  by_cases dead : (GuardImplicationTable.build f).1 = true
  · simp only [chooseModel,dead,ite_true,reduceCtorEq] at hit
  · have prefs : f.distinctVars.foldl (setBit (GuardImplicationTable.build f)) [] = ps := by
      have live : (GuardImplicationTable.build f).1 = false := Bool.eq_false_iff.mpr dead
      exact Option.some.inj (by simpa only [chooseModel,live,ite_false,Bool.false_eq_true] using hit)
    have live : f.Satisfiable := by
      by_contra no
      exact dead ((GuardImplicationTable.conflict_exact width).mpr no)
    obtain ⟨a,body⟩ := live
    have empty : viable f [] = true := (viable_exact width []).mpr
      ⟨a,body,fun _ h => (List.not_mem_nil h).elim⟩
    have full := staged_model width f.distinctVars [] empty
    change viable f (f.distinctVars.foldl (setBit (GuardImplicationTable.build f)) []) = true ∧
      [] ⊆ (f.distinctVars.foldl (setBit (GuardImplicationTable.build f)) []) ∧
      (∀ v ∈ f.distinctVars, ∃ b : Bool, (v,b) ∈ f.distinctVars.foldl
        (setBit (GuardImplicationTable.build f)) []) at full
    rw [prefs] at full
    obtain ⟨model,hf,reads⟩ := (viable_exact width ps).mp full.1
    have agrees (v : Nat) (used : v ∈ f.vars) : readBit ps v = model v := by
      obtain ⟨b,known⟩ := full.2.2 v (CNF.mem_distinctVars.mpr used)
      cases b
      · have off := reads (v,false) known
        rw [off]
        apply Bool.eq_false_iff.mpr
        intro on
        have y := reads (v,true) (List.contains_iff_mem.mp on)
        simp [off] at y
      · rw [reads (v,true) known]
        exact List.contains_iff_mem.mpr known
    rw [CNF.eval_congr agrees]
    exact hf

theorem choose_model_exists {f : CNF Nat} (width : Binary f) (yes : f.Satisfiable) :
    ∃ ps, chooseModel f = some ps := by
  have live : (GuardImplicationTable.build f).1 = false := Bool.eq_false_iff.mpr fun hit =>
    (GuardImplicationTable.conflict_exact width).mp hit yes
  refine ⟨f.distinctVars.foldl (setBit (GuardImplicationTable.build f)) [],?_⟩
  simp only [chooseModel,live,Bool.false_eq_true,ite_false]

#print axioms choose_model_sound
#print axioms choose_model_exists

open ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

private abbrev O := GuardImplicationTable.encOracle
private abbrev F := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow

attribute [local irreducible] Shared.extend in
private theorem set_bit_poly :
    ComputableInPolyTime (fun p : (Oracle × Clause Nat) × Nat => setBit p.1.1 p.1.2 p.2)
      (encPair (encPair O R) N) R := by
  let head := fst (encPair O R) N
  let v := snd (encPair O R) N
  let test := Shared.extend_poly.comp ((head.fst'.prod (v.prod (const false))).prod head.snd')
  exact cons' (v.prod (bool_not.comp test)) head.snd'

theorem read_bit_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => readBit p.1 p.2)
    (encPair R N) B :=
  contains (fst R N) ((snd R N).prod (const true))

private theorem step_growth (f : CNF Nat) (bits : Clause Nat) (v : Nat) (used : v ∈ f.distinctVars) :
    (R (setBit (GuardImplicationTable.build f) bits v)).length ≤ (R bits).length +
      2 * (encList N f.distinctVars).length + 6 := by
  have b := length_encList_sublist N (List.singleton_sublist.mpr used)
  unfold setBit
  simp only [R,N,BatchBinary.encRow,BatchBinary.encLit,length_encList,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,length_encPair,encBool_apply,List.length_singleton] at b ⊢
  omega

attribute [local irreducible] setBit GuardImplicationTable.build in
theorem choose_model_poly : ComputableInPolyTime chooseModel F (encOption R) := by
  let names := CNF.computableInPolyTime_distinctVars N
  let ready := GuardImplicationTable.build_poly
  have grow (f : CNF Nat) (bits : Clause Nat) (v : Nat) (used : v ∈ f.distinctVars) :
      (R (setBit (GuardImplicationTable.build f) bits v)).length ≤ (R bits).length +
        (2 * (encList N f.distinctVars).length + 6) :=
    (step_growth f bits v used).trans (by omega)
  have size : PolyBounded (fun f : CNF Nat => (F f).length)
      (fun f => 2 * (encList N f.distinctVars).length + 6) :=
    ((PolyBounded.const 2).mul names.polyBounded_length).add (.const 6)
  let run := foldlWith_of_bounded_growth (step := setBit) ready names
    (const (encOut := R) ([] : Clause Nat)) set_bit_poly size grow
  exact ready.fst'.ite (const none) ((optionSome R).comp run)

#print axioms read_bit_poly
#print axioms choose_model_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis
