import ResidualSeedAutarkyCompactGuardedRegionsScan
import ResidualSeedAutarkyCompactFactoredViewsControls
import BinaryCoreBarrier

namespace CanonicalResidual.SeedAutarky.Compact.GuardedRegions.Controls

open Cslib.Logic.PL
open ConditionalHornPairs.Regional (Parts Names)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open Paired.RegionalProjection (fromSlices fromSlices_exact)
open GuardedCoreProjection (Projects)
open CanonicalResidual.PinSummary.ExteriorScope
open TwoTerminal (localRows)

set_option maxRecDepth 53000
set_option maxHeartbeats 38000000

def sharedExterior : Parts :=
  ([[(0,true),(2,false)],[(0,false),(3,false)],
    [(0,true),(5,false)],[(0,false),(6,false)],[(1,false),(4,true)],[(6,false),(7,true)]],
   [[(1,false),(2,true),(3,true)],[(4,false),(5,true),(6,true)]])

private def left : Names := [1,2,3]
private def right : Names := [4,5,6]

private def localClause (x y z : Nat) : CNF Nat := [[(x,false),(y,true),(z,true)]]

private theorem ternary_barrier {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {ports : Names} (inPorts : [x,y,z] ⊆ ports) :
    ¬ ∃ h : CNF Nat,(∀ r ∈ h,r.length ≤ 2) ∧
       ∀ a : Nat → Bool,h.eval a = true ↔ Projects (localClause x y z) ports a := by
  rintro ⟨h,width,spec⟩
  let a (_ : Nat) := false
  let b (n : Nat) := (n == x) || (n == y)
  let c (n : Nat) := (n == x) || (n == z)
  have sourceA : (localClause x y z).eval a = true := rfl
  have sourceB : (localClause x y z).eval b = true := by
    simp [localClause,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,b]
  have sourceC : (localClause x y z).eval c = true := by
    simp [localClause,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,c]
  have projected (d : Nat → Bool) (yes : (localClause x y z).eval d = true) : h.eval d = true :=
    (spec d).mpr ⟨d,yes,fun _ _ => rfl⟩
  let maj (n : Nat) := BoundaryStates.majority (a n) (b n) (c n)
  have mid : h.eval maj = true := BinaryCoreSummary.widthTwo_majority h width a b c
    (projected a sourceA) (projected b sourceB) (projected c sourceC)
  obtain ⟨w,model,agrees⟩ := (spec maj).mp mid
  have same : (localClause x y z).eval w = (localClause x y z).eval maj := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp hv
    obtain rfl := List.mem_singleton.mp hr
    apply agrees v (inPorts ?_)
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  have no : (localClause x y z).eval maj = false := by
    simp [localClause,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
      maj,BoundaryStates.majority,a,b,c,Ne.symm xy,Ne.symm xz,yz,Ne.symm yz]
  exact Bool.false_ne_true ((same.trans no).symm.trans model)

private theorem regions : sourceRegions sharedExterior.2 = [right,left] := by decide +kernel

private theorem held (b : Names) (here : b ∈ sourceRegions sharedExterior.2) :
    BitPivot.locks sharedExterior b = b := by
  have reverse : b = right ∨ b = left := by simpa [regions] using here
  have inList : b = left ∨ b = right := Or.comm.mp reverse
  have failed {x y z : Nat} {ports : Names}
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (reach : [x,y,z] ⊆ ports)
      {bs : List (CNF Nat)} (cut : Paired.RegionalProjection.SlicesExact (localClause x y z) bs) :
      fromSlices bs ports = none := by
    cases got : fromSlices bs ports with
    | none => rfl
    | some q =>
      have semantic := fromSlices_exact cut got
      exact (ternary_barrier xy xz yz reach ⟨q.1,semantic.1,semantic.2.2.2⟩).elim
  rcases inList with rfl | rfl
  · let bs := BitPivot.split (localClause 1 2 3) 1
    have ready : BitPivot.localPlan sharedExterior left = some bs := by decide +kernel
    have ports : boundary sharedExterior.1.distinctVars left = left := by decide +kernel
    have exactCut : Paired.RegionalProjection.SlicesExact (localClause 1 2 3) bs := BitPivot.plan_exact ready
    have gap := failed (x := 1) (y := 2) (z := 3) (ports := left)
      (by decide) (by decide) (by decide) (fun _ h => h) exactCut
    simp [BitPivot.locks,Paired.RegionalProjection.Partial.locksOf,ready,ports,gap]
  · let bs := BitPivot.split (localClause 4 5 6) 4
    have ready : BitPivot.localPlan sharedExterior right = some bs := by decide +kernel
    have ports : boundary sharedExterior.1.distinctVars right = right := by decide +kernel
    have exactCut : Paired.RegionalProjection.SlicesExact (localClause 4 5 6) bs := BitPivot.plan_exact ready
    have gap := failed (x := 4) (y := 5) (z := 6) (ports := right)
      (by decide) (by decide) (by decide) (fun _ h => h) exactCut
    simp [BitPivot.locks,Paired.RegionalProjection.Partial.locksOf,ready,ports,gap]

theorem single_release_misses :
    ¬ ∃ a : Nat → Bool,(sharedExterior.1 ++ sharedExterior.2).eval a = true ∧
      BitPivot.Permitted sharedExterior a ∧ a 1 = true := by
  rintro ⟨a,model,permitted,on⟩
  have bridge : [(1,false),(4,true)] ∈ sharedExterior.1 ++ sharedExterior.2 := by decide +kernel
  have next : a 4 = true := by
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,on] using (CNF.eval_eq_true_iff ..).mp model _ bridge
  have l : left ∈ sourceRegions sharedExterior.2 := by simp [regions]
  have r : right ∈ sourceRegions sharedExterior.2 := by simp [regions]
  have l1 : 1 ∈ BitPivot.locks sharedExterior left := by rw [held left l]; decide
  have r4 : 4 ∈ BitPivot.locks sharedExterior right := by rw [held right r]; decide
  rcases permitted with all | ⟨b,_,others⟩
  · exact Bool.false_ne_true ((all left l _ l1).symm.trans on)
  · by_cases equal : left = b
    · have other : right ≠ b := by rw [← equal]; decide
      exact Bool.false_ne_true ((others right r other _ r4).symm.trans next)
    · exact Bool.false_ne_true ((others left l equal _ l1).symm.trans on)

private def satModel (v : Nat) : Bool := ([0,1,2,4,5] : List Nat).contains v

theorem shared_guard_recovers_both :
    ∃ qs,attempt sharedExterior = some qs ∧ qs.length = 2 ∧ hit qs 1 = true := by
  have shape : (attempt sharedExterior).map List.length = some 2 := by decide +kernel
  obtain ⟨qs,ready,count⟩ := Option.map_eq_some_iff.mp shape
  have width : ∀ r ∈ sharedExterior.1,r.length ≤ 2 :=
    fun r hr => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : sharedExterior.1.all (fun r => decide (r.length ≤ 2)) = true) r hr)
  have noEmpty : ∀ r ∈ sharedExterior.2,r ≠ [] := by
    intro r hr nil
    cases nil
    exact (by decide +kernel : [] ∉ sharedExterior.2) hr
  exact ⟨qs,ready,count,(attempt_exact width noEmpty ready 1).mpr ⟨satModel,by decide +kernel,rfl⟩⟩

theorem one_shared_bit_makes_all_boundaries_small :
    (((cache sharedExterior).bind fun ms =>
      both (sharedExterior.1,GuardImplicationTable.build sharedExterior.1) ms 0).map List.length = some 2) ∧
    ([false,true] : List Bool).all (fun sign =>
      (sourceRegions sharedExterior.2).all fun b =>
        decide ((PortTable.free (consequences (sharedExterior.1,GuardImplicationTable.build sharedExterior.1)
          (0,sign)) (boundary sharedExterior.1.distinctVars b)).length ≤ 2)) = true := by
  decide +kernel

def linkedFixture := FactoredViews.Controls.linked

private def linkedModel (v : Nat) : Bool := ([1,4] : List Nat).contains v

theorem linked_clears_before_fallback : quotientStep linkedFixture = [] ∧ step linkedFixture = [] := by
  have ready : (route (prepare linkedFixture)).isSome = true := by decide +kernel
  have sat : linkedFixture.eval linkedModel = true := by decide +kernel
  cases selected : route (prepare linkedFixture) with
  | none => simp [selected] at ready
  | some index =>
    have empty := (guarded_clears_iff selected).mpr ⟨linkedModel,sat⟩
    exact ⟨empty,by unfold step; change (if (quotientStep linkedFixture).isEmpty then quotientStep linkedFixture else _) = _; rw [empty]; rfl⟩

#print axioms single_release_misses
#print axioms shared_guard_recovers_both
#print axioms one_shared_bit_makes_all_boundaries_small
#print axioms linked_clears_before_fallback

end CanonicalResidual.SeedAutarky.Compact.GuardedRegions.Controls
