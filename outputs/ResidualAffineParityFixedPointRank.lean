import ResidualAffineParityFixedPointRegions

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Equations)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions translated)
local notation "value" => GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions)

private theorem rank_at_most_two {f : CNF Nat} {ns : Support} {c j : Nat} {d : Bool}
    (hc : c < f.length) (hj : j < 3) (scope : ∀ v, v ∈ ns ↔ v ∈ pair (pack c j d)) :
    (BoardProjection.interface (exposed f) ns).length ≤ 2 := by
  let s := selector (pack c j d)
  let v := datum (pack c j d)
  obtain ⟨a,base,_,_⟩ := exposed_profiles (f := f) (c := c) hj d false false
  refine (BoardProjection.interface_cap_iff _ _ 2).mpr ⟨[⟨[s],false⟩,⟨[v],false⟩],le_rfl,?_⟩
  intro t _
  let b (w : Nat) := t w + a w
  have cancel : (fun w => b w + a w) = t := by
    funext w
    change (t w + a w) + a w = t w
    cases t w <;> cases a w <;> decide
  have coordinates (w : Nat) : (AffineEquation.mk [w] false).Holds t ↔ a w = b w := by
    change t w + 0 = false ↔ a w = t w + a w
    rw [add_zero]
    cases t w <;> cases a w <;> decide
  have two : AffineSystem.Holds [⟨[s],false⟩,⟨[v],false⟩] t ↔ a s = b s ∧ a v = b v := by
    simp only [AffineSystem.Holds,List.forall_mem_cons,coordinates]
    simp
  have replacement := patch_pair_exact hc hj scope (b := b) base
  have fragments := patch_iff_fragments (ns := ns) (b := b) base
  rw [cancel] at fragments
  have full : AffineSystem.Holds ((exposed f).map (fragment ns)) t ↔
      ∀ e ∈ exposed f, value (e.vars.filter ns.contains) t = false := by
    simp only [AffineSystem.Holds,List.forall_mem_map]
    rfl
  exact two.trans (replacement.symm.trans (fragments.trans full.symm))

private theorem no_three_bits (x y z : Bool) : x ≠ y → x ≠ z → y ≠ z → False := by
  cases x <;> cases y <;> cases z <;> decide

theorem pair_rank {f : CNF Nat} {ns : Support} {c j : Nat} {d : Bool}
    (hc : c < f.length) (hj : j < 3) (scope : ∀ v, v ∈ ns ↔ v ∈ pair (pack c j d)) :
    (BoardProjection.interface (exposed f) ns).length = 2 := by
  apply Nat.le_antisymm (rank_at_most_two hc hj scope)
  have distinct {a b : Nat → Bool} (ha : (exposed f).Holds a) (hb : (exposed f).Holds b)
      (same : ∀ e ∈ BoardProjection.interface (exposed f) ns, value e.vars a = value e.vars b) :
      a (selector (pack c j d)) = b (selector (pack c j d)) ∧ a (datum (pack c j d)) = b (datum (pack c j d)) :=
    (patch_pair_exact hc hj scope ha).mp
      ((BoardProjection.patch_exact ha (BoardProjection.projected_preserves hb ns)).mpr same)
  obtain ⟨a,ha,sa,va⟩ := exposed_profiles (f := f) (c := c) hj d false false
  obtain ⟨b,hb,sb,vb⟩ := exposed_profiles (f := f) (c := c) hj d true false
  obtain ⟨w,hw,sw,vw⟩ := exposed_profiles (f := f) (c := c) hj d false true
  cases basis : BoardProjection.interface (exposed f) ns with
  | nil =>
    have equal := (distinct ha hb (by simp [basis])).1
    rw [sa,sb] at equal
    contradiction
  | cons e rest =>
    cases rest with
    | nil =>
      have charge {p q : Nat → Bool} (h : value e.vars p = value e.vars q) :
          ∀ r ∈ BoardProjection.interface (exposed f) ns, value r.vars p = value r.vars q := by
        simpa only [basis,List.forall_mem_singleton] using h
      apply False.elim
      refine no_three_bits (value e.vars a) (value e.vars b) (value e.vars w) ?_ ?_ ?_
      · intro h
        have equal := (distinct ha hb (charge h)).1
        rw [sa,sb] at equal
        contradiction
      · intro h
        have equal := (distinct ha hw (charge h)).2
        rw [va,vw] at equal
        contradiction
      · intro h
        have equal := (distinct hb hw (charge h)).1
        rw [sb,sw] at equal
        contradiction
    | cons r tail => simp

theorem region_rank (f : CNF Nat) {ns : Support} (active : ns ∈ regions (ordinary f)) :
    (BoardProjection.interface (exposed f) ns).length = 2 := by
  obtain ⟨c,hc,j,hj,d,view⟩ := region_pair active
  exact pair_rank hc hj view

theorem exposed_fixed (f : CNF Nat) : Feedback.select (BatchRepair.expose (build f)) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro ns active
  have rank := region_rank f active
  have missing : BoardProjection.packet (BatchRepair.expose (build f)) ns = none := by
    change checks (BoardProjection.projected (exposed f) ns,TwoTerminal.localRows (ordinary f) ns)
      (BoardProjection.interface (exposed f) ns) = none
    cases basis : BoardProjection.interface (exposed f) ns with
    | nil => simp [basis] at rank
    | cons e rest =>
      cases rest with
      | nil => simp [basis] at rank
      | cons d remaining => rfl
  simp [Feedback.offer,missing]

theorem reduce_stalls (f : CNF Nat) : Feedback.attempt (reduce f) = none := by
  let s := BatchRepair.expose (reduce f)
  have still : Feedback.step s = s := (Feedback.step_fixed_iff s).mpr (exposed_fixed (source f))
  have closed : Feedback.close s = s := by rw [Feedback.close_eq_iterate,Function.iterate_fixed still]
  obtain ⟨a,base,_,_⟩ := exposed_profiles (f := source f) (c := 0) (j := 0) (by decide) false false false
  have consistent : XORSAT.solve s.1 = true := (XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩
  have containsNoEmpty : s.2.contains [] = false :=
    Bool.eq_false_iff.mpr fun used => by
      have size := ordinary_binary (source f) [] (List.contains_iff_mem.mp used)
      simp at size
  have present : ordinaryRow (source f) 0 0 false ∈ s.2 :=
    ordinary_mem.mpr ⟨0,by simp [source],0,by decide,false,rfl⟩
  have notEmpty : s.2.isEmpty = false := Bool.eq_false_iff.mpr fun empty =>
    (List.not_mem_nil (a := ordinaryRow (source f) 0 0 false)) (List.isEmpty_iff.mp empty ▸ present)
  change Feedback.answer (Feedback.close s) = none
  rw [closed]
  simp only [Feedback.answer,containsNoEmpty,consistent,notEmpty,Bool.not_true,Bool.or_false,Bool.false_eq_true,ite_false]

def RankTwoFixed (s : State) : Prop :=
  (∀ r ∈ s.2,r.length = 2) ∧
  (∀ ns ∈ regions s.2,(BoardProjection.interface (BatchRepair.expose s).1 ns).length = 2) ∧
  Feedback.attempt s = none

theorem reduce_fixed (f : CNF Nat) : RankTwoFixed (reduce f) :=
  ⟨ordinary_binary (source f),fun _ active => region_rank (source f) active,reduce_stalls f⟩

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint
