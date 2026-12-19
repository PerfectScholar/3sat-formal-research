import ResidualProbeSharedSeedPairCoverComponentBandBankRecognize
import ResidualProbeSharedSeedPairCoverComponentBandHardReduction
import ResidualProbeSharedSeedPairCrownNative
import ResidualProbeSharedSeedPairPendantReduction

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition

open Leaves.Closure.Joint.Neighborhood

abbrev PeelPacket := Leaves.Closure.Packet

def tryPair (g : Edges) (a b : Nat) : Option PeelPacket :=
  Crown.accept g (candidate g a b)

def tryFirst (g : Edges) (a : Nat) : Option PeelPacket :=
  (vertices g).findSome? (tryPair g a)

def discover (g : Edges) : Option PeelPacket :=
  (vertices g).findSome? (tryFirst g)

theorem discovered_rule {g : Edges} {p : PeelPacket} (found : discover g = some p) :
    Leaves.Closure.Joint.Rule g p := by
  obtain ⟨_,a,_,_,first,_⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨_,b,_,_,pair,_⟩ := List.findSome?_eq_some_iff.mp first
  exact Crown.accept_rule (es := g) (side := candidate g a b) pair

theorem discovered_exact {g : Edges} {p : PeelPacket} (found : discover g = some p) (k : Nat) :
    DoubleCover.Tie.FixedPoint.within (g,k) ↔
      p.2 ≤ k ∧ DoubleCover.Tie.FixedPoint.within (p.1,k-p.2) := by
  obtain ⟨n,best⟩ := Pendant.exact_exists p.1
  rw [Pendant.within_cost ((discovered_rule found).exactLift best),Pendant.within_cost best]
  omega

private theorem bank_head {m : Nat} {g : Edges} {side : List Nat} (positive : 0 < m)
    (members : ∀ x, x ∈ side ↔ bankSize m ≤ x ∧ x < 2*bankSize m) (x : Nat) :
    x ∈ Crown.head (Crown.incident (graph m g) side) side ↔ x < bankSize m := by
  constructor
  · intro found
    obtain ⟨live,notSide⟩ := Crown.head_iff.mp found
    obtain ⟨e,cross,endpoint⟩ := vertices_iff.mp live
    obtain ⟨edge,touch⟩ := Crown.incident_iff.mp cross
    by_contra notLow
    have above : 2*bankSize m ≤ x := by
      by_contra small
      exact notSide ((members x).mpr (by omega))
    have noEdge (left : bankSize m ≤ e.1) (right : bankSize m ≤ e.2) : False := by
      have outside := (match_shape positive).separated e edge left right
      rcases touch with first | second
      · have small := ((members e.1).mp first).2
        omega
      · have small := ((members e.2).mp second).2
        omega
    rcases endpoint with same | same
    · have left : bankSize m ≤ e.1 := by omega
      exact touch.elim (fun first => notSide (same.symm ▸ first))
        (fun second => noEdge left ((members _).mp second).1)
    · have right : bankSize m ≤ e.2 := by omega
      exact touch.elim (fun first => noEdge ((members _).mp first).1 right)
        (fun second => notSide (same.symm ▸ second))
  · intro small
    have inSide : bankSize m+x ∈ side := (members _).mpr (by omega)
    have cross := Crown.incident_iff.mpr ⟨guard_present (g := g) small,.inr inSide⟩
    exact Crown.head_iff.mpr ⟨vertices_iff.mpr ⟨_,cross,.inl rfl⟩,
      fun used => (Nat.not_le_of_gt small) ((members _).mp used).1⟩

private theorem bank_drop {m : Nat} {g : Edges} {pins : List Nat} (positive : 0 < m)
    (keys : ∀ x, x ∈ pins ↔ x < bankSize m) :
    Pivot.drop (graph m g) pins = FixedPadding.shifted (paddingWidth m) g := by
  let allowed := fun e : Nat × Nat => !(pins.contains e.1 || pins.contains e.2)
  change (((FixedPadding.graph (paddingWidth m) g).filter (keep m)) ++ cross m).filter allowed = _
  rw [List.filter_append]
  have swapped : ((FixedPadding.graph (paddingWidth m) g).filter (keep m)).filter allowed =
      ((FixedPadding.graph (paddingWidth m) g).filter allowed).filter (keep m) := by
    simp [List.filter_filter,Bool.and_comm]
  rw [swapped]
  have old : (FixedPadding.graph (paddingWidth m) g).filter allowed =
      FixedPadding.shifted (paddingWidth m) g := FixedPadding.drop_cheap keys
  rw [old]
  have sourceKept : (FixedPadding.shifted (paddingWidth m) g).filter (keep m) =
      FixedPadding.shifted (paddingWidth m) g := by
    refine List.filter_eq_self.mpr fun e present => ?_
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp present
    have nonHub : ¬ FixedPadding.lift (paddingWidth m) p.1 < 2*m := by
      have bound := hub_le_bank positive
      change ¬2*bankSize m+p.1 < 2*m
      omega
    simp [keep,nonHub]
  have noCross : (cross m).filter allowed = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e seen
    obtain ⟨⟨low,_,_⟩,kept⟩ := (List.mem_filter.mp seen).imp mem_cross.mp id
    have selected := (keys e.1).mpr (by have := hub_le_bank positive; omega)
    simp [allowed,selected] at kept
  simp [sourceKept,noCross]

theorem checked_peel {m a b : Nat} {g : Edges}
    (left : a < m) (right : m ≤ b) (hubB : b < 2*m) :
    tryPair (graph m g) a b = some (FixedPadding.shifted (paddingWidth m) g,bankSize m) := by
  let h := graph m g
  let side := candidate h a b
  let cross := Crown.incident h side
  let head := Crown.head cross side
  have positive : 0 < m := by omega
  have bankPos : 0 < bankSize m := by have := bank_large m; omega
  have members (x : Nat) : x ∈ side ↔ bankSize m ≤ x ∧ x < 2*bankSize m := by
    simpa [side,h,highBank,List.mem_range'_1, two_mul] using
      (identifies_high_bank (g := g) (x := x) left right hubB)
  have keys := bank_head (g := g) positive members
  have headUnique : head.Nodup := (List.nodup_dedup _).filter _
  have headPerm : head.Perm (List.range (bankSize m)) :=
    (List.perm_ext_iff_of_nodup headUnique List.nodup_range).mpr
      (fun x => (keys x).trans List.mem_range.symm)
  have sidePerm : side.Perm (highBank m) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) List.nodup_range').mpr
      (fun _ => identifies_high_bank left right hubB)
  have heads : head.length = bankSize m := by simpa using headPerm.length_eq
  have sides : side.length = bankSize m := by simpa [highBank] using sidePerm.length_eq
  have notEmpty : head.isEmpty = false := by
    cases eq : head with
    | nil => simp [eq] at heads; omega
    | cons => rfl
  have independent : Crown.independent h side = true := by
    apply Crown.independent_exact.mpr
    intro e edge both
    have first := (members e.1).mp both.1
    have second := (members e.2).mp both.2
    have outside := (match_shape positive).separated e edge first.1 second.1
    omega
  have matching : UnitGuardStall.GuardShape (bankSize m) cross := by
    refine ⟨fun x bound => Crown.incident_iff.mpr ⟨guard_present bound,.inr ((members _).mpr (by omega))⟩,?_⟩
    intro e seen ha hb
    exact (match_shape positive).separated e (Crown.incident_iff.mp seen).1 ha hb
  have bip := Crown.incident_bipartite independent
  have cost : pairMinimum cross = some (bankSize m) := by
    cases found : pairMinimum cross with
    | none => exact (((pair_minimum_none cross).mp found) bip).elim
    | some k =>
      obtain ⟨⟨s,_,hit,card⟩,lower⟩ := pair_minimum_exact found
      obtain ⟨paid,sub,_,size⟩ := UnitGuardStall.matching_payment matching hit
      have atLeast := Finset.card_le_card sub
      rw [size,card] at atLeast
      have atMost := lower head.toFinset (Crown.head_covers independent)
      rw [List.toFinset_card_of_nodup headUnique,heads] at atMost
      exact congrArg some (Nat.le_antisymm atMost atLeast)
  have residual : Pivot.drop h head = FixedPadding.shifted (paddingWidth m) g :=
    bank_drop positive keys
  change (if head.isEmpty || decide (side.length < head.length) || !Crown.independent h side then none
      else if pairMinimum cross == some head.length then some (Pivot.drop h head,head.length) else none) = _
  rw [notEmpty,heads,sides,independent,cost,residual]
  simp

theorem find_pair {g : Edges} {a b : Nat} {p : PeelPacket} (first : a ∈ vertices g)
    (second : b ∈ vertices g) (ok : tryPair g a b = some p) : (discover g).isSome := by
  cases stopped : discover g with
  | none =>
    have skipped := (List.findSome?_eq_none_iff.mp stopped) a first
    have rejected := (List.findSome?_eq_none_iff.mp skipped) b second
    simp [ok] at rejected
  | some p => rfl

theorem discovers_hard {m : Nat} (positive : 0 < m) (g : Edges) :
    (discover (graph m g)).isSome := by
  have live {x : Nat} (bound : x < 2*m) : x ∈ vertices (graph m g) :=
    (active_iff positive).mpr (.inl (by have := hub_le_bank positive; omega))
  exact find_pair (live (x := 0) (by omega)) (live (x := m) (by omega))
    (checked_peel (by omega) (by omega) (by omega))

theorem checked_peel_hard_exact (cap width : Nat) (q : FixedPadding.Query) :
    let m := scale cap width
    let h := (hardQuery cap width q).1.1
    ∃ p, tryPair h 0 m = some p ∧ (discover h).isSome ∧
      p = (FixedPadding.shifted (paddingWidth m) q.1,bankSize m) ∧
      (DoubleCover.Tie.FixedPoint.within (p.1,(hardQuery cap width q).2-p.2) ↔
        DoubleCover.Tie.FixedPoint.within q) := by
  dsimp only
  let m := scale cap width
  have pos : 0 < m := by unfold m scale; omega
  change ∃ p, tryPair (graph m q.1) 0 m = some p ∧ (discover (graph m q.1)).isSome ∧
    p = (FixedPadding.shifted (paddingWidth m) q.1,bankSize m) ∧
    (DoubleCover.Tie.FixedPoint.within (p.1,normalized q+bankSize m-p.2) ↔
      DoubleCover.Tie.FixedPoint.within q)
  refine ⟨_,checked_peel pos (Nat.le_refl m) (by omega),discovers_hard pos _,rfl,?_⟩
  change DoubleCover.Tie.FixedPoint.within (FixedPadding.shifted (paddingWidth m) q.1,
    normalized q+bankSize m-bankSize m) ↔ _
  rw [Nat.add_sub_cancel]
  exact (UnitGuardStall.shifted_exact (paddingWidth m) (q.1,normalized q)).trans (normalized_exact q)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition
