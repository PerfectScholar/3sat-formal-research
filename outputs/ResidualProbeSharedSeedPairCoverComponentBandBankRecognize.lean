import ResidualProbeSharedSeedPairCoverComponentBandHardGraph

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition

open DoubleCover.Tie.FixedPoint (Adjoins)
open WeightedTwins (adjacent_iff)

def sharedNeighbors (g : Edges) (a b x : Nat) : List Nat :=
  (vertices g).filter fun y => adjacent g a y && adjacent g b y && adjacent g x y

def candidate (g : Edges) (a b : Nat) : List Nat :=
  (vertices g).filter fun x => (adjacent g a x != adjacent g b x) &&
    decide ((sharedNeighbors g a b x).length ≤ 1)

theorem mem_shared {g : Edges} {a b x y : Nat} :
    y ∈ sharedNeighbors g a b x ↔ y ∈ vertices g ∧ Adjoins g a y ∧ Adjoins g b y ∧ Adjoins g x y := by
  simp only [sharedNeighbors,List.mem_filter,Bool.and_eq_true,adjacent_iff]
  tauto

private theorem no_low_from_padding {m a b : Nat} {g : Edges} (positive : 0 < m)
    (lowA : a < 2*m) (lowB : b < 2*m) : (a,b) ∉ FixedPadding.graph (paddingWidth m) g := by
  intro edge
  have bank := hub_le_bank positive
  rcases FixedPadding.mem_graph.mp edge with ⟨p,_,eq⟩ | ⟨i,valid,arm⟩ | ⟨z,_,eq⟩ | ⟨h,_,z,nonHub,eq⟩
  · have left := congrArg Prod.fst eq
    change 2*bankSize m+p.1 = a at left
    omega
  · have left := (FixedPadding.arm_scope valid (RookInducedClaw.edge_names arm).1).1
    rw [hub_count positive] at left
    omega
  · have right := congrArg Prod.snd eq
    change bankSize m+z = b at right
    omega
  · have right := congrArg Prod.snd eq
    change z = b at right
    rcases FixedPadding.mem_targets.mp nonHub with ⟨bound,_⟩ | ⟨v,_,eqLift⟩
    · rw [hub_count positive] at bound
      omega
    · change 2*bankSize m+v = z at eqLift
      omega

theorem hub_adj {m a b : Nat} {g : Edges} (positive : 0 < m)
    (lowA : a < 2*m) (lowB : b < 2*m) :
    Adjoins (graph m g) a b ↔ (a < m ∧ m ≤ b) ∨ (b < m ∧ m ≤ a) := by
  unfold Adjoins
  rw [mem_graph,mem_graph]
  simp [no_low_from_padding (g := g) positive lowA lowB,
    no_low_from_padding (g := g) positive lowB lowA,mem_cross,lowA,lowB]

theorem hub_high_adj {m h x : Nat} {g : Edges} (positive : 0 < m)
    (hub : h < 2*m) (lower : bankSize m ≤ x) (upper : x < 2*bankSize m) :
    Adjoins (graph m g) h x ↔ (h < m ↔ x < bankSize m+m) := by
  constructor
  · intro near
    have forwards : (h,x) ∈ graph m g := near.resolve_right (no_from_high positive lower upper)
    rcases into_high positive lower upper forwards with ⟨_,same⟩ | ⟨_,rfl⟩
    · exact same
    · omega
  · intro same
    have active := (active_iff (g := g) positive).mpr (.inl upper)
    exact .inl (hub_join positive hub ((hub_le_bank positive).trans lower) active (fun _ _ => same))

private theorem high_neighbor_outside_hubs {m x y : Nat} {g : Edges} (positive : 0 < m)
    (lower : bankSize m ≤ x) (upper : x < 2*bankSize m) (nonHub : 2*m ≤ y)
    (near : Adjoins (graph m g) x y) : y = x-bankSize m := by
  have reverse : (y,x) ∈ graph m g := near.resolve_left (no_from_high positive lower upper)
  rcases into_high positive lower upper reverse with ⟨small,_⟩ | ⟨_,same⟩
  · omega
  · omega

private theorem shared_high_small {m a b x : Nat} {g : Edges}
    (left : a < m) (right : m ≤ b) (hubB : b < 2*m)
    (lower : bankSize m ≤ x) (upper : x < 2*bankSize m) :
    (sharedNeighbors (graph m g) a b x).length ≤ 1 := by
  have positive : 0 < m := by omega
  have hubA : a < 2*m := by omega
  have included : sharedNeighbors (graph m g) a b x ⊆ [x-bankSize m] := by
    intro y found
    obtain ⟨_,byA,byB,byX⟩ := mem_shared.mp found
    have nonHub : 2*m ≤ y := by
      by_contra h
      have small : y < 2*m := by omega
      have first := (hub_adj positive hubA small).mp byA
      have second := (hub_adj positive hubB small).mp byB
      omega
    exact List.mem_singleton.mpr (high_neighbor_outside_hubs positive lower upper nonHub byX)
  exact ((List.nodup_dedup _).filter _).length_le_of_subset included

private theorem not_shared_hub_small {m a b x : Nat} {g : Edges}
    (left : a < m) (hubB : b < 2*m) (hubX : x < 2*m) :
    ¬ (sharedNeighbors (graph m g) a b x).length ≤ 1 := by
  have positive : 0 < m := by omega
  have hubA : a < 2*m := by omega
  have bank : 2*m+1 < bankSize m := by
    unfold bankSize
    rw [UnitGuardStall.size_formula]
    unfold paddingWidth
    omega
  have member {y : Nat} (large : 2*m ≤ y) (small : y < bankSize m) :
      y ∈ sharedNeighbors (graph m g) a b x := by
    have active := (active_iff (g := g) positive).mpr (.inl (by omega : y < 2*bankSize m))
    have near {z : Nat} (hub : z < 2*m) : Adjoins (graph m g) z y :=
      .inl (hub_join positive hub large active (fun lo _ => (Nat.not_le_of_gt small lo).elim))
    exact mem_shared.mpr ⟨active,near hubA,near hubB,near hubX⟩
  have sub : [2*m,2*m+1] ⊆ sharedNeighbors (graph m g) a b x := by
    intro y found
    simp at found
    rcases found with rfl | rfl
    · exact member (by omega) (by omega)
    · exact member (by omega) bank
  have distinct : ([2*m,2*m+1] : List Nat).Nodup := by simp
  have count := distinct.length_le_of_subset sub
  simp only [List.length_cons,List.length_nil] at count
  omega

theorem identifies_high_bank {m a b x : Nat} {g : Edges}
    (left : a < m) (right : m ≤ b) (hubB : b < 2*m) :
    x ∈ candidate (graph m g) a b ↔ x ∈ highBank m := by
  have positive : 0 < m := by omega
  have hubA : a < 2*m := by omega
  have bank := hub_le_bank positive
  simp only [candidate,highBank,List.mem_filter,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,List.mem_range'_1]
  by_cases low : x < 2*m
  · have outside : ¬bankSize m ≤ x := by omega
    simp [not_shared_hub_small (g := g) left hubB low,outside]
  · by_cases high : bankSize m ≤ x ∧ x < 2*bankSize m
    · have live := (active_iff (g := g) positive).mpr (.inl high.2)
      have adjA : adjacent (graph m g) a x = true ↔ x < bankSize m+m := by
        rw [adjacent_iff,hub_high_adj positive hubA high.1 high.2]
        simp [left]
      have adjB : adjacent (graph m g) b x = true ↔ ¬x < bankSize m+m := by
        rw [adjacent_iff,hub_high_adj positive hubB high.1 high.2]
        simp [Nat.not_lt_of_ge right]
      have diff : adjacent (graph m g) a x ≠ adjacent (graph m g) b x := by
        intro same
        rw [same,adjB] at adjA
        tauto
      have room : x < bankSize m+bankSize m := by omega
      simp [live,diff,shared_high_small (g := g) left right hubB high.1 high.2,high.1,room]
    · have outside : ¬(bankSize m ≤ x ∧ x < bankSize m+bankSize m) := by omega
      refine iff_of_false (fun h => ?_) outside
      obtain ⟨live,different,_⟩ := h
      have near {z : Nat} (hub : z < 2*m) : adjacent (graph m g) z x = true :=
        adjacent_iff.mpr (.inl (hub_join positive hub (by omega) live
          (fun lower upper => (high ⟨lower,upper⟩).elim)))
      exact different ((near hubA).trans (near hubB).symm)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition
