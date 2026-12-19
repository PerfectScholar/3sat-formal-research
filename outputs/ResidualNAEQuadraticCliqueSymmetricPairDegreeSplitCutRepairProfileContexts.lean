import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairTwoPortLower

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

set_option maxHeartbeats 1800000
set_option maxRecDepth 15400
attribute [local irreducible] ComputableInPolyTime

def contextCapacity (p : CutMargin) : Nat := p.1.natAbs+p.2.natAbs

def twoTerminalContext (p : CutMargin) (middle : Nat) : Network :=
  let c := contextCapacity p
  ([(0,((c : Int)+p.1).natAbs),(1,((c : Int)+p.2).natAbs)],
    [((0,middle),c),((1,middle),c)])

abbrev encMargin := encPair encIntBin encIntBin

theorem two_terminal_context_poly : ComputableInPolyTime
    (fun p : CutMargin × Nat => twoTerminalContext p.1 p.2) (encPair encMargin encNat) encNetwork := by
  let margin := fst encMargin encNat
  let a := margin.fst'
  let b := margin.snd'
  let mid := snd encMargin encNat
  let c := binary_add' (intBin_natAbs.comp a) (intBin_natAbs.comp b)
  let offset := intBin_natCast.comp c
  let d₀ := intBin_natAbs.comp (intBin_add' offset a)
  let d₁ := intBin_natAbs.comp (intBin_add' offset b)
  let left := (const (encOut := encNat) 0).prod d₀
  let right := (const (encOut := encNat) 1).prod d₁
  let w₀ := ((const (encOut := encNat) 0).prod mid).prod c
  let w₁ := ((const (encOut := encNat) 1).prod mid).prod c
  exact (cons' left (cons' right (const []))).prod (cons' w₀ (cons' w₁ (const [])))

theorem context_names (p : CutMargin) (middle v : Nat) :
    v ∈ names (twoTerminalContext p middle) ↔ v ∈ ([0,1,middle] : List Nat) := by
  simp [names,twoTerminalContext]
  tauto

private theorem hub_names_below (xs : List Nat) {v : Nat} (used : v ∈ names (hubNetwork xs)) :
    v < xs.length+2 := by
  rcases List.mem_append.mp used with demand | wire
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp demand
    simp only [hubNetwork,hubDemand,List.mem_cons] at hd
    rcases hd with rfl | rfl | tail
    · simp
    · omega
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp tail
      have bound := List.snd_lt_of_mem_zipIdx hp
      change p.2+2 < xs.length+2
      omega
  · obtain ⟨w,hw,hv⟩ := List.mem_flatMap.mp wire
    obtain ⟨p,hp,hitem⟩ := List.mem_flatMap.mp hw
    have bound := List.snd_lt_of_mem_zipIdx hp
    simp only [itemWires,List.mem_cons,List.not_mem_nil,or_false] at hitem
    rcases hitem with rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false,loadName] at hv <;> omega

private theorem context_margins (p : CutMargin) (middle : Nat) (s : Nat → Bool)
    (a : s 0 = true) (b : s 1 = false) : margins (twoTerminalContext p middle) s = p := by
  let c := contextCapacity p
  have pos (t : Int) : -t ≤ (t.natAbs : Int) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -t))
  have sumCap : (c : Int) = (p.1.natAbs : Int)+(p.2.natAbs : Int) := Int.natCast_add ..
  have left : (0 : Int) ≤ (c : Int)+p.1 := by
    rw [sumCap]
    have bound := pos p.1
    omega
  have right : (0 : Int) ≤ (c : Int)+p.2 := by
    rw [sumCap]
    have bound := pos p.2
    omega
  have cap : capacity [((0,middle),c),((1,middle),c)] s = c := by
    unfold capacity
    cases h : s middle <;> simp [a,b,h]
  simp only [margins,twoTerminalContext,mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    a,b,Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.not_false,add_zero,zero_add]
  change (((((c : Int)+p.1).natAbs : Nat) : Int)-capacity [((0,middle),c),((1,middle),c)] s,
    ((((c : Int)+p.2).natAbs : Nat) : Int)-capacity [((0,middle),c),((1,middle),c)] s) = p
  rw [cap]
  rw [Int.ofNat_natAbs_of_nonneg left,Int.ofNat_natAbs_of_nonneg right]
  exact Prod.ext (by omega) (by omega)

theorem context_has_one_profile (p r : CutMargin) (middle : Nat) :
    r ∈ Profiles (twoTerminalContext p middle) [0,1] oppositePins ↔ r = p := by
  constructor
  · rintro ⟨s,fit,eq⟩
    exact eq.symm.trans (context_margins p middle s (fit 0 (by simp)) (fit 1 (by simp)))
  · intro equal
    subst r
    exact ⟨oppositePins,fun _ _ => rfl,context_margins p middle oppositePins rfl rfl⟩

theorem dominance_iff_all_additive_contexts (a b : CutMargin) :
    Dominates a b ↔ ∀ c : CutMargin, IsViolation (addMargins b c) → IsViolation (addMargins a c) := by
  constructor
  · intro h _ bad
    exact replacement_preserves_violation h bad
  · intro h
    let c : CutMargin := (1-b.1,1-b.2)
    have bad : IsViolation (addMargins b c) := by
      change 0 < b.1+(1-b.1) ∧ 0 < b.2+(1-b.2)
      omega
    obtain ⟨l,r⟩ := h c bad
    dsimp only [addMargins,c] at l r
    exact ⟨by omega,by omega⟩

def PreservesTwoPortContexts (q : Network) (retained : Set CutMargin) : Prop :=
  ∀ extra : Network, MeetsWithin [0,1] q extra →
    ((∃ p ∈ Profiles (joinNetwork q extra) [0,1] oppositePins, IsViolation p) ↔
      ∃ a ∈ retained, ∃ b ∈ Profiles extra [0,1] oppositePins, IsViolation (addMargins a b))

theorem context_exactness_requires_every_hub_profile {xs : List Nat} {retained : Set CutMargin}
    (valid : retained ⊆ Profiles (hubNetwork xs) [0,1] oppositePins)
    (exact : PreservesTwoPortContexts (hubNetwork xs) retained) :
    Profiles (hubNetwork xs) [0,1] oppositePins ⊆ retained := by
  intro p hp
  let d : CutMargin := (1-p.1,1-p.2)
  let fresh := xs.length+2
  have overlap : MeetsWithin [0,1] (hubNetwork xs) (twoTerminalContext d fresh) := by
    intro v inHub inContext
    have limit := hub_names_below xs inHub
    have on := (context_names d fresh v).mp inContext
    simp only [List.mem_cons,List.not_mem_nil,or_false] at on ⊢
    rcases on with h | h | h
    · exact .inl h
    · exact .inr h
    · rw [h] at limit
      exact (Nat.lt_irrefl _ limit).elim
  have realized := (context_has_one_profile d d fresh).mpr rfl
  have bad : IsViolation (addMargins p d) := by
    change 0 < p.1+(1-p.1) ∧ 0 < p.2+(1-p.2)
    omega
  have yes := (profiles_join_exact overlap (addMargins p d)).mpr ⟨p,hp,d,realized,rfl⟩
  obtain ⟨a,retainedA,b,foundB,good⟩ := (exact _ overlap).mp ⟨_,yes,bad⟩
  have sameB := (context_has_one_profile d b fresh).mp foundB
  subst b
  obtain ⟨l,r⟩ := good
  dsimp only [addMargins,d] at l r
  have dominates : Dominates a p := ⟨by omega,by omega⟩
  exact distinct_hub_profiles_incomparable (valid retainedA) hp dominates ▸ retainedA

theorem opposite_hub_context_table_lower_bound (n : Nat) (rows : List CutMargin)
    (valid : {m | m ∈ rows} ⊆ Profiles (hubNetwork (powerLoads n)) [0,1] oppositePins)
    (exact : PreservesTwoPortContexts (hubNetwork (powerLoads n)) {m | m ∈ rows}) :
    2^n ≤ rows.length := by
  have covers := context_exactness_requires_every_hub_profile valid exact
  refine opposite_hub_summary_lower_bound n rows (fun p hp => valid hp) ?_
  intro p hp
  exact ⟨p,covers hp,le_rfl,le_rfl⟩

theorem opposite_profile_extrema (xs : List Nat) :
    hubMargin xs 0 ∈ Profiles (hubNetwork xs) [0,1] oppositePins ∧
    hubMargin xs xs.sum ∈ Profiles (hubNetwork xs) [0,1] oppositePins ∧
      ∀ p ∈ Profiles (hubNetwork xs) [0,1] oppositePins,
        1-(xs.sum : Int) ≤ p.1 ∧ p.1 ≤ 1+xs.sum ∧ p.1+p.2 = 2 := by
  refine ⟨(opposite_hub_profiles xs _).mpr ⟨[],List.nil_sublist _,rfl⟩,
    (opposite_hub_profiles xs _).mpr ⟨xs,List.Sublist.refl _,rfl⟩,?_⟩
  intro p hp
  obtain ⟨ys,sub,rfl⟩ := (opposite_hub_profiles xs p).mp hp
  have count := List.Sublist.sum_le_sum sub (fun n _ => Nat.zero_le n)
  have count' : (ys.sum : Int) ≤ xs.sum := Int.ofNat_le.mpr count
  simp only [hubMargin]
  omega

def weightsWithoutHalf : List Nat := [1,1,4,4,4]
def weightsWithHalf : List Nat := [1,2,3,4,4]

def basicLoadStats (xs : List Nat) : Nat × Nat × Option Nat × Option Nat × Nat :=
  (xs.length,xs.sum,xs.min?,xs.max?,xs.foldl Nat.gcd 0)

theorem equal_extrema_opposite_cut_controls :
    basicLoadStats weightsWithoutHalf = basicLoadStats weightsWithHalf ∧
      hubNetwork weightsWithoutHalf ∈ UniformRepairSafe ∧ hubNetwork weightsWithHalf ∈ ViolatingCut := by
  refine ⟨rfl,?_,?_⟩
  · change CutPays (hubNetwork weightsWithoutHalf).1 (hubNetwork weightsWithoutHalf).2
    by_contra bad
    obtain ⟨ys,sub,half⟩ := mem_Partition_iff_sublist.mp ((partition_iff_hub_cut_failure _).mpr bad)
    have no : weightsWithoutHalf.sublists.all (fun zs => decide (2*zs.sum ≠ 14)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp no _ (List.mem_sublists.mpr sub)) half
  · apply (partition_iff_hub_cut_failure _).mp
    exact mem_Partition_iff_sublist.mpr ⟨[3,4],List.mem_sublists.mp (by decide),by decide⟩

#print axioms two_terminal_context_poly
#print axioms dominance_iff_all_additive_contexts
#print axioms context_exactness_requires_every_hub_profile
#print axioms opposite_hub_context_table_lower_bound
#print axioms opposite_profile_extrema
#print axioms equal_extrema_opposite_cut_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
