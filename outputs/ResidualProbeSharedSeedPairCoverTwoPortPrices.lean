import ResidualProbeSharedSeedPairCoverPendantCreditEntry

/-! The four conditional prices have one signed interaction and two unary prices. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices

open CoverPlateau (need ports score LocalMin LocalCover)
open TwinQuotient (WeightedQuery)

abbrev Prices := Nat × Nat × Nat × Nat

namespace Prices
abbrev empty (t : Prices) := t.1
abbrev left (t : Prices) := t.2.1
abbrev right (t : Prices) := t.2.2.1
abbrev both (t : Prices) := t.2.2.2
end Prices

def atMask (t : Prices) (x y : Bool) : Nat :=
  if x then (if y then t.both else t.left) else (if y then t.right else t.empty)

structure Feasible (t : Prices) : Prop where
  empty_left : t.empty ≤ t.left
  empty_right : t.empty ≤ t.right
  left_both : t.left ≤ t.both
  right_both : t.right ≤ t.both
  both_union : t.both ≤ t.left + t.right

def pins (g : Edges) (xs : List Nat) (u v : Nat) (x y : Bool) : List Nat :=
  (if x then need g xs u else []) ++ (if y then need g xs v else [])

def Profile (g weights : Edges) (xs : List Nat) (u v : Nat) (t : Prices) : Prop :=
  ∀ x y : Bool, LocalMin g weights xs (pins g xs u v x y).toFinset (atMask t x y)

theorem pins_inside (g : Edges) (xs : List Nat) (u v : Nat) (x y : Bool) :
    pins g xs u v x y ⊆ xs := by
  intro z hz
  have keep (w : Nat) (h : z ∈ need g xs w) : z ∈ xs := (CoverPlateau.mem_need.mp h).1
  cases x <;> cases y <;> simp [pins] at hz
  · exact keep _ hz
  · exact keep _ hz
  · exact hz.elim (keep _) (keep _)

theorem profile_inequalities {g weights : Edges} {xs : List Nat} {u v : Nat} {t : Prices}
    (p : Profile g weights xs u v t) : Feasible t := by
  have a : LocalMin g weights xs ∅ t.empty := by simpa [pins,atMask] using p false false
  have b : LocalMin g weights xs (need g xs u).toFinset t.left := by simpa [pins,atMask] using p true false
  have c : LocalMin g weights xs (need g xs v).toFinset t.right := by simpa [pins,atMask] using p false true
  have d : LocalMin g weights xs ((need g xs u).toFinset ∪ (need g xs v).toFinset) t.both := by
    simpa [pins,atMask,List.toFinset_append] using p true true
  refine ⟨CoverPlateau.localMin_mono a b (Finset.empty_subset _),
    CoverPlateau.localMin_mono a c (Finset.empty_subset _),
    CoverPlateau.localMin_mono b d Finset.subset_union_left,
    CoverPlateau.localMin_mono c d Finset.subset_union_right,?_⟩
  obtain ⟨s,hs,hprice⟩ := b.exists_cover
  obtain ⟨r,hr,rprice⟩ := c.exists_cover
  have joined : LocalCover g xs ((need g xs u).toFinset ∪ (need g xs v).toFinset) (s ∪ r) :=
    ⟨Finset.union_subset hs.1 hr.1,Finset.union_subset
      (hs.2.1.trans Finset.subset_union_left) (hr.2.1.trans Finset.subset_union_right),
      fun e he => (hs.2.2 e he).imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  have coverBound := d.lower _ joined
  have overlap : Disjoint (s \ r) r := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 h₂)
  have unionEq : (s \ r) ∪ r = s ∪ r := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have cost : score weights (s \ r) + score weights r = score weights (s ∪ r) := by
    rw [← unionEq]
    exact (Finset.sum_union overlap).symm
  have part : score weights (s \ r) ≤ score weights s :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  omega

theorem demanded {g : Edges} {xs : List Nat} {u v : Nat} {o : Finset Nat}
    (boundary : ports g xs = [u,v]) :
    CoverPlateau.demand g xs o =
      (pins g xs u v (decide (u ∉ o)) (decide (v ∉ o))).toFinset := by
  ext z
  simp only [CoverPlateau.mem_demand,List.mem_toFinset,pins,List.mem_append,boundary,List.mem_cons,
    List.not_mem_nil,or_false]
  by_cases first : u ∈ o <;> by_cases second : v ∈ o <;>
    simp [first,second,CoverPlateau.mem_need]
  tauto

def fromPlan (g weights : Edges) (xs : List Nat) (u v : Nat) (ps : RookNestedCut.Plan) : Prices :=
  ⟨PendantCredit.conditionedPrice ps weights (pins g xs u v false false),
   PendantCredit.conditionedPrice ps weights (pins g xs u v true false),
   PendantCredit.conditionedPrice ps weights (pins g xs u v false true),
   PendantCredit.conditionedPrice ps weights (pins g xs u v true true)⟩

theorem from_plan_exact {g weights : Edges} {xs : List Nat} {ps : RookNestedCut.Plan} (u v : Nat)
    (built : RookNestedCut.compile (CoverPlateau.inner g xs) = some ps) :
    Profile g weights xs u v (fromPlan g weights xs u v ps) := by
  intro x y
  have exactCost := PendantCredit.local_price (weights := weights) built (pins_inside g xs u v x y)
  cases x <;> cases y <;> exact exactCost

abbrev Pieces := Nat × Nat × Nat × Nat × Bool

namespace Pieces
abbrev fixed (p : Pieces) := p.1
abbrev left (p : Pieces) := p.2.1
abbrev right (p : Pieces) := p.2.2.1
abbrev mixed (p : Pieces) := p.2.2.2.1
abbrev series (p : Pieces) := p.2.2.2.2
end Pieces

def code (t : Prices) : Pieces :=
  if t.left+t.right ≤ t.both+t.empty then
    ⟨t.left+t.right-t.both,t.left-t.empty,t.right-t.empty,t.both+t.empty-(t.left+t.right),true⟩
  else
    ⟨t.empty,t.both-t.right,t.both-t.left,t.left+t.right-(t.both+t.empty),false⟩

def interaction (p : Pieces) (x y : Bool) : Nat :=
  if p.series then p.mixed + (if x && y then p.mixed else 0) else if x || y then p.mixed else 0

def variablePrice (p : Pieces) (x y : Bool) : Nat :=
  (if x then p.left else 0) + (if y then p.right else 0) + interaction p x y

theorem code_exact {t : Prices} (good : Feasible t) (x y : Bool) :
    atMask t x y = (code t).fixed + variablePrice (code t) x y := by
  obtain ⟨ab,ac,bd,cd,da⟩ := good
  by_cases sign : t.left+t.right ≤ t.both+t.empty <;>
    cases x <;> cases y <;>
    simp [atMask,code,variablePrice,interaction,sign,Pieces.fixed,Pieces.left,Pieces.right,Pieces.mixed,Pieces.series] <;>
    omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices
