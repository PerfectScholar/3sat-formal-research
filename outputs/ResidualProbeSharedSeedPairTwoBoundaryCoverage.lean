import ResidualProbeSharedSeedPairTwoBoundarySearch

/-! Compare the two path responses and the obstruction to a terminal-only representative. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary.Coverage

open Cslib.Logic.PL Cslib.Complexity

def oddPath : Edges := [(0,2),(2,3),(3,1)]

def evenPath : Edges := [(0,2),(2,3),(3,4),(4,1)]

def twoCommon : Edges := [(0,2),(1,2),(0,3),(1,3)]

theorem odd_probe : probe oddPath ((0,2),1) = some ([(0,1)],1) := by decide +kernel

theorem even_probe : probe evenPath ((0,2),1) = some ([(0,2),(1,2)],1) := by decide +kernel

theorem zero_offset : offer twoCommon 0 1 [2,3] = some ([(0,0),(1,1)],0) := by decide +kernel

private def rootOnly (l r e x y : Bool) : Nat :=
  let forcedLeft := l || x
  let forcedRight := r || y
  if forcedLeft || forcedRight then bit forcedLeft+bit forcedRight else bit e

private def commonResponse (x y : Bool) : Nat := if x || y then 2 else 1

theorem common_response_requires_private :
    ¬∃ c : Nat,∃ l r e : Bool,∀ x y : Bool,c+rootOnly l r e x y = commonResponse x y := by
  rintro ⟨c,l,r,e,answer⟩
  have none := answer false false
  have left := answer true false
  have right := answer false true
  have both := answer true true
  cases l <;> cases r <;> cases e <;>
    simp [rootOnly,commonResponse,bit] at none left right both <;> omega

private def loops (x y : Bool) : Edges :=
  (if x then [(0,0)] else []) ++ (if y then [(1,1)] else [])

private def terminalGraph (l r e : Bool) : Edges :=
  loops l r ++ (if e then [(0,1)] else [])

private def sharedGraph : Edges := [(0,2),(1,2)]

def threeCost (g : Edges) : Nat := (Pendant.cost g [] [0,1,2]).getD 0

theorem three_cost_exact {g : Edges} (verticesOnly : ∀ e ∈ g,e.1 ∈ [0,1,2] ∧ e.2 ∈ [0,1,2])
    (k : Nat) : DoubleCover.Tie.FixedPoint.within (g,k) ↔ threeCost g ≤ k := by
  let names : List Nat := [0,1,2]
  have all : edgeCover g ([].toFinset ∪ names.toFinset) := by
    intro e he
    exact .inl (Finset.mem_union_right _ (List.mem_toFinset.mpr (verticesOnly e he).1))
  have different : names.Nodup := by decide
  have fit : names.length ≤ 6 := by decide
  obtain ⟨n,hn⟩ := Pendant.cost_exists different fit all
  have costEq : threeCost g = n := by
    change (Pendant.cost g [] names).getD 0 = n
    rw [hn]
    rfl
  have profile := Pendant.cost_exact different fit hn
  rw [costEq]
  constructor
  · rintro ⟨s,hit,cap⟩
    let active := s ∩ names.toFinset
    have pays : edgeCover g active := fun e he => (hit e he).imp
      (fun hx => Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (verticesOnly e he).1⟩)
      (fun hx => Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (verticesOnly e he).2⟩)
    have least := profile.lower active Finset.inter_subset_right (by simpa using pays)
    exact least.trans ((Finset.card_le_card Finset.inter_subset_left).trans cap)
  · intro enough
    obtain ⟨s,_,hit,count⟩ := profile.witness
    exact ⟨s,by simpa using hit,count.symm ▸ enough⟩

private theorem only_values (l r e x y : Bool) :
    threeCost (loops x y ++ terminalGraph l r e) = rootOnly l r e x y := by
  cases l <;> cases r <;> cases e <;> cases x <;> cases y <;> decide +kernel

private theorem shared_values (x y : Bool) :
    threeCost (loops x y ++ sharedGraph) = commonResponse x y := by
  cases x <;> cases y <;> decide +kernel

theorem no_terminal_only_graph_shift :
    ¬∃ c : Nat,∃ l r e : Bool,∀ x y : Bool,
      c+threeCost (loops x y ++ terminalGraph l r e) = threeCost (loops x y ++ sharedGraph) := by
  rintro ⟨c,l,r,e,h⟩
  exact common_response_requires_private ⟨c,l,r,e,fun x y => by
    simpa only [only_values,shared_values] using h x y⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary.Coverage
