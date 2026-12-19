import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchDepth
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay

open SignedSharing (Triple Form Source rowHolds)
open Merge (Edges)

def pair (r s : Triple) : Edges :=
  match Wires.tailOf r s.1 with
  | none => []
  | some middle =>
    match Wires.tailOf s middle with
    | none => []
    | some input => [(input,s.1)]

theorem pair_exact {r s : Triple} {u v : Nat} : (u,v) ∈ pair r s ↔
    s.1 = v ∧ ∃ z,Wires.tailOf r s.1 = some z ∧ Wires.tailOf s z = some u := by
  cases a : Wires.tailOf r s.1 with
  | none => simp [pair,a]
  | some z =>
    cases b : Wires.tailOf s z with
    | none => simp [pair,a,b]
    | some w => simp [pair,a,b,eq_comm,and_comm]

def conditionalAt (f : Form) (p : Nat) : Edges :=
  (f.filter fun r => r.1 == p).flatMap fun r => f.flatMap (pair r)

def Witness (f : Form) (p u v : Nat) : Prop :=
  ∃ z, ((p,z,v) ∈ f ∨ (p,v,z) ∈ f) ∧ ((v,u,z) ∈ f ∨ (v,z,u) ∈ f)

private theorem tail_order {r : Triple} {p x y : Nat} (center : r.1 = p)
    (hit : Wires.tailOf r x = some y) : r = (p,x,y) ∨ r = (p,y,x) := by
  obtain ⟨u,v,w⟩ := r
  change u = p at center
  subst u
  rcases (Wires.tailOf_exact ..).mp hit with ⟨a,b⟩ | ⟨a,b⟩
  · change v = x at a
    change w = y at b
    subst v
    subst w
    exact Or.inl rfl
  · change w = x at a
    change v = y at b
    subst v
    subst w
    exact Or.inr rfl

theorem conditional_exact {f : Form} {p u v : Nat} :
    (u,v) ∈ conditionalAt f p ↔ Witness f p u v := by
  constructor
  · intro used
    obtain ⟨r,root,rest⟩ := List.mem_flatMap.mp used
    obtain ⟨s,hs,hit⟩ := List.mem_flatMap.mp rest
    obtain ⟨center,mid,first,second⟩ := pair_exact.mp hit
    obtain ⟨hr,pivot⟩ := List.mem_filter.mp root
    have rootEq : r.1 = p := beq_iff_eq.mp pivot
    rw [center] at first
    refine ⟨mid,?_,?_⟩
    · rcases tail_order rootEq first with eq | eq
      · exact Or.inr (eq ▸ hr)
      · exact Or.inl (eq ▸ hr)
    · rcases tail_order center second with eq | eq
      · exact Or.inr (eq ▸ hs)
      · exact Or.inl (eq ▸ hs)
  · rintro ⟨z,first,second⟩
    have foundLeft : ∃ r ∈ f,r.1 = p ∧ Wires.tailOf r v = some z := by
      rcases first with use | use
      · exact ⟨(p,z,v),use,rfl,(Wires.tailOf_exact ..).mpr (Or.inr ⟨rfl,rfl⟩)⟩
      · exact ⟨(p,v,z),use,rfl,(Wires.tailOf_exact ..).mpr (Or.inl ⟨rfl,rfl⟩)⟩
    have foundRight : ∃ s ∈ f,s.1 = v ∧ Wires.tailOf s z = some u := by
      rcases second with use | use
      · exact ⟨(v,u,z),use,rfl,(Wires.tailOf_exact ..).mpr (Or.inr ⟨rfl,rfl⟩)⟩
      · exact ⟨(v,z,u),use,rfl,(Wires.tailOf_exact ..).mpr (Or.inl ⟨rfl,rfl⟩)⟩
    obtain ⟨r,hr,root,rTail⟩ := foundLeft
    obtain ⟨s,hs,out,sTail⟩ := foundRight
    exact List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr root⟩,
      List.mem_flatMap.mpr ⟨s,hs,pair_exact.mpr ⟨out,z,by rwa [out],sTail⟩⟩⟩

theorem Witness.sound {f : Form} {p u v : Nat} (hit : Witness f p u v)
    {a : Nat → Bool} (valid : Source f a) (same : a p = a u) : a p = a v := by
  obtain ⟨m,first,second⟩ := hit
  have one : rowHolds (p,m,v) a := first.elim (valid _) (fun used =>
    (valid (p,v,m) used).elim Or.inr Or.inl)
  have two : rowHolds (v,u,m) a := second.elim (valid _) (fun used =>
    (valid (v,m,u) used).elim Or.inr Or.inl)
  exact Batch.DepthChain.conditional_equality a p u v m one two same

def transitions (f : Form) (p : Nat) : Edges :=
  (p,p) :: (Batch.learnedAt f p ++ conditionalAt f p)

theorem transition_cases {f : Form} {p u v : Nat} (used : (u,v) ∈ transitions f p) :
    (u = p ∧ v = p) ∨ (u = p ∧ recognizes f p v = true) ∨ Witness f p u v := by
  rcases List.mem_cons.mp used with same | other
  · cases same
    exact Or.inl ⟨rfl,rfl⟩
  rcases List.mem_append.mp other with seeded | later
  · unfold Batch.learnedAt at seeded
    obtain ⟨x,kept,e⟩ := List.mem_map.mp seeded
    have eq₁ : p = u := congrArg Prod.fst e
    have eq₂ : x = v := congrArg Prod.snd e
    have yes := (Bool.and_eq_true_iff.mp (List.mem_filter.mp kept).2).2
    exact Or.inr (Or.inl ⟨eq₁.symm,by simpa only [recognizes,eq₂] using yes⟩)
  · exact Or.inr (Or.inr (conditional_exact.mp later))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay
