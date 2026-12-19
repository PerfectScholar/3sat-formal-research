import ResidualChoiceFrontierMajorityValueSplitSignedSharing

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing

def sharedPair : Form := [(0,1,2),(0,3,2)]

def sharedEndpoint : Form := [(0,1,2),(0,3,4)]

theorem sharedPair_faithful : Faithful sharedPair := by
  apply (faithful_iff_controls sharedPair).mpr
  intro b _ v p q left right
  simp only [sharedPair,requests,rowRequests,List.flatMap_cons,List.flatMap_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at left right
  rcases left with l | l | l | l | l | l <;> rcases right with r | r | r | r | r | r
  all_goals
    have same : p = q := by omega
    exact congrArg b same

def endpointModel (x : Nat) : Bool := x == 2

theorem sharedEndpoint_model : Source sharedEndpoint endpointModel := by
  intro t present
  simp only [sharedEndpoint,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl <;> exact .inl rfl

theorem sharedEndpoint_loses_model : ¬ Lifts sharedEndpoint endpointModel := by
  intro h
  have phase := ((lift_exact sharedEndpoint endpointModel).mp h).2 0 2 4
    (by decide) (by decide) rfl
  exact (by decide : endpointModel 2 ≠ endpointModel 4) phase

theorem sharedEndpoint_nonfaithful : ¬ Faithful sharedEndpoint := fun h =>
  sharedEndpoint_loses_model ((h endpointModel).mpr sharedEndpoint_model)

theorem constant_lifts (f : Form) (b : Bool) : Lifts f (fun _ => b) :=
  (lift_exact f (fun _ => b)).mpr ⟨fun _ _ => .inl rfl,fun _ _ _ _ _ _ => rfl⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing
