import ResidualChoiceFrontierMajorityValueSplitMergeNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge

def crossed : Form := [[0,1,2],[3,1,4]]

theorem crossed_counterexample :
    Source crossed ([2,3] : List Nat).contains ∧ Collision crossed ([2,3] : List Nat).contains := by
  constructor
  · intro r hr
    simp only [crossed,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  · refine ⟨0,by decide,4,by decide,rfl,rfl,?_⟩
    have one : Arc (falseEdges (edges crossed) ([2,3] : List Nat).contains) 0 1 := .inl (by decide)
    have two : Arc (falseEdges (edges crossed) ([2,3] : List Nat).contains) 1 4 := .inl (by decide)
    exact (Relation.ReflTransGen.single one).tail two

theorem crossed_lift_rejected : liftTest crossed [2,3] = false :=
  Bool.eq_false_iff.mpr fun yes =>
    ((lifts_iff ..).mp ((liftTest_exact ..).mp yes)).2 crossed_counterexample.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
theorem crossed_sharing_rejected : checkSharing crossed = some false := by decide +kernel

def sharedStart : Form := [[0,1],[0,2]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
theorem shared_start_accepted : checkSharing sharedStart = some true := by decide +kernel

def parallelPaths : Form := [[0,1,2],[0,3,2]]

theorem parallel_faithful : Faithful parallelPaths := by
  apply (merge_faithful_iff _).mpr
  intro b source
  rintro ⟨u,hu,v,hv,offU,offV,walk⟩
  have first : u = 0 := by simpa [parallelPaths,starts] using hu
  have last : v = 2 := by simpa [parallelPaths,ends] using hv
  subst u
  subst v
  have interior (x : Nat) (used : [0,x,2] ∈ parallelPaths) : b x = true := by
    obtain ⟨w,hw,hit⟩ := source _ used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    · rw [offU] at hit
      contradiction
    · exact hit
    · rw [offV] at hit
      contradiction
  have one := interior 1 (by decide)
  have two := interior 3 (by decide)
  have blank : falseEdges (edges parallelPaths) b = [] := by
    simp [parallelPaths,edges,falseEdges,one,two]
  rw [blank] at walk
  have conflict : (0 : Nat) = 2 := walk_eq id (fun _ _ h => by simp [Arc] at h) walk
  contradiction

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
private theorem parallel_pair_declines : pairTest parallelPaths 0 2 = none := by decide +kernel

theorem parallel_sharing_declines : checkSharing parallelPaths = none := by
  have tests : pairTests parallelPaths = [none] := by
    change [pairTest parallelPaths 0 2] = _
    rw [parallel_pair_declines]
  have nonempty : parallelPaths.contains [] = false := by decide
  change (if parallelPaths.contains [] then some true else _) = none
  simp only [nonempty,Bool.false_eq_true,↓reduceIte,tests]
  rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge
