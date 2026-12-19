import ResidualChoiceFrontierMajorityValueSplitSignedOrientation

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation

def binaryLift (b : Nat → Bool) : Assignment := fun v => code (b v) false

theorem common_binary_lift {f : Form} {b : Nat → Bool} (model : Source f b) :
    Holds (merge (orient f (findOrder f b))) (binaryLift b) := by
  intro t used
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp used
  have pair := findOrder_pairs model seen
  have same (v : Bool) : code v v = code v false := by cases v <;> rfl
  apply (block_exact r _).mpr
  simp only [binaryLift,code_reads]
  refine ⟨(orient_preserves ..).mpr model r seen,?_,(same _).symm,?_⟩
  · rw [← pair,same]
  · rw [pair,same]

def unionModel (t : Triple) (a : Assignment) : Prop := ∃ turn,eval (block (row t turn)) a = true

theorem union_binary_exact (t : Triple) (b : Nat → Bool) :
    unionModel t (binaryLift b) ↔ rowHolds t b := by
  constructor
  · rintro ⟨turn,good⟩
    have ok := ((block_exact ..).mp good).1
    apply (row_preserves t turn b).mp
    simpa only [rowHolds,binaryLift,code_reads] using ok
  · intro ok
    have model : Source [t] b := fun _ h => List.mem_singleton.mp h ▸ ok
    have lifted := common_binary_lift model
    have present : (t,0) ∈ [t].zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr rfl
    exact ⟨findOrder [t] b 0,lifted _ (List.mem_map_of_mem (List.mem_map_of_mem present))⟩

private def point (a : Assignment) : Value × Value × Value := (a 0,a 1,a 2)

private def one (v : Nat) (x : Nat) : Bool := x == v

private def bad (x : Nat) : Bool := x != 0

theorem no_majority_extension_of_union (op : Operations) (R : Assignment → Prop) (closed : ClosedBy op R)
    (exactProjection : ∀ a,(∃ x,R x ∧ point x = point a) ↔ unionModel (0,1,2) a) : False := by
  obtain ⟨u,hu,uv⟩ := (exactProjection (binaryLift (one 2))).mpr
    ((union_binary_exact ..).mpr (.inl rfl))
  obtain ⟨v,hv,vv⟩ := (exactProjection (binaryLift (one 1))).mpr
    ((union_binary_exact ..).mpr (.inr rfl))
  obtain ⟨w,hw,wv⟩ := (exactProjection (binaryLift (fun _ => true))).mpr
    ((union_binary_exact ..).mpr (.inl rfl))
  change (u 0,u 1,u 2) = (before,before,escape) at uv
  change (v 0,v 1,v 2) = (before,escape,before) at vv
  change (w 0,w 1,w 2) = (escape,escape,escape) at wv
  simp only [Prod.mk.injEq] at uv vv wv
  have output : point (combineBy op u v w) = point (binaryLift bad) := by
    change (op.apply 0 (u 0) (v 0) (w 0),op.apply 1 (u 1) (v 1) (w 1),op.apply 2 (u 2) (v 2) (w 2)) =
      (before,escape,escape)
    rw [uv.1,uv.2.1,uv.2.2,vv.1,vv.2.1,vv.2.2,wv.1,wv.2.1,wv.2.2,op.left,op.right,op.middle]
  have invalid := (exactProjection (binaryLift bad)).mp ⟨_,closed u v w hu hv hw,output⟩
  have impossible := (union_binary_exact ..).mp invalid
  change (false = true ∨ false = true) at impossible
  exact impossible.elim (by decide) (by decide)

theorem union_not_majority_closed (op : Operations) : ¬ ClosedBy op (unionModel (0,1,2)) := by
  intro closed
  apply no_majority_extension_of_union op _ closed
  intro a
  constructor
  · rintro ⟨x,⟨turn,holds⟩,aligned⟩
    refine ⟨turn,(eval_congr ?_).symm.trans holds⟩
    intro v hv
    change v ∈ [(row (0,1,2) turn).1,(row (0,1,2) turn).2.1,(row (0,1,2) turn).2.2] at hv
    change (x 0,x 1,x 2) = (a 0,a 1,a 2) at aligned
    simp only [Prod.mk.injEq] at aligned
    cases turn <;> simp [row] at hv <;> rcases hv with rfl | rfl | rfl <;> tauto
  · intro good
    exact ⟨a,good,rfl⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation
