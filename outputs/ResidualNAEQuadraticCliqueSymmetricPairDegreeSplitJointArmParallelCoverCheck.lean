import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelCoverWidth

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem parallel_point_score (a : Int) (vs : List JointPoint) (q h : Int) :
    pointScore (parallelVectors a vs) q h ↔ (h,a*h+q)∈jointSupport vs := by
  simp only [mem_joint_support]
  change pointScore (parallelVectors a vs) q h↔pointScore vs h (a*h+q)
  induction vs generalizing q h with
  | nil =>
    simp only [parallelVectors,List.map_nil,pointScore,jointPoints,List.mem_singleton,Prod.mk.injEq]
    constructor <;> intro e <;> rcases e with ⟨e₁,e₂⟩
    · simp [e₁,e₂]
    · simp [e₁] at e₂
      simp [e₁,e₂]
  | cons v vs ih =>
    change pointScore ((parallelValue a v,v.1)::parallelVectors a vs) q h ↔ _
    rw [point_score_cons,point_score_cons]
    simp only [ih]
    unfold parallelValue
    rw [show a*(h-v.1)+(q-(v.2-a*v.1))=a*h+q-v.2 by ring,
      show a*(h+v.1)+(q+(v.2-a*v.1))=a*h+q+v.2 by ring]

def parallelCap (ls : List AffineValue) : Nat := 3*ls.length^3

def affinePointCovered (ls : List AffineValue) (p : JointPoint) : Bool :=
  ls.any fun l => p.2==affineAt l p.1

theorem affine_point_covered_exact (ls : List AffineValue) (p : JointPoint) :
    affinePointCovered ls p=true ↔ ∃ l∈ls,OnAffineLine l p := by
  simp [affinePointCovered,List.any_eq_true,OnAffineLine]

def parallelFiberCovered (ls : List AffineValue) (a q : Int) (samples : FiberSamples) : Bool :=
  if ls.contains (a,q) then true
  else samples.elim false (fun xs => xs.all fun x=>affinePointCovered ls (x,a*x+q))

theorem parallel_fiber_covered_exact {ls : List AffineValue} {a q : Int} {P : Int→Prop} {samples : FiberSamples}
    (exactSamples : SamplesExact ls.length P samples) :
    parallelFiberCovered ls a q samples=true ↔
      ∀ x,P x → ∃ l∈ls,OnAffineLine l (x,a*x+q) := by
  by_cases present : (a,q)∈ls
  · have hc : ls.contains (a,q)=true := by simp [List.contains_eq_mem,present]
    rw [parallelFiberCovered,ite_eq_left hc]
    constructor
    · intro _ x _
      exact ⟨(a,q),present,rfl⟩
    · intro _
      rfl
  · have hc : ¬ls.contains (a,q)=true := by simp [List.contains_eq_mem,present]
    rw [parallelFiberCovered,ite_eq_right hc]
    cases samples with
    | some xs =>
      change ((xs.all fun x=>affinePointCovered ls (x,a*x+q))=true) ↔ _
      rw [List.all_eq_true]
      constructor
      · intro checked x hx
        exact (affine_point_covered_exact _ _).mp (checked x ((exactSamples.2.2 x).mpr hx))
      · intro cover x hx
        exact (affine_point_covered_exact _ _).mpr (cover x ((exactSamples.2.2 x).mp hx))
    | none =>
      change false=true ↔ _
      constructor
      · intro h
        contradiction
      · intro cover
        exfalso
        obtain ⟨xs,nodup,count,valid⟩ := exactSamples
        let put (x : Int) : JointPoint := (x,a*x+q)
        let ps := xs.toFinset.image put
        have inj : Function.Injective put := fun x y h=>congrArg Prod.fst h
        have large : ls.length<ps.card := by
          unfold ps
          rwa [Finset.card_image_of_injective _ inj,List.toFinset_card_of_nodup nodup]
        apply present
        apply affine_cover_rich_line (ps:=ps) _ _ large
        · intro p hp
          obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
          rfl
        · intro p hp
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
          exact cover x (valid x (List.mem_toFinset.mp hx))
def parallelCoverAt (ls : List AffineValue) (a : Int) (vs : List JointPoint) : Option Bool :=
  let pv := parallelVectors a vs
  (cappedScoreRun (parallelCap ls) pv).map fun table =>
    let keys := table.map Prod.fst
    let samples := fiberSampleRun ls.length keys pv
    keys.all fun q=>parallelFiberCovered ls a q (fiberSampleLookup samples q)

theorem capped_score_keys_cover {cap : Nat} {vs : List JointPoint} {table : ScoreRangeTable}
    (first : cappedScoreRun cap vs=some table) :
    ∀ q∈fieldValues (vs.map Prod.fst),q∈table.map Prod.fst := by
  intro q h
  obtain ⟨row,mem,eq⟩ := capped_score_row_for_key cap vs first q h
  rw [← eq]
  exact List.mem_map_of_mem mem

theorem parallel_cover_at_exact {ls : List AffineValue} {a : Int} {vs : List JointPoint} {o : Bool}
    (hit : parallelCoverAt ls a vs=some o) :
    o=true ↔ AffineLineCover ls vs := by
  let pv := parallelVectors a vs
  cases first : cappedScoreRun (parallelCap ls) pv with
  | none => simp [parallelCoverAt,pv,first] at hit
  | some table =>
    let keys := table.map Prod.fst
    let samples := fiberSampleRun ls.length keys pv
    have e : keys.all (fun q=>parallelFiberCovered ls a q (fiberSampleLookup samples q))=o := by
      simpa [parallelCoverAt,pv,first,keys,samples] using hit
    have cover := capped_score_keys_cover first
    have exactFiber (q : Int) : parallelFiberCovered ls a q (fiberSampleLookup samples q)=true ↔
        ∀ x,pointScore pv q x→∃ l∈ls,OnAffineLine l (x,a*x+q) :=
      parallel_fiber_covered_exact (fiber_sample_run_exact ls.length keys pv cover q)
    rw [← e,List.all_eq_true]
    constructor
    · intro passed p hp
      let q := parallelValue a p
      have eq : a*p.1+q=p.2 := by unfold q parallelValue; ring
      have actual : pointScore pv q p.1 := by
        apply (parallel_point_score a vs q p.1).mpr
        rw [eq,Prod.eta]
        exact hp
      have localPass := (exactFiber q).mp (passed q (cover q (point_score_key pv actual))) _ actual
      rwa [eq,Prod.eta] at localPass
    · intro all q _
      apply (exactFiber q).mpr
      intro x hx
      exact all _ ((parallel_point_score a vs q x).mp hx)

theorem parallel_cover_at_complete {ls : List AffineValue} {a : Int} {vs : List JointPoint}
    (width : parallelWidth a vs≤parallelCap ls) :
    ∃ o,parallelCoverAt ls a vs=some o := by
  obtain ⟨table,first⟩ := capped_score_run_complete (parallelCap ls) (parallelVectors a vs) width
  refine ⟨(table.map Prod.fst).all (fun q=>parallelFiberCovered ls a q
    (fiberSampleLookup (fiberSampleRun ls.length (table.map Prod.fst) (parallelVectors a vs)) q)),?_⟩
  simp [parallelCoverAt,first]

def parallelCoverCheck (ls : List AffineValue) (vs : List JointPoint) : Bool :=
  ls.any fun l=>parallelCoverAt ls l.1 vs==some true

theorem parallel_cover_check_exact (ls : List AffineValue) (vs : List JointPoint) :
    parallelCoverCheck ls vs=true ↔ AffineLineCover ls vs := by
  unfold parallelCoverCheck
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l,_,hit⟩
    exact (parallel_cover_at_exact (beq_iff_eq.mp hit)).mp rfl
  · intro cover
    obtain ⟨l,mem,width⟩ := affine_cover_parallel_width cover
    obtain ⟨o,decided⟩ := parallel_cover_at_complete (ls:=ls) width
    have good := (parallel_cover_at_exact decided).mpr cover
    rw [good] at decided
    exact ⟨l,mem,beq_iff_eq.mpr decided⟩

theorem parallel_cover_controls :
    parallelCoverCheck [(0,0)] ((List.range 14).map fun i=>(((2^i:Nat):Int),0))=true ∧
    parallelCoverCheck [(0,0),(0,1),(0,-1)] [(3,1),(1,0)]=true ∧
    parallelCoverCheck [(0,0),(0,1)] [(1,0),(0,1)]=false ∧
    parallelCoverCheck [(0,0),(1,0)] [(2,0),(0,1)]=false := by decide

#print axioms parallel_point_score
#print axioms parallel_fiber_covered_exact
#print axioms parallel_cover_at_exact
#print axioms parallel_cover_check_exact
#print axioms parallel_cover_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective


