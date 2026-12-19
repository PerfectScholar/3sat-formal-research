import ResidualHornSharedProductFactoredTransversalTriangleComponentMass
import ResidualAffineParityBoardProjection

/-! Restrict an affine board to the variables still read by its shortened CNF.
    Every point of the image has the same number of extensions. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Bits Covered worlds mem_worlds restrict_world)
open ConditionalMass (surviving)
open OverlapPeel (Uses)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions translated)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface

local notation "extendBits" => AffineClauseVolume.extend

set_option maxRecDepth 19000
set_option maxHeartbeats 3000000

def projectFormula (q : Query) : Query :=
  (BoardProjection.projected q.1 q.2.distinctVars,q.2)

def projectPrepared (q : Query) : Query := projectFormula (prepared q)

abbrev visible (q : Query) : Finset Nat := q.2.distinctVars.toFinset

theorem visible_subset {s : Finset Nat} {q : Query} (uses : Uses s q.2) : visible q ⊆ s := by
  intro v hv
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
  exact uses c hc (v,b) hb

theorem projected_scope (q : Query) : Covered (visible q) (projectFormula q).1 := by
  intro e he v hv
  exact List.mem_toFinset.mpr (BoardProjection.projected_scope e he hv)

theorem visible_uses (q : Query) : Uses (visible q) q.2 := by
  intro c hc l hl
  exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩))

private theorem eval_agrees {q : Query} {a b : Assignment}
    (same : ∀ v ∈ q.2.distinctVars,a v = b v) : q.2.eval a = q.2.eval b :=
  CNF.eval_congr (fun v hv => same v (CNF.mem_distinctVars.mpr hv))

private def readBits {s t : Finset Nat} (inside : t ⊆ s) (a : Bits s) : Bits t :=
  fun v => a ⟨v.val,inside v.property⟩

private theorem extend_readBits {s t : Finset Nat} (inside : t ⊆ s) (a : Bits s) {v : Nat} (hv : v ∈ t) :
    extendBits t (readBits inside a) v = extendBits s a v := by
  simp [AffineClauseVolume.extend,readBits,hv,inside hv]

private def addBits {s : Finset Nat} (a b : Bits s) : Bits s := fun v => a v + b v

private theorem extend_addBits {s : Finset Nat} (a b : Bits s) :
    extendBits s (addBits a b) = fun v => extendBits s a v + extendBits s b v := by
  funext v
  by_cases hv : v ∈ s <;> simp [AffineClauseVolume.extend,addBits,hv]
  rfl

private theorem addBits_cancel {s : Finset Nat} (a b : Bits s) : addBits (addBits a b) b = a := by
  funext v
  change (a v+b v)+b v = a v
  cases a v <;> cases b v <;> rfl

noncomputable def projectionKernel (F : Equations) (ns : Names) (s : Finset Nat) : Finset (Bits s) := by
  classical
  exact (worlds s (directions F)).filter fun a => ∀ v ∈ ns,extendBits s a v = false

theorem mem_projectionKernel {F : Equations} {ns : Names} {s : Finset Nat} {a : Bits s} :
    a ∈ projectionKernel F ns s ↔
      (directions F).Holds (extendBits s a) ∧ ∀ v ∈ ns,extendBits s a v = false := by
  classical
  simp only [projectionKernel,Finset.mem_filter,mem_worlds]

noncomputable def projectionEquiv {ordinary : Bool} {q : Query} {s : Finset Nat}
    (affine : Covered s q.1) (uses : Uses s q.2) :
    ↥(counted ordinary q s) ≃
      ↥(counted ordinary (projectFormula q) (visible q)) ×
        ↥(projectionKernel q.1 q.2.distinctVars s) := by
  classical
  let t := visible q
  let inside : t ⊆ s := visible_subset uses
  let I := ↥(counted ordinary (projectFormula q) t)
  let A := ↥(counted ordinary q s)
  have tracked (v : Nat) (hv : v ∈ q.2.distinctVars) : v ∈ t := List.mem_toFinset.mpr hv
  let read (a : A) : I := ⟨readBits inside a.val,mem_counted.mpr (by
    have accepted := mem_counted.mp a.property
    have agree (v : Nat) (hv : v ∈ q.2.distinctVars) :=
      (extend_readBits inside a.val (tracked v hv)).symm
    refine ⟨(BoardProjection.projected_exact q.1 q.2.distinctVars _).mpr ⟨_,accepted.1,agree⟩,?_⟩
    intro mode
    exact (eval_agrees agree).symm.trans (accepted.2 mode))⟩
  have lifts (r : I) : ∃ a : Bits s,q.1.Holds (extendBits s a) ∧ readBits inside a = r.val := by
    obtain ⟨b,fit,agrees⟩ := (BoardProjection.projected_exact q.1 q.2.distinctVars _).mp
      (mem_counted.mp r.property).1
    refine ⟨fun v => b v,mem_worlds.mp (restrict_world affine fit),?_⟩
    funext v
    exact (agrees v.val (List.mem_toFinset.mp v.property)).trans (by simp [AffineClauseVolume.extend,v.property])
  let lift (r : I) : Bits s := (lifts r).choose
  have liftBoard (r : I) : q.1.Holds (extendBits s (lift r)) := (lifts r).choose_spec.1
  have liftRead (r : I) : readBits inside (lift r) = r.val := (lifts r).choose_spec.2
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    refine ⟨read a,⟨addBits a.val (lift (read a)),mem_projectionKernel.mpr ⟨?_,?_⟩⟩⟩
    · rw [extend_addBits]
      exact (translated _ _ _ (liftBoard (read a))).mp (mem_counted.mp a.property).1
    · intro v hv
      have localMem := tracked v hv
      have eq := congrFun (liftRead (read a)) ⟨v,localMem⟩
      have same : extendBits s (lift (read a)) v = extendBits s a.val v := by
        simpa [read,readBits,AffineClauseVolume.extend,inside localMem] using eq
      rw [congrFun (extend_addBits ..) v,same]
      cases extendBits s a.val v <;> rfl
  · rintro ⟨r,k⟩
    let a := addBits k.val (lift r)
    have holds : q.1.Holds (extendBits s a) := by
      apply (translated _ _ _ (liftBoard r)).mpr
      have cancel : (fun v => extendBits s a v + extendBits s (lift r) v) = extendBits s k.val := by
        rw [← extend_addBits,show addBits a (lift r) = k.val from addBits_cancel k.val (lift r)]
      rw [cancel]
      exact (mem_projectionKernel.mp k.property).1
    refine ⟨a,mem_counted.mpr ⟨holds,?_⟩⟩
    intro mode
    have same : ∀ v ∈ q.2.distinctVars,extendBits s a v = extendBits t r.val v := by
      intro v hv
      have eq := congrArg (fun bits => extendBits t bits v) (liftRead r)
      rw [extend_readBits inside (lift r) (tracked v hv)] at eq
      rw [show extendBits s a v = extendBits s k.val v + extendBits s (lift r) v from congrFun (extend_addBits ..) v,
        (mem_projectionKernel.mp k.property).2 v hv,eq]
      cases extendBits t r.val v <;> rfl
    exact (eval_agrees same).trans ((mem_counted.mp r.property).2 mode)
  · intro a
    exact Subtype.ext (addBits_cancel a.val (lift (read a)))
  · rintro ⟨r,k⟩
    have key : readBits inside (addBits k.val (lift r)) = r.val := by
      rw [← liftRead r]
      funext v
      have hv := List.mem_toFinset.mp v.property
      have hz : k.val ⟨v.val,inside v.property⟩ = false := by
        simpa [AffineClauseVolume.extend,inside v.property] using (mem_projectionKernel.mp k.property).2 v.val hv
      change k.val ⟨v.val,inside v.property⟩ + lift r ⟨v.val,inside v.property⟩ =
        lift r ⟨v.val,inside v.property⟩
      rw [hz]
      cases lift r ⟨v.val,inside v.property⟩ <;> rfl
    apply Prod.ext
    · exact Subtype.ext key
    · have eq {a : A} (h : a.val = addBits k.val (lift r)) : read a = r := by
        apply Subtype.ext
        change readBits inside a.val = r.val
        rwa [h]
      apply Subtype.ext
      change addBits (addBits k.val (lift r)) (lift (read _)) = k.val
      rw [eq rfl,addBits_cancel]

theorem projection_card {ordinary : Bool} {q : Query} {s : Finset Nat}
    (affine : Covered s q.1) (uses : Uses s q.2) :
    (counted ordinary q s).card =
      (counted ordinary (projectFormula q) (visible q)).card *
        (projectionKernel q.1 q.2.distinctVars s).card := by
  simpa only [Fintype.card_prod,Fintype.card_coe] using
    Fintype.card_congr (projectionEquiv (ordinary := ordinary) affine uses)

def projectedSurvival (q : Query) : Option Ratio := quotient (projectPrepared q)

theorem projected_survival_exact {q : Query} {s : Finset Nat} {r : Ratio}
    (affine : Covered s q.1) (uses : Uses s q.2) (found : projectedSurvival q = some r) :
    0 < r.2 ∧ r.1 * (worlds s q.1).card = r.2 * (surviving s q.1 q.2).card := by
  have usesShort : Uses s (prepared q).2 := by
    intro c hc l hl
    obtain ⟨orig,hOrig,sub⟩ := shorten_origin hc
    exact uses orig hOrig l (sub.subset hl)
  have same : surviving s q.1 (shorten q) = surviving s q.1 q.2 := by
    classical
    ext a
    simp only [surviving,Finset.mem_filter]
    exact and_congr_right fun ha => by rw [shorten_exact (mem_worlds.mp ha)]
  have ⟨pos,law⟩ := quotient_exact (projected_scope (prepared q)) (visible_uses (prepared q)) found
  refine ⟨pos,?_⟩
  rw [← same]
  change r.1 * (counted false (prepared q) s).card = r.2 * (counted true (prepared q) s).card
  rw [projection_card (q := prepared q) (ordinary := false) affine usesShort,
    projection_card (q := prepared q) (ordinary := true) affine usesShort]
  simp only [← Nat.mul_assoc]
  exact congrArg (· * (projectionKernel q.1 (shorten q).distinctVars s).card) law

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
