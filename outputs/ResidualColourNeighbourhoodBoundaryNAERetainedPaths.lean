import ResidualColourNeighbourhoodBoundaryNAERetainedPlan
import ResidualColourNeighbourhoodBoundaryNAESemanticFlip

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.PathFibre

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip
  (mix eval_triple_nae firstLiteral secondLiteral thirdLiteral)

set_option maxRecDepth 16500
set_option maxHeartbeats 2000000

def outsideName (x : Nat) : Nat := 2*x

def insideName (i j : Nat) : Nat := 4*i+2*j+1

def lift (l : Lit) : Lit := (outsideName l.1,l.2)

def privateNames (i : Nat) : List Nat :=
  [insideName i 0,insideName i 1]

def gate (r : Row) (i : Nat) : Formula :=
  let x := lift (firstLiteral r)
  let y := lift (secondLiteral r)
  let z := lift (thirdLiteral r)
  let p := insideName i 0
  let q := insideName i 1
  [[x,(p,true),(q,true)],[y,(p,false),(q,false)],
   [y,(p,true),(q,false)],[z,(p,false),(q,true)]]

def image (f : Formula) : Formula := f.zipIdx.flatMap (fun p => gate p.1 p.2)

def hidden (f : Formula) : List Nat := f.zipIdx.flatMap (fun p => privateNames p.2)

theorem outside_not_hidden (f : Formula) (x : Nat) : outsideName x ∉ hidden f := by
  intro found
  obtain ⟨⟨r,i⟩,_,there⟩ := List.mem_flatMap.mp found
  simp only [privateNames,List.mem_cons,List.not_mem_nil,or_false] at there
  unfold outsideName insideName at there
  omega

theorem inside_is_hidden {f : Formula} {r : Row} {i : Nat}
    (used : (r,i) ∈ f.zipIdx) {j : Nat} (small : j < 2) : insideName i j ∈ hidden f := by
  refine List.mem_flatMap.mpr ⟨(r,i),used,?_⟩
  have choices : j = 0 ∨ j = 1 := by omega
  rcases choices with rfl | rfl <;> simp [privateNames]

/-- Each constraint of the source has one private edge. The four rows
use the two diagonal and two off-diagonal signed pairs on that edge. -/
theorem gate_interior_edge {f : Formula} {r : Row} {i : Nat} (used : (r,i) ∈ f.zipIdx) :
    (gate r i).map (fun c => (interior (hidden f) c).map Prod.fst) =
      [[insideName i 0,insideName i 1],[insideName i 0,insideName i 1],
       [insideName i 0,insideName i 1],[insideName i 0,insideName i 1]] := by
  have in₀ := inside_is_hidden used (j := 0) (by decide)
  have in₁ := inside_is_hidden used (j := 1) (by decide)
  simp [gate,interior,lift,outside_not_hidden,in₀,in₁]

theorem image_inside_two {f : Formula} {r : Row} (used : r ∈ image f) :
    (interior (hidden f) r).length = 2 := by
  obtain ⟨⟨c,i⟩,entry,there⟩ := List.mem_flatMap.mp used
  have order := gate_interior_edge entry
  have names : (interior (hidden f) r).map Prod.fst ∈
      (gate c i).map (fun w => (interior (hidden f) w).map Prod.fst) :=
    List.mem_map_of_mem (f := fun w => (interior (hidden f) w).map Prod.fst) there
  rw [order] at names
  simp only [List.mem_cons,List.not_mem_nil,or_false] at names
  have size : ((interior (hidden f) r).map Prod.fst).length = 2 := by
    rcases names with same | same | same | same <;> rw [same] <;> rfl
  exact (List.length_map Prod.fst).symm.trans size

theorem fits_image (f : Formula) : fits (image f) (hidden f) = true :=
  (fits_iff _ _).mpr (fun _ used => (image_inside_two used).le)

theorem private_scopes_disjoint {i k : Nat} (different : i ≠ k) {x : Nat}
    (left : x ∈ privateNames i) (right : x ∈ privateNames k) : False := by
  simp only [privateNames,List.mem_cons,List.not_mem_nil,or_false,insideName] at left right
  omega

private theorem separated_names (x i j k : Nat) (different : j ≠ k) :
    [outsideName x,insideName i j,insideName i k].Nodup := by
  refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,by simp⟩⟩
  · intro member
    simp only [List.mem_cons,List.not_mem_nil,or_false,outsideName,insideName] at member
    omega
  · intro member
    have same := List.mem_singleton.mp member
    unfold insideName at same
    omega

theorem image_exact_three (f : Formula) : (image f).IsExactThreeDistinct := by
  intro r used
  obtain ⟨⟨c,i⟩,_,there⟩ := List.mem_flatMap.mp used
  simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at there
  rcases there with rfl | rfl | rfl | rfl
  · exact ⟨rfl,separated_names (firstLiteral c).1 i 0 1 (by decide)⟩
  · exact ⟨rfl,separated_names (secondLiteral c).1 i 0 1 (by decide)⟩
  · exact ⟨rfl,separated_names (secondLiteral c).1 i 0 1 (by decide)⟩
  · exact ⟨rfl,separated_names (thirdLiteral c).1 i 0 1 (by decide)⟩

theorem image_outside_one {f : Formula} {r : Row} (used : r ∈ image f) :
    (exterior (hidden f) r).length = 1 := by
  have total : (interior (hidden f) r ++ exterior (hidden f) r).length = r.length :=
    (List.filter_append_perm (fun l : Lit => (hidden f).contains l.1) r).length_eq
  rw [List.length_append,image_inside_two used,((image_exact_three f) r used).1] at total
  omega

private def forbiddenPair (r : Bool × Bool × Bool) : Bool × Bool :=
  if r.1 then (r.2.1,r.2.2) else (!r.2.1,!r.2.2)

private theorem rejects_exactly_one :
    ∀ a s t p q : Bool,
      (mix a (p == s) (q == t) ≠ true) ↔ (p,q) = forbiddenPair (a,s,t) := by
  decide

/-- With the exterior fixed, each signed row on the two interior names
excludes one of their four assignments. -/
theorem two_internal_names_need_four_to_reject (rows : List (Bool × Bool × Bool))
    (short : rows.length < 4) :
    ∃ p q : Bool, ∀ r ∈ rows, mix r.1 (p == r.2.1) (q == r.2.2) = true := by
  classical
  by_contra no
  let states : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
  have appears : states.Subperm (rows.map forbiddenPair) := by
    apply List.subperm_of_subset (by decide)
    intro bits _
    by_contra missing
    apply no
    refine ⟨bits.1,bits.2,fun r used => ?_⟩
    by_contra rejects
    have exactPair := (rejects_exactly_one r.1 r.2.1 r.2.2 bits.1 bits.2).mp rejects
    exact missing (List.mem_map.mpr ⟨r,used,exactPair.symm⟩)
  have enough : 4 ≤ rows.length := by simpa [states] using appears.length_le
  omega

private def condition (x y z p q : Bool) : Bool :=
  mix x p q && mix y (!p) (!q) && mix y p (!q) && mix z (!p) q

private def choiceP (x y : Bool) : Bool := if x = y then !y else !x

private def choiceQ (x y : Bool) : Bool := if x = y then y else !x

private theorem local_sound :
    ∀ x y z p q : Bool, condition x y z p q = true → mix x y z = true := by decide

private theorem local_complete :
    ∀ x y z : Bool, mix x y z = true → condition x y z (choiceP x y) (choiceQ x y) = true := by
  decide

private theorem nae_cons (a : Nat → Bool) (r : Row) (f : Formula) :
    CNF.evalNAE a (r::f) = (CNF.evalNAE a [r] && f.evalNAE a) := by
  simp only [CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Bool.and_true]
  ac_rfl

private theorem gate_value (a : Nat → Bool) (r : Row) (i : Nat) :
    (gate r i).evalNAE a = condition ((lift (firstLiteral r)).eval a)
      ((lift (secondLiteral r)).eval a) ((lift (thirdLiteral r)).eval a)
      (a (insideName i 0)) (a (insideName i 1)) := by
  simp only [gate,nae_cons a _ (_::_),eval_triple_nae,condition,Literal.eval,beq_true,beq_false,Bool.and_assoc]

private theorem source_row {r : Row} (arity : r.length = 3) (a : Nat → Bool) :
    Mix a r ↔ mix ((firstLiteral r).eval a) ((secondLiteral r).eval a)
      ((thirdLiteral r).eval a) = true := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp arity
  change Mix a [x,y,z] ↔ mix (x.eval a) (y.eval a) (z.eval a) = true
  rw [← eval_triple_nae a x y z,models_iff]
  simp

private def value (r : Row) (a : Nat → Bool) (j : Nat) : Bool :=
  let x := (firstLiteral r).eval a
  let y := (secondLiteral r).eval a
  if j = 0 then choiceP x y else choiceQ x y

def modelAt (f : Formula) (a : Nat → Bool) (v : Nat) : Bool :=
  if (hidden f).contains v then value (f.getD (v/4) []) a ((v%4)/2) else a (v/2)

private theorem model_outside (f : Formula) (a : Nat → Bool) (v : Nat) :
    modelAt f a (outsideName v) = a v := by
  have off := outside_not_hidden f v
  rw [modelAt,ite_eq_right (fun yes => off (List.contains_iff_mem.mp yes))]
  simp [outsideName]

private theorem model_inside {f : Formula} {r : Row} {i : Nat} (used : (r,i) ∈ f.zipIdx)
    (a : Nat → Bool) {j : Nat} (small : j < 2) :
    modelAt f a (insideName i j) = value r a j := by
  have inH := inside_is_hidden used small
  have index : f[i]? = some r := List.mem_zipIdx_iff_getElem?.mp used
  have block : (insideName i j)/4 = i := by unfold insideName; omega
  have slot : ((insideName i j)%4)/2 = j := by unfold insideName; omega
  simp [modelAt,inH,block,index,slot,value]

theorem boundary_image {f : Formula} (shape : f.IsExactThreeDistinct) (a : Nat → Bool) :
    Boundary (image f) (hidden f) (fun v => a (v/2)) ↔ f.evalNAE a = true := by
  constructor
  · rintro ⟨model,works,out⟩
    apply (models_iff a f).mpr
    intro r used
    obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp used
    have entry : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr index
    have found : r ∈ f := List.mem_iff_getElem?.mpr ⟨i,index⟩
    have gateWorks := (CNF.evalNAE_flatMap_eq_true_iff ..).mp works (r,i) entry
    change (gate r i).evalNAE model = true at gateWorks
    rw [gate_value] at gateWorks
    have restore (l : Lit) : (lift l).eval model = l.eval a := by
      have eq := out (outsideName l.1) (outside_not_hidden f l.1)
      change (model (outsideName l.1) == l.2) = (a l.1 == l.2)
      rw [eq]
      simp [outsideName]
    simp only [restore] at gateWorks
    exact (source_row (shape r found).1 a).mpr (local_sound _ _ _ _ _ gateWorks)
  · intro good
    refine ⟨modelAt f a,?_,fun v off => by simp [modelAt,off]⟩
    apply (CNF.evalNAE_flatMap_eq_true_iff ..).mpr
    rintro ⟨r,i⟩ used
    change (gate r i).evalNAE (modelAt f a) = true
    rw [gate_value]
    have index : f[i]? = some r := List.mem_zipIdx_iff_getElem?.mp used
    have found : r ∈ f := List.mem_iff_getElem?.mpr ⟨i,index⟩
    have hit := (source_row (shape r found).1 a).mp ((models_iff _ _).mp good r found)
    have restore (l : Lit) : (lift l).eval (modelAt f a) = l.eval a := by
      simp [lift,Literal.eval,model_outside]
    have a₀ := model_inside used a (j := 0) (by decide)
    have a₁ := model_inside used a (j := 1) (by decide)
    simp only [restore,a₀,a₁]
    exact local_complete _ _ _ hit

theorem image_sat {f : Formula} (shape : f.IsExactThreeDistinct) :
    (image f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,works⟩
    let b := fun x => a (outsideName x)
    apply Exists.intro b
    apply (models_iff b f).mpr
    intro r used
    obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp used
    have entry : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr index
    have gateWorks := (CNF.evalNAE_flatMap_eq_true_iff ..).mp works (r,i) entry
    change (gate r i).evalNAE a = true at gateWorks
    rw [gate_value] at gateWorks
    change condition ((firstLiteral r).eval b) ((secondLiteral r).eval b) ((thirdLiteral r).eval b)
      (a (insideName i 0)) (a (insideName i 1)) = true at gateWorks
    exact (source_row (shape r used).1 b).mpr (local_sound _ _ _ _ _ gateWorks)
  · rintro ⟨a,good⟩
    obtain ⟨b,lifts,_⟩ := (boundary_image shape a).mpr good
    exact ⟨b,lifts⟩

#print axioms gate_interior_edge
#print axioms private_scopes_disjoint
#print axioms fits_image
#print axioms image_exact_three
#print axioms image_outside_one
#print axioms two_internal_names_need_four_to_reject
#print axioms boundary_image
#print axioms image_sat

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.PathFibre

