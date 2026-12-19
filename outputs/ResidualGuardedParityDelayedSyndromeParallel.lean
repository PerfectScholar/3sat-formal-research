import ResidualGuardedParityDelayedSyndromePeriodsCore
import ResidualAffineWidthTwo

/-! Two affine cosets with the same direction can be joined exactly over the Boolean field. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open Periods (linear linear_add)
open Cslib.Logic.PL Cslib.Complexity

def zeroRow (e : Eqn) : Eqn := ⟨e.vars,false⟩

def directions (F : Equations) : Equations := F.map zeroRow

def entails (F G : Equations) : Bool := G.all (fun e => AffineWidthTwo.implies (F,e))

theorem entails_exact (F G : Equations) :
    entails F G = true ↔ ∀ a, F.Holds a → G.Holds a := by
  simp only [entails,List.all_eq_true,AffineWidthTwo.implies_exact]
  exact ⟨fun h a hf e he => h e he a hf,fun h e he a hf => h a hf e he⟩

def parallel (F G : Equations) : Bool :=
  entails (directions F) (directions G) && entails (directions G) (directions F)

theorem parallel_exact (F G : Equations) :
    parallel F G = true ↔ ∀ a, (directions F).Holds a ↔ (directions G).Holds a := by
  simp only [parallel,Bool.and_eq_true_iff,entails_exact]
  exact ⟨fun ⟨h,k⟩ a => ⟨h a,k a⟩,fun h => ⟨fun a => (h a).mp,fun a => (h a).mpr⟩⟩

theorem translated (F : Equations) (ref a : Assignment) (basis : F.Holds ref) :
    F.Holds a ↔ (directions F).Holds (fun v => a v+ref v) := by
  have cancellation (x y : Bool) : x+y = false ↔ x=y := by cases x <;> cases y <;> decide
  simp only [directions,AffineSystem.Holds,List.forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  change linear e.vars a = e.rhs ↔ linear e.vars (fun v => a v+ref v) = false
  have rhs : linear e.vars ref = e.rhs := basis e he
  rw [linear_add,cancellation,rhs]

def rightRhs (G : Equations) (e : Eqn) : Bool := !(AffineWidthTwo.implies (G,zeroRow e))

def reframe (F G : Equations) : Equations := F.map (fun e => ⟨e.vars,rightRhs G e⟩)

private theorem rightRhs_exact {F G : Equations}
    (same : ∀ a, (directions F).Holds a ↔ (directions G).Holds a)
    {e : Eqn} (he : e ∈ F) (a : Assignment) (sat : G.Holds a) :
    linear e.vars a = rightRhs G e := by
  have constant (x : Assignment) (hx : G.Holds x) : linear e.vars x = linear e.vars a := by
    have kerG := (translated G a x sat).mp hx
    have kerF := (same _).mpr kerG
    have zero := kerF (zeroRow e) (List.mem_map_of_mem he)
    change linear e.vars (fun v => x v+a v) = false at zero
    rw [linear_add] at zero
    exact (show ∀ x y : Bool, x+y = false → x=y from
      fun x y => by cases x <;> cases y <;> decide) _ _ zero
  by_cases b : linear e.vars a = false
  · have known : AffineWidthTwo.implies (G,zeroRow e) = true :=
      (AffineWidthTwo.implies_exact _ _).mpr (fun x hx => (constant x hx).trans b)
    simp only [rightRhs,known,Bool.not_true,b]
  · have off : AffineWidthTwo.implies (G,zeroRow e) = false :=
      Bool.eq_false_iff.mpr (fun h => b ((AffineWidthTwo.implies_exact _ _).mp h a sat))
    simp only [rightRhs,off,Bool.not_false]
    exact (show ∀ x : Bool, (x ≠ false) → x=true from fun x => by cases x <;> decide) _ b

theorem reframe_exact {F G : Equations}
    (same : ∀ a, (directions F).Holds a ↔ (directions G).Holds a)
    (existsG : ∃ ref : Assignment, G.Holds ref) (a : Assignment) :
    (reframe F G).Holds a ↔ G.Holds a := by
  have one (x : Assignment) (sat : G.Holds x) : (reframe F G).Holds x := by
    simp only [reframe,AffineSystem.Holds,List.forall_mem_map]
    exact fun _ he => rightRhs_exact same he x sat
  refine ⟨?_,one a⟩
  intro fit
  obtain ⟨ref,refSat⟩ := existsG
  have ker := (translated (reframe F G) ref a (one ref refSat)).mp fit
  have unchanged : directions (reframe F G) = directions F := by
    simp only [directions,reframe,List.map_map]
    rfl
  rw [unchanged] at ker
  exact (translated G ref a refSat).mpr ((same _).mp ker)

def changes (G : Equations) (e : Eqn) : Bool := e.rhs != rightRhs G e

theorem changes_exact (G : Equations) (e : Eqn) : changes G e = true ↔ e.rhs ≠ rightRhs G e := by
  simp [changes]

def combineRow (G : Equations) (p e : Eqn) : Eqn :=
  if changes G e then ⟨e.vars++p.vars,e.rhs+p.rhs⟩ else e

def rawJoin (F G : Equations) : Equations :=
  match F.find? (changes G) with
  | none => F
  | some p => F.map (combineRow G p)

private def target (G : Equations) (e : Eqn) (b : Bool) : Bool :=
  if b then rightRhs G e else e.rhs

private theorem twist (x y left right left' right' b : Bool)
    (pivot : right ≠ right') (selected : y = (if b then right' else right)) :
    (if left ≠ left' then x+y = left+right else x=left) ↔ x=(if b then left' else left) := by
  revert pivot selected
  cases x <;> cases y <;> cases left <;> cases right <;> cases left' <;> cases right' <;> cases b <;> decide

private theorem combineRow_exact (G : Equations) (p e : Eqn) (a : Assignment) (b : Bool)
    (visible : p.rhs ≠ rightRhs G p) (selected : linear p.vars a = target G p b) :
    (combineRow G p e).Holds a ↔ linear e.vars a = target G e b := by
  have addEval : linear (e.vars++p.vars) a = linear e.vars a + linear p.vars a := by
    simp only [linear,List.map_append,List.sum_append]
  have law := twist (linear e.vars a) (linear p.vars a) e.rhs p.rhs
    (rightRhs G e) (rightRhs G p) b visible selected
  by_cases h : e.rhs ≠ rightRhs G e
  · rw [combineRow,ite_eq_left ((changes_exact G e).mpr h)]
    change linear (e.vars++p.vars) a = e.rhs+p.rhs ↔ _
    rw [addEval]
    simpa only [ite_eq_left h,target] using law
  · have missing : changes G e ≠ true := fun seen => h ((changes_exact G e).mp seen)
    rw [combineRow,ite_eq_right missing]
    change linear e.vars a = e.rhs ↔ _
    simpa only [ite_eq_right h,target] using law

theorem rawJoin_exact (F G : Equations) (a : Assignment) :
    (rawJoin F G).Holds a ↔ F.Holds a ∨ (reframe F G).Holds a := by
  cases found : F.find? (changes G) with
  | none =>
    have h : (reframe F G).Holds a ↔ F.Holds a := by
      simp only [reframe,AffineSystem.Holds,List.forall_mem_map]
      apply forall_congr'
      intro e
      apply forall_congr'
      intro he
      have same : e.rhs = rightRhs G e := by
        by_contra different
        exact (List.find?_eq_none.mp found e he) ((changes_exact G e).mpr different)
      change linear e.vars a = rightRhs G e ↔ linear e.vars a = e.rhs
      rw [same]
    simp only [rawJoin,found,h,or_self]
  | some p =>
    have hp : p ∈ F := List.mem_of_find?_eq_some found
    have visible : p.rhs ≠ rightRhs G p := (changes_exact G p).mp (List.find?_some found)
    have choose (b : Bool) (selected : linear p.vars a = target G p b) :
        (rawJoin F G).Holds a ↔ ∀ e ∈ F, linear e.vars a = target G e b := by
      simp only [rawJoin,found,AffineSystem.Holds,List.forall_mem_map,combineRow_exact G p _ a b visible selected]
    have left (selected : linear p.vars a = p.rhs) : (rawJoin F G).Holds a ↔ F.Holds a := choose false selected
    have right (selected : linear p.vars a = rightRhs G p) :
        (rawJoin F G).Holds a ↔ (reframe F G).Holds a := by
      rw [choose true selected]
      simp only [reframe,AffineSystem.Holds,List.forall_mem_map,target,ite_true]
      rfl
    constructor
    · intro sat
      by_cases first : linear p.vars a = p.rhs
      · exact .inl ((left first).mp sat)
      · have second : linear p.vars a = rightRhs G p := by
          revert first visible
          generalize linear p.vars a = u
          generalize p.rhs = v
          generalize rightRhs G p = w
          cases u <;> cases v <;> cases w <;> decide
        exact .inr ((right second).mp sat)
    · rintro (sat | sat)
      · exact (left (sat p hp)).mpr sat
      · exact (right (sat _ (List.mem_map_of_mem hp))).mpr sat

def join (F G : Equations) : Equations :=
  let H := rawJoin F G
  AffineRows.normalize (XORSAT.labels H) H

theorem join_exact (F G : Equations) (same : parallel F G = true)
    (liveG : XORSAT.solve G = true) (a : Assignment) :
    (join F G).Holds a ↔ F.Holds a ∨ G.Holds a := by
  rw [join,AffineRows.normalize_eval,rawJoin_exact,reframe_exact ((parallel_exact F G).mp same)
    ((XORSAT.solve_eq_true_iff G).mp liveG)]

theorem join_count (F G : Equations) : (join F G).length ≤ F.length := by
  have size : (rawJoin F G).length = F.length := by
    unfold rawJoin
    split <;> simp
  exact (AffineRows.normalize_length _ _).trans_eq size

theorem join_scope (ns : List Nat) {F G : Equations} (good : Affine.scope ns F) :
    Affine.scope ns (join F G) := by
  have raw : Affine.scope ns (rawJoin F G) := by
    unfold rawJoin
    split
    · exact good
    · rename_i p found
      have hp := List.mem_of_find?_eq_some found
      intro out hit v hv
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hit
      unfold combineRow at hv
      split at hv
      · exact (List.mem_append.mp hv).elim (good e he v) (good p hp v)
      · exact good e he v hv
  intro e he v hv
  obtain ⟨premise,used,inside⟩ := XORSAT.mem_labels.mp ((AffineRows.normalize_board _ _ e he).subset hv)
  exact raw premise used v inside

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.reframe_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.join_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.join_count
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.join_scope
