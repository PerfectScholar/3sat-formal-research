import ResidualBorrowedCoverResourcesSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open scoped List

set_option maxRecDepth 19000
set_option maxHeartbeats 2100000

abbrev Pick := ChoicePair.Choice

def openEnd (f : Rows) (start finish : Pick) : Bool :=
  (start.1 != finish.1) && ChoicePath.compatible f start.2 finish.2

def adjacent (f : Rows) (xs : List Pick) (x : Pick) : List Pick :=
  xs.filter (ChoiceMatching.conflict f x)

def walk (f : Rows) (xs : List Pick) (start : Pick) : Nat → Pick → Option (List Pick)
  | 0, x => if openEnd f start x then some [x] else none
  | k+1, x => (adjacent f xs x).findSome? fun y => (walk f xs start k y).map (x :: ·)

def fromStart (f : Rows) (xs : List Pick) (x : Pick) : Option (List Pick) :=
  (walk f xs x 2 x).orElse fun _ => walk f xs x 3 x

def witness (f : Rows) (xs : List Pick) : Option (List Pick) :=
  xs.findSome? (fromStart f xs)

inductive Walk (f : Rows) (xs : List Pick) (start : Pick) : Nat → Pick → List Pick → Prop
  | stop {x} : x ∈ xs → openEnd f start x = true → Walk f xs start 0 x [x]
  | next {k x y ps} : x ∈ xs → ChoiceMatching.conflict f x y = true →
      Walk f xs start k y ps → Walk f xs start (k+1) x (x :: ps)

theorem walk_sound {f : Rows} {xs : List Pick} {start x : Pick} {n : Nat} {path : List Pick}
    (inside : x ∈ xs) (got : walk f xs start n x = some path) : Walk f xs start n x path := by
  induction n generalizing x path with
  | zero =>
    unfold walk at got
    split at got
    next h =>
      have same := Option.some.inj got
      subst path
      exact .stop inside h
    next => contradiction
  | succ k ih =>
    obtain ⟨_,y,_,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp got
    have hy : y ∈ adjacent f xs x := by
      rw [eq]
      simp
    obtain ⟨member,edge⟩ := List.mem_filter.mp hy
    cases look : walk f xs start k y with
    | none => simp [look] at hit
    | some rest =>
      simp only [look,Option.map_some,Option.some.injEq] at hit
      subst path
      exact .next inside edge (ih member look)

theorem walk_exists {f : Rows} {xs : List Pick} {start x : Pick} {n : Nat} {path : List Pick}
    (p : Walk f xs start n x path) : (walk f xs start n x).isSome = true := by
  induction p with
  | stop hx h => simp [walk,h]
  | @next k x y ps hx edge tail ih =>
    cases out : walk f xs start (k+1) x with
    | some _ => rfl
    | none =>
      have fail := List.findSome?_eq_none_iff.mp out
      have member : y ∈ xs := by cases tail <;> assumption
      have bad := fail y (List.mem_filter.mpr ⟨member,edge⟩)
      cases check : walk f xs start k y <;> simp_all

theorem witness_sound {f : Rows} {xs path : List Pick} (hit : witness f xs = some path) :
    ∃ a ∈ xs, Walk f xs a 2 a path ∨ Walk f xs a 3 a path := by
  obtain ⟨_,a,_,eq,out,_⟩ := List.findSome?_eq_some_iff.mp hit
  have ha : a ∈ xs := by rw [eq]; simp
  cases h : walk f xs a 2 a with
  | none =>
    have walkThree : walk f xs a 3 a = some path := by simpa [fromStart,h] using out
    exact ⟨a,ha,Or.inr (walk_sound ha walkThree)⟩
  | some p =>
    have same : some p = some path := by simpa [fromStart,h] using out
    exact ⟨a,ha,Or.inl (walk_sound ha (h.trans same))⟩

private theorem walk_length {f : Rows} {xs : List Pick} {start x : Pick} {n : Nat} {path : List Pick}
    (p : Walk f xs start n x path) : path.length = n+1 := by
  induction p with
  | stop => rfl
  | next _ _ _ ih => simp [ih]

theorem witness_size {f : Rows} {xs path : List Pick} (hit : witness f xs = some path) :
    path.length ≤ 4 := by
  obtain ⟨_,_,p | p⟩ := witness_sound hit
  · rw [walk_length p]; decide
  · rw [walk_length p]

private theorem witness_blocks_walk {f : Rows} {xs : List Pick} (noneFound : witness f xs = none)
    {start : Pick} (member : start ∈ xs) {path : List Pick} :
    ¬ (Walk f xs start 2 start path ∨ Walk f xs start 3 start path) := by
  have miss : fromStart f xs start = none := (List.findSome?_eq_none_iff.mp noneFound) start member
  cases h : walk f xs start 2 start with
  | some _ => simp [fromStart,h] at miss
  | none =>
    have gone : walk f xs start 3 start = none := by simpa [fromStart,h] using miss
    rintro (p | p)
    · have yes := walk_exists p
      simp [h] at yes
    · have yes := walk_exists p
      simp [gone] at yes

private theorem edge_cross {f : Rows} {a b : Pick} (h : ChoiceMatching.conflict f a b = true) : a.1 ≠ b.1 := by
  simpa only [ChoiceMatching.conflict,ChoiceMatching.Relations.conflict,Bool.and_eq_true_iff,bne_iff_ne]
    using (Bool.and_eq_true_iff.mp h).1

private theorem edge_or_open (f : Rows) {a b : Pick} (apart : a.1 ≠ b.1) :
    ChoiceMatching.conflict f a b = true ∨ openEnd f a b = true := by
  cases h : ChoicePath.compatible f a.2 b.2 <;>
    simp [ChoiceMatching.conflict,ChoiceMatching.Relations.conflict,openEnd,apart,h]

private theorem close_two {f : Rows} {xs : List Pick} (noneFound : witness f xs = none)
    {a b c : Pick} (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (first : ChoiceMatching.conflict f a b = true) (second : ChoiceMatching.conflict f b c = true)
    (apart : a.1 ≠ c.1) : ChoiceMatching.conflict f a c = true :=
  (edge_or_open f apart).resolve_right (fun h => witness_blocks_walk noneFound ha
    (Or.inl (.next ha first (.next hb second (.stop hc h)))))

private theorem close_three {f : Rows} {xs : List Pick} (noneFound : witness f xs = none)
    {a b c d : Pick} (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hd : d ∈ xs)
    (first : ChoiceMatching.conflict f a b = true) (second : ChoiceMatching.conflict f b c = true)
    (third : ChoiceMatching.conflict f c d = true) (apart : a.1 ≠ d.1) :
    ChoiceMatching.conflict f a d = true :=
  (edge_or_open f apart).resolve_right (fun h => witness_blocks_walk noneFound ha
    (Or.inr (.next ha first (.next hb second (.next hc third (.stop hd h))))))

private theorem near_iff (f : Rows) (xs : List Pick) (a b : Pick) :
    ChoiceMatching.near f xs a b = true ↔ (a = b ∨ ChoiceMatching.conflict f a b = true) ∨
      ∃ m ∈ xs, ChoiceMatching.conflict f a m = true ∧ ChoiceMatching.conflict f m b = true := by
  simp only [ChoiceMatching.near,ChoiceMatching.Relations.near,Bool.or_eq_true,Bool.and_eq_true_iff,
    beq_iff_eq,List.any_eq_true,ChoiceMatching.conflict]

private theorem near_symm {f : Rows} {xs : List Pick} {a b : Pick}
    (h : ChoiceMatching.near f xs a b = true) : ChoiceMatching.near f xs b a = true := by
  have edge (x y : Pick) : ChoiceMatching.conflict f x y = ChoiceMatching.conflict f y x := by
    have flip : (x.1 != y.1) = (y.1 != x.1) := Bool.eq_iff_iff.mpr (by simp [bne_iff_ne,ne_comm])
    simp only [ChoiceMatching.conflict,ChoiceMatching.Relations.conflict,flip,
      ChoiceLeaf.compatible_symm f x.2 y.2]
  rcases (near_iff ..).mp h with (rfl | direct) | ⟨m,hm,one,two⟩
  · exact (near_iff ..).mpr (Or.inl (Or.inl rfl))
  · exact (near_iff ..).mpr (Or.inl (Or.inr ((edge a b).symm.trans direct)))
  · exact (near_iff ..).mpr (Or.inr ⟨m,hm,(edge m b).symm.trans two,(edge a m).symm.trans one⟩)

private theorem extend_near {f : Rows} {xs : List Pick} (noneFound : witness f xs = none)
    {a b c : Pick} (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (fromA : ChoiceMatching.near f xs a b = true) (toC : ChoiceMatching.conflict f b c = true) :
    ChoiceMatching.near f xs a c = true := by
  apply (near_iff ..).mpr
  rcases (near_iff ..).mp fromA with (rfl | one) | ⟨m,hm,first,second⟩
  · exact Or.inl (Or.inr toC)
  · exact Or.inr ⟨b,hb,one,toC⟩
  · by_cases apart : a.1 ≠ c.1
    · exact Or.inl (Or.inr (close_three noneFound ha hm hb hc first second toC apart))
    · have separated : m.1 ≠ c.1 := fun eq => (edge_cross first) ((not_ne_iff.mp apart).trans eq.symm)
      exact Or.inr ⟨m,hm,first,close_two noneFound hm hb hc second toC separated⟩

private theorem near_trans {f : Rows} {xs : List Pick} (noneFound : witness f xs = none)
    {a b c : Pick} (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (fromA : ChoiceMatching.near f xs a b = true) (toC : ChoiceMatching.near f xs b c = true) :
    ChoiceMatching.near f xs a c = true := by
  rcases (near_iff ..).mp toC with (rfl | one) | ⟨m,hm,first,second⟩
  · exact fromA
  · exact extend_near noneFound ha hb hc fromA one
  · exact extend_near noneFound ha hm hc (extend_near noneFound ha hb hm fromA first) second

private theorem conflict_iff_near_cross {f : Rows} {xs : List Pick} (noneFound : witness f xs = none)
    {a b : Pick} (ha : a ∈ xs) (hb : b ∈ xs) (apart : a.1 ≠ b.1) :
    ChoiceMatching.near f xs a b = true ↔ ChoiceMatching.conflict f a b = true := by
  constructor
  · intro h
    rcases (near_iff ..).mp h with (rfl | e) | ⟨m,hm,first,second⟩
    · exact (apart rfl).elim
    · exact e
    · exact close_two noneFound ha hm hb first second apart
  · exact fun h => (near_iff ..).mpr (Or.inl (Or.inr h))

/-- Every failure of resource labels has a path with two or three edges and an
    open cross-group pair at its ends. The labels are recovered by the existing
    two-hop recognizer when neither path exists. -/
theorem absence_recognized {f : Rows} {xs : List Pick} (noneFound : witness f xs = none) :
    ChoiceMatching.verified f (ChoiceMatching.tags f xs) = true := by
  apply (ChoiceMatching.verified_iff ..).mpr
  intro a ha b hb apart
  have labelEq : ChoiceMatching.label f xs a = ChoiceMatching.label f xs b ↔
      ChoiceMatching.near f xs a b = true := by
    constructor
    · intro same
      have af := ChoiceMatching.Relations.label_found (compat := fun x y => ChoicePath.compatible f x.2 y.2) ha
      have bf := ChoiceMatching.Relations.label_found (compat := fun x y => ChoicePath.compatible f x.2 y.2) hb
      change ChoiceMatching.label f xs a ∈ xs ∧ ChoiceMatching.near f xs a (ChoiceMatching.label f xs a) = true at af
      change ChoiceMatching.label f xs b ∈ xs ∧ ChoiceMatching.near f xs b (ChoiceMatching.label f xs b) = true at bf
      rw [← same] at bf
      exact near_trans noneFound ha af.1 hb af.2 (near_symm bf.2)
    · intro close
      have found : xs.find? (ChoiceMatching.near f xs a) = xs.find? (ChoiceMatching.near f xs b) := by
        apply List.find?_congr
        intro x hx
        exact Bool.eq_iff_iff.mpr ⟨near_trans noneFound hb ha hx (near_symm close),
          near_trans noneFound ha hb hx close⟩
      unfold ChoiceMatching.label ChoiceMatching.Relations.label
      change (xs.find? (ChoiceMatching.near f xs a)).getD a = (xs.find? (ChoiceMatching.near f xs b)).getD b
      rw [found]
      cases h : xs.find? (ChoiceMatching.near f xs b) with
      | some _ => rfl
      | none => exact False.elim ((List.find?_eq_none.mp h) b hb ((near_iff ..).mpr (Or.inl (Or.inl rfl))))
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Ne, labelEq, conflict_iff_near_cross noneFound ha hb apart]
  simp [ChoiceMatching.conflict,ChoiceMatching.Relations.conflict,apart]

private theorem walk_blocks_labels {f : Rows} {xs ys : List Pick} {start x : Pick}
    {n : Nat} {path : List Pick} {color : Pick → Pick}
    (shape : ChoiceMatching.Scheme f ys color) (active : start ∈ ys)
    (p : Walk f xs start n x path) (stays : path ⊆ ys) : color start ≠ color x := by
  induction p with
  | @stop x _ opened =>
    have pair : start.1 ≠ x.1 ∧ ChoicePath.compatible f start.2 x.2 = true := by
      simpa [openEnd] using opened
    have ok := shape _ active _ (stays List.mem_cons_self) pair.1
    change ChoicePath.compatible f start.2 x.2 = _ at ok
    rw [pair.2] at ok
    exact of_decide_eq_true ok.symm
  | @next k x y ps _ edge rest ih =>
    have xIn := stays List.mem_cons_self
    have yIn : y ∈ ys := stays (List.mem_cons_of_mem _ (by cases rest <;> simp))
    have same := ((ChoiceMatching.Relations.conflicts_iff shape xIn yIn).mp edge).2
    exact fun h => ih (fun _ e => stays (List.mem_cons_of_mem _ e)) (h.trans same)

theorem witness_obstructs {f : Rows} {xs ys path : List Pick} (hit : witness f xs = some path)
    (stays : path ⊆ ys) (color : Pick → Pick) : ¬ ChoiceMatching.Scheme f ys color := by
  intro shape
  obtain ⟨start,_,p | p⟩ := witness_sound hit
  · have active : start ∈ ys := stays (by cases p; simp)
    exact walk_blocks_labels shape active p stays rfl
  · have active : start ∈ ys := stays (by cases p; simp)
    exact walk_blocks_labels shape active p stays rfl

def varsOf (path : List Pick) : List Nat := (path.map fun d => d.2.1).dedup

def erase (xs : List Pick) (v : Nat) : List Pick := xs.filter fun d => d.2.1 != v

theorem every_one_variable_repair_hits {f : Rows} {xs path : List Pick} {v : Nat}
    (hit : witness f xs = some path) (color : Pick → Pick)
    (repairs : ChoiceMatching.Scheme f (erase xs v) color) : v ∈ varsOf path := by
  by_contra absent
  apply witness_obstructs hit ?_ color repairs
  intro d hd
  have survives : d.2.1 ≠ v := fun eq =>
    absent (List.mem_dedup.mpr (List.mem_map.mpr ⟨d,hd,eq⟩))
  have inside : d ∈ xs := by
    have origin {start x : Pick} {k : Nat} {ps : List Pick} (p : Walk f xs start k x ps) : ps ⊆ xs := by
      induction p with
      | stop hx _ => simpa using hx
      | next hx _ rest ih =>
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact hx
        · exact ih h
    obtain ⟨_,_,p | p⟩ := witness_sound hit
    · exact origin p hd
    · exact origin p hd
  exact List.mem_filter.mpr ⟨inside,bne_iff_ne.mpr survives⟩

#print axioms walk_sound
#print axioms walk_exists
#print axioms witness_size
#print axioms absence_recognized
#print axioms witness_obstructs
#print axioms every_one_variable_repair_hits

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions
