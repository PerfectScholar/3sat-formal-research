import ResidualChoiceFrontierMajorityValueSplitTerminalCutGraph
import ResidualChoiceFrontierMajorityValueSplitSignedSharing

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut

open Merge (Edges Arc Walk connected connected_exact walk_eq)
open SignedSharing (Form Triple Source rowHolds)

def edge (x y : Nat) : Nat × Nat := (min x y,max x y)

theorem edge_equal {α : Type} (x y : Nat) (b : Nat → α) :
    b (edge x y).1 = b (edge x y).2 ↔ b x = b y := by
  rcases Nat.le_total x y with xy | yx
  · simp [edge,min_eq_left xy,max_eq_right xy]
  · simp [edge,min_eq_right yx,max_eq_left yx,eq_comm]

private theorem edge_arc {g : Edges} {x y : Nat} (hit : edge x y ∈ g) : Arc g x y := by
  rcases Nat.le_total x y with xy | yx
  · exact .inl (by simpa [edge,min_eq_left xy,max_eq_right xy] using hit)
  · exact .inr (by simpa [edge,min_eq_right yx,max_eq_left yx] using hit)

def rowEdges (r : Triple) : Edges := [edge r.1 r.2.1,edge r.1 r.2.2]

def support (f : Form) : Edges := ((f.flatMap rowEdges).filter (fun p => p.1 != p.2)).dedup

private theorem support_of_row {f : Form} {r : Triple} (used : r ∈ f) {x y : Nat}
    (spot : edge x y ∈ rowEdges r) (distinct : x ≠ y) : edge x y ∈ support f := by
  have apart : (edge x y).1 ≠ (edge x y).2 := (edge_equal x y id).not.mpr distinct
  exact List.mem_dedup.mpr (List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨r,used,spot⟩,bne_iff_ne.mpr apart⟩)

def Allowed (f : Form) (marks : Edges) : Prop :=
  ∀ r ∈ f,¬ (edge r.1 r.2.1 ∈ marks ∧ edge r.1 r.2.2 ∈ marks)

theorem allowed_less {f : Form} {a b : Edges} (sub : a ⊆ b) (safe : Allowed f b) : Allowed f a :=
  fun r used both => safe r used ⟨sub both.1,sub both.2⟩

abbrev Query := Form × Nat × Nat

def Pinned (q : Query) : Prop := ∃ b,Source q.1 b ∧ b q.2.1 = true ∧ b q.2.2 = false

def Cut (q : Query) (marks : Edges) : Prop :=
  marks ⊆ support q.1 ∧ Allowed q.1 marks ∧ ¬ Walk (remove (support q.1) marks) q.2.1 q.2.2

def cutModel (q : Query) (marks : Edges) (v : Nat) : Bool :=
  connected (remove (support q.1) marks) q.2.1 v

theorem cutModel_correct {q : Query} {marks : Edges} (safe : Cut q marks) :
    Source q.1 (cutModel q marks) ∧ cutModel q marks q.2.1 = true ∧ cutModel q marks q.2.2 = false := by
  let b := cutModel q marks
  have chosen (r : Triple) (used : r ∈ q.1) (x y : Nat) (spot : edge x y ∈ rowEdges r)
      (keep : edge x y ∉ marks) : b x = b y := by
    by_cases eq : x = y
    · rw [eq]
    have arc : Arc (remove (support q.1) marks) x y :=
      edge_arc (mem_remove.mpr ⟨support_of_row used spot eq,keep⟩)
    apply Bool.eq_iff_iff.mpr
    change connected _ _ x = true ↔ connected _ _ y = true
    rw [connected_exact,connected_exact]
    exact ⟨fun h => h.tail arc,fun h => h.tail arc.symm⟩
  refine ⟨fun r used => ?_,(connected_exact ..).mpr .refl,
    Bool.eq_false_iff.mpr (fun h => safe.2.2 ((connected_exact ..).mp h))⟩
  by_cases left : edge r.1 r.2.1 ∈ marks
  · have right : edge r.1 r.2.2 ∉ marks := fun h => safe.2.1 r used ⟨left,h⟩
    exact .inr (chosen r used r.1 r.2.2 (by simp [rowEdges]) right)
  · exact .inl (chosen r used r.1 r.2.1 (by simp [rowEdges]) left)

theorem pinned_iff_cut (q : Query) : Pinned q ↔ ∃ marks,Cut q marks := by
  constructor
  · rintro ⟨b,model,lo,hi⟩
    let marks := (support q.1).filter fun e => b e.1 != b e.2
    refine ⟨marks,fun _ h => (List.mem_filter.mp h).1,?_,?_⟩
    · intro r used clash
      have u := bne_iff_ne.mp (List.mem_filter.mp clash.1).2
      have v := bne_iff_ne.mp (List.mem_filter.mp clash.2).2
      exact (model r used).elim (fun h => u ((edge_equal ..).mpr h)) (fun h => v ((edge_equal ..).mpr h))
    · intro chain
      have same : ∀ x y,Arc (remove (support q.1) marks) x y → b x = b y := by
        have kept (e : Nat × Nat) (known : e ∈ remove (support q.1) marks) : b e.1 = b e.2 := by
          obtain ⟨used,off⟩ := mem_remove.mp known
          by_contra diff
          exact off (List.mem_filter.mpr ⟨used,bne_iff_ne.mpr diff⟩)
        exact fun x y step => step.elim (kept (x,y)) (fun h => (kept (y,x) h).symm)
      have clash := lo.symm.trans ((walk_eq b same chain).trans hi)
      contradiction
  · rintro ⟨marks,good⟩
    exact ⟨cutModel q marks,cutModel_correct good⟩

def component (g : Edges) (s : Nat) : Edges := g.filter fun e => connected g s e.1

theorem component_subset (g : Edges) (s : Nat) : component g s ⊆ g :=
  fun _ h => (List.mem_filter.mp h).1

theorem root_walk {g : Edges} {s t : Nat} {marks : Edges} :
    Walk (remove g marks) s t ↔ Walk (remove (component g s) marks) s t := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | @tail x y earlier link ih =>
      have reach : Walk g s x := walk_mono (fun _ h => (mem_remove.mp h).1) earlier
      have next : Arc g x y := link.imp (fun h => (mem_remove.mp h).1) (fun h => (mem_remove.mp h).1)
      have keep (e : Nat × Nat) (used : e ∈ remove g marks) (has : Walk g s e.1) :
          e ∈ remove (component g s) marks := by
        obtain ⟨live,off⟩ := mem_remove.mp used
        exact mem_remove.mpr ⟨List.mem_filter.mpr ⟨live,(connected_exact ..).mpr has⟩,off⟩
      exact ih.tail (link.imp (fun h => keep (x,y) h reach) (fun h => keep (y,x) h (reach.tail next)))
  · exact walk_mono (fun _ h => mem_remove.mpr ⟨component_subset _ _ (mem_remove.mp h).1,(mem_remove.mp h).2⟩)

theorem small_cut_complete (q : Query) {cap : Nat}
    (compress : Compresses (component (support q.1) q.2.1) cap) (has : Pinned q) :
    ∃ marks,Cut q marks ∧ marks ⊆ component (support q.1) q.2.1 ∧ marks.length ≤ cap := by
  obtain ⟨original,good⟩ := (pinned_iff_cut q).mp has
  let g := component (support q.1) q.2.1
  let localMarks := original.filter g.contains
  have retain (e : Nat × Nat) (h : e ∈ localMarks) : e ∈ original ∧ e ∈ g := by
    simpa only [localMarks,List.mem_filter,List.contains_iff_mem] using h
  have trimmed : remove g localMarks ⊆ remove g original := by
    intro e h
    obtain ⟨present,absent⟩ := mem_remove.mp h
    exact mem_remove.mpr ⟨present,fun there => absent (List.mem_filter.mpr
      ⟨there,List.contains_iff_mem.mpr present⟩)⟩
  have no : ¬ Walk (remove g localMarks) q.2.1 q.2.2 :=
    fun path => good.2.2 (root_walk.mpr (walk_mono trimmed path))
  obtain ⟨short,subset,size,missing⟩ := compress localMarks q.2.1 q.2.2 no
  exact ⟨short,⟨fun e h => good.1 (retain e (subset h)).1,
    allowed_less (fun e h => (retain e (subset h)).1) good.2.1,fun h => missing (root_walk.mp h)⟩,
    fun e h => (retain e (subset h)).2,size⟩

def forestCheck (g : Edges) : Bool := g.all fun e => !connected (remove g [e]) e.1 e.2

theorem forestCheck_exact (g : Edges) : forestCheck g = true ↔ Forest g := by
  simp only [forestCheck,List.all_eq_true,Forest]
  have no (a : Bool) : (!a) = true ↔ ¬ a = true := by cases a <;> decide
  simp only [no,connected_exact]

def oneException (g : Edges) : Bool := forestCheck g || g.any (fun e => forestCheck (remove g [e]))

theorem oneException_exact (g : Edges) : oneException g = true ↔ Forest g ∨ ∃ e ∈ g,Forest (remove g [e]) := by
  simp [oneException,Bool.or_eq_true,List.any_eq_true,forestCheck_exact]

theorem oneException_compresses {g : Edges} (tested : oneException g = true) : Compresses g 2 := by
  rcases (oneException_exact g).mp tested with woods | ⟨e,live,wood⟩
  · intro marks s t missing
    obtain ⟨kept,sub,size,stay⟩ := forest_compresses woods marks s t missing
    exact ⟨kept,sub,size.trans (by decide),stay⟩
  · exact forest_with_exception live wood

def candidates (g : Edges) : List Edges := []::(g.map (fun e => [e]) ++ g.flatMap (fun e => g.map (fun v => [e,v])))

theorem candidates_exact (g marks : Edges) : marks ∈ candidates g ↔ marks ⊆ g ∧ marks.length ≤ 2 := by
  constructor
  · intro seen
    simp only [candidates,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap] at seen
    rcases seen with rfl | ⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,rfl⟩ <;>
      simp [List.subset_def, *]
  · rintro ⟨subset,howMany⟩
    rcases marks with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      exact List.mem_map.mpr ⟨a,subset (by simp),rfl⟩
    · apply List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      exact List.mem_flatMap.mpr ⟨a,subset (by simp),List.mem_map.mpr ⟨b,subset (by simp),rfl⟩⟩
    · simp at howMany

theorem candidates_count (g : Edges) : (candidates g).length = 1+g.length+g.length^2 := by
  have cross (xs ys : Edges) : (xs.flatMap (fun e => ys.map fun b => [e,b])).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons e tail ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp [candidates,cross,pow_two]
  omega

def allowedCheck (f : Form) (marks : Edges) : Bool := f.all fun r =>
  !(marks.contains (edge r.1 r.2.1) && marks.contains (edge r.1 r.2.2))

theorem allowedCheck_exact (f : Form) (marks : Edges) : allowedCheck f marks = true ↔ Allowed f marks := by
  have no (a : Bool) : (!a) = true ↔ ¬ a = true := by cases a <;> decide
  simp only [allowedCheck,Allowed,List.all_eq_true,no,Bool.and_eq_true,List.contains_iff_mem]

def tests (q : Query) (g marks : Edges) : Bool := allowedCheck q.1 marks &&
  !(connected (remove g marks) q.2.1 q.2.2)

theorem tests_exact (q : Query) (g marks : Edges) : tests q g marks = true ↔
    Allowed q.1 marks ∧ ¬ Walk (remove g marks) q.2.1 q.2.2 := by
  have no (a : Bool) : (!a) = true ↔ ¬ a = true := by cases a <;> decide
  rw [tests,Bool.and_eq_true,allowedCheck_exact,no,connected_exact]

def finds (q : Query) (g : Edges) : Bool := (candidates g).any (tests q g)

theorem finds_sound {q : Query} (hit : finds q (component (support q.1) q.2.1) = true) : Pinned q := by
  obtain ⟨marks,seen,good⟩ := List.any_eq_true.mp hit
  obtain ⟨sub,_⟩ := (candidates_exact ..).mp seen
  obtain ⟨valid,absent⟩ := (tests_exact ..).mp good
  exact (pinned_iff_cut q).mpr ⟨marks,fun e yes => component_subset _ _ (sub yes),valid,
    fun trail => absent (root_walk.mp trail)⟩

theorem finds_complete {q : Query} (pass : oneException (component (support q.1) q.2.1) = true)
    (good : Pinned q) : finds q (component (support q.1) q.2.1) = true := by
  obtain ⟨marks,ok,subs,small⟩ := small_cut_complete q (oneException_compresses pass) good
  exact List.any_eq_true.mpr ⟨marks,(candidates_exact ..).mpr ⟨subs,small⟩,
    (tests_exact ..).mpr ⟨ok.2.1,fun path => ok.2.2 (root_walk.mpr path)⟩⟩

def decideView (q : Query) (g : Edges) : Option Bool :=
  if finds q g then some true else if oneException g then some false else none

def decide (q : Query) : Option Bool := decideView q (component (support q.1) q.2.1)

theorem decide_sound {q : Query} {b : Bool} (answer : decide q = some b) : b = true ↔ Pinned q := by
  let g := component (support q.1) q.2.1
  change decideView q g = some b at answer
  cases hit : finds q g with
  | true =>
    have bTrue : b = true := by simpa [decideView,hit,eq_comm] using answer
    exact ⟨fun _ => finds_sound hit,fun _ => bTrue⟩
  | false =>
    cases coverage : oneException g with
    | false => simp [decideView,hit,coverage] at answer
    | true =>
      have bFalse : b = false := by simpa [decideView,hit,coverage,eq_comm] using answer
      constructor
      · intro h
        rw [bFalse] at h
        contradiction
      · intro yes
        have must := finds_complete coverage yes
        rw [hit] at must
        contradiction

theorem decide_total {q : Query} (coverage : oneException (component (support q.1) q.2.1) = true) :
    ∃ b,decide q = some b := by
  cases h : finds q (component (support q.1) q.2.1) <;> simp [decide,decideView,h,coverage]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut
