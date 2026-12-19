import ResidualMonotoneSelectorReduction

/-! Keep the inactive constraints and all mandatory gate rows once. Optional
rows are indexed by gate; a branch carries only its optional gate names. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open SelectorModes (short short_eval)

set_option maxRecDepth 8500
set_option maxHeartbeats 3000000

abbrev Posting := Pair × Clause Nat
abbrev Plan := CNF Nat × (List Posting × List Keys)

def activeRows (pins : Pins) (g : Gated) : CNF Nat :=
  short true g.2 (lookup pins (hiddenHead g)) (lookup pins (hiddenTail g))

def post (pins : Pins) (g : Gated) : List Posting :=
  if sensitive pins g then (activeRows pins g).map fun r => (g.1,r) else []

def postings (q : Query) : List Posting := q.1.2.flatMap (post q.2)

def select (ps : List Posting) (k : Keys) : CNF Nat :=
  (ps.filter fun p => k.contains p.1).map Prod.snd

def outside (mandatory : Keys) (k : Keys) : Keys :=
  k.filter fun key => !mandatory.contains key

def fixedKeys (profiles : List Keys) : Keys :=
  (profiles.headD []).filter fun key => profiles.all fun k => k.contains key

theorem fixedKeys_subset {profiles : List Keys} {k : Keys} (used : k ∈ profiles) :
    fixedKeys profiles ⊆ k := by
  intro key present
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp present).2 _ used)

def makePlan (q : Query) : Plan :=
  let profiles := basis q.1.1 q.1.2 q.2
  let common := fixedKeys profiles
  let ps := postings q
  let core := materialize q [] ++ select ps common
  let optional := ps.filter fun p => !common.contains p.1
  (core,(optional,profiles.map (outside common)))

def merged (plan : Plan) (k : Keys) : CNF Nat := plan.1 ++ select plan.2.1 k

def differences (plan : Plan) : List (CNF Nat) :=
  (plan.2.2.map (select plan.2.1)).dedup

theorem differences_exact (p : Plan) (extra : CNF Nat) :
    extra ∈ differences p ↔ ∃ k ∈ p.2.2,select p.2.1 k = extra := by
  simp only [differences,List.mem_dedup,List.mem_map]

private theorem flat_eval (xs : List Gated) (emit : Gated → CNF Nat) (a : Assignment) :
    (CNF.eval a (xs.flatMap emit)) = true ↔ ∀ g ∈ xs,(emit g).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  exact ⟨fun h g used r seen => h _ (List.mem_flatMap.mpr ⟨g,used,seen⟩),
    fun h r seen => let ⟨g,used,belong⟩ := List.mem_flatMap.mp seen; h g used r belong⟩

private theorem present_post (q : Query) (k : Keys) (r : Clause Nat) :
    r ∈ select (postings q) k ↔
      ∃ g ∈ q.1.2,sensitive q.2 g = true ∧ g.1 ∈ k ∧ r ∈ activeRows q.2 g := by
  constructor
  · intro used
    obtain ⟨p,selected,rfl⟩ := List.mem_map.mp used
    obtain ⟨written,on⟩ := List.mem_filter.mp selected
    obtain ⟨g,inBank,here⟩ := List.mem_flatMap.mp written
    by_cases needed : sensitive q.2 g = true
    · rw [post,ite_eq_left needed] at here
      obtain ⟨row,found,rfl⟩ := List.mem_map.mp here
      exact ⟨g,inBank,needed,List.contains_iff_mem.mp on,found⟩
    · simp [post,needed] at here
  · rintro ⟨g,there,needed,on,found⟩
    have written : (g.1,r) ∈ post q.2 g := by
      rw [post,ite_eq_left needed]
      exact List.mem_map.mpr ⟨r,found,rfl⟩
    exact List.mem_map.mpr ⟨(g.1,r),List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨g,there,written⟩,List.contains_iff_mem.mpr on⟩,rfl⟩

theorem select_exact (q : Query) (k : Keys) (a : Assignment) :
    (select (postings q) k).eval a = true ↔
      ∀ g ∈ q.1.2, sensitive q.2 g = true → g.1 ∈ k → (activeRows q.2 g).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro h g used sens chosen r seen
    exact h r ((present_post ..).mpr ⟨g,used,sens,chosen,seen⟩)
  · intro h r seen
    obtain ⟨g,used,sens,chosen,here⟩ := (present_post ..).mp seen
    exact h g used sens chosen r here

theorem core_delta (q : Query) (k : Keys) (a : Assignment) :
    (materialize q k).eval a = true ↔
      (materialize q []).eval a = true ∧ (select (postings q) k).eval a = true := by
  constructor
  · intro old
    have core := materialize_weaker q (small := []) (by simp) old
    have fits := (flat_eval q.1.2 _ a).mp
      ((Bool.and_eq_true_iff.mp (show ((unitRows (otherPins q.1.1 q.2)).eval a &&
        CNF.eval a (q.1.2.flatMap (residual q.2 k))) = true from by
          simpa only [materialize,CNF.eval_append] using old)).2)
    refine ⟨core,(select_exact ..).mpr (fun g used _ on => ?_)⟩
    simpa only [residual,activeRows,List.contains_iff_mem.mpr on] using fits g used
  · rintro ⟨core,extra⟩
    have parts : (unitRows (otherPins q.1.1 q.2)).eval a = true ∧
        CNF.eval a (q.1.2.flatMap (residual q.2 [])) = true := by
      simpa only [materialize,CNF.eval_append,Bool.and_eq_true] using core
    have base := (flat_eval q.1.2 _ a).mp parts.2
    have extraOne := (select_exact ..).mp extra
    rw [materialize,CNF.eval_append,Bool.and_eq_true]
    refine ⟨parts.1,(flat_eval q.1.2 _ a).mpr (fun g used => ?_)⟩
    by_cases on : g.1 ∈ k
    · by_cases sens : sensitive q.2 g = true
      · simpa only [residual,activeRows,List.contains_iff_mem.mpr on] using extraOne g used sens on
      · have same := insensitive_eliminates (Bool.eq_false_iff.mpr sens) true false
          (g.2.2.1.eval a) ((suffix g.2).eval a)
        simpa only [residual,List.contains_iff_mem.mpr on,List.contains_nil,short_eval,same] using base g used
    · have off : k.contains g.1 = false := Bool.eq_false_iff.mpr (fun yes => on (List.contains_iff_mem.mp yes))
      simpa only [residual,off,List.contains_nil] using base g used

private theorem selected_split (ps : List Posting) {forced k : Keys} (inside : forced ⊆ k)
    (a : Assignment) :
    (select ps k).eval a = true ↔
      (select ps forced).eval a = true ∧
        (select (ps.filter fun p => !forced.contains p.1) (outside forced k)).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  have routed (p : Posting) (inPosts : p ∈ ps) :
      p ∈ (ps.filter fun p => !forced.contains p.1).filter
        (fun p => (outside forced k).contains p.1) ↔ p.1 ∈ k ∧ p.1 ∉ forced := by
    simp [outside,inPosts,and_comm]
  constructor
  · intro good
    constructor
    · intro r used
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp used
      obtain ⟨written,on⟩ := List.mem_filter.mp h
      exact good _ (List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨written,List.contains_iff_mem.mpr (inside (List.contains_iff_mem.mp on))⟩,rfl⟩)
    · intro r used
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp used
      have written := (List.mem_filter.mp (List.mem_filter.mp h).1).1
      exact good _ (List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨written,List.contains_iff_mem.mpr ((routed p written).mp h).1⟩,rfl⟩)
  · rintro ⟨common,optional⟩ r used
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp used
    obtain ⟨written,on⟩ := List.mem_filter.mp h
    by_cases mandatory : p.1 ∈ forced
    · exact common _ (List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨written,List.contains_iff_mem.mpr mandatory⟩,rfl⟩)
    · exact optional _ (List.mem_map.mpr
        ⟨p,(routed p written).mpr ⟨List.contains_iff_mem.mp on,mandatory⟩,rfl⟩)

theorem planned_branch {q : Query} {k : Keys} (used : k ∈ basis q.1.1 q.1.2 q.2)
    (a : Assignment) :
    (materialize q k).eval a = true ↔
      (merged (makePlan q) (outside (fixedKeys (basis q.1.1 q.1.2 q.2)) k)).eval a = true := by
  rw [core_delta,selected_split (postings q) (fixedKeys_subset used)]
  simp only [merged,makePlan,CNF.eval_append,Bool.and_eq_true,and_assoc]

theorem plan_exact (q : Query) :
    (∃ f ∈ jobs q,f.Satisfiable) ↔ ∃ k ∈ (makePlan q).2.2,(merged (makePlan q) k).Satisfiable := by
  constructor
  · rintro ⟨f,inJobs,a,fit⟩
    obtain ⟨k,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp inJobs)
    exact ⟨_,List.mem_map.mpr ⟨k,used,rfl⟩,a,(planned_branch used a).mp fit⟩
  · rintro ⟨k,inPlan,a,fit⟩
    obtain ⟨original,used,rfl⟩ := List.mem_map.mp inPlan
    exact ⟨_,List.mem_dedup.mpr (List.mem_map.mpr ⟨original,used,rfl⟩),a,(planned_branch used a).mpr fit⟩

private theorem post_count (pins : Pins) (g : Gated) : (post pins g).length ≤ 1 := by
  unfold post
  split
  · unfold activeRows
    rw [List.length_map]
    generalize lookup pins (hiddenHead g) = h
    generalize lookup pins (hiddenTail g) = t
    rcases h with _ | (_ | _) <;> rcases t with _ | (_ | _) <;> simp [short]
  · simp

theorem postings_count (q : Query) : (postings q).length ≤ q.1.2.length := by
  unfold postings
  induction q.1.2 with
  | nil => rfl
  | cons g rest ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have cap := post_count q.2 g
    omega

theorem optional_count (q : Query) : (makePlan q).2.1.length ≤ q.1.2.length :=
  (List.length_filter_le _ _).trans (postings_count q)

theorem stored_rows_bound (q : Query) :
    (makePlan q).1.length + (makePlan q).2.1.length ≤ (materialize q []).length + q.1.2.length := by
  let fixed := fixedKeys (basis q.1.1 q.1.2 q.2)
  have partition (xs : List Posting) :
      (xs.filter (fun p => fixed.contains p.1)).length +
        (xs.filter (fun p => !fixed.contains p.1)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      cases bit : fixed.contains p.1 <;>
        simp only [List.filter_cons,bit,Bool.not_true,Bool.not_false,ite_true,ite_false,
          Bool.false_eq_true,List.length_cons] <;> omega
  change ((materialize q []) ++ select (postings q) fixed).length +
    ((postings q).filter (fun p => !fixed.contains p.1)).length ≤ _
  simp only [List.length_append,select,List.length_map,Nat.add_assoc,partition]
  exact Nat.add_le_add_left (postings_count q) _

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared
