import ResidualTernaryBoundaryBatchEntry
import ResidualTernaryPairFeedbackFano

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open Feedback.Pairwise (TwoPins test_names)

theorem twoPins_batch {s : State} {take : List Block} (pins : TwoPins s)
    (small : take.length ≤ 2) (sub : take ⊆ s.2) (x y : Nat) (a : Assignment) :
    ∃ t : Assignment, t x = a x ∧ t y = a y ∧ ∀ b ∈ take, Model b t := by
  rcases take with _ | ⟨b,_ | ⟨c,rest⟩⟩
  · exact ⟨a,rfl,rfl,by simp⟩
  · have used : b ∈ s.2 := sub List.mem_cons_self
    obtain ⟨t,hx,hy,hb,_⟩ := pins b used b used x y a
    exact ⟨t,hx,hy,by simpa only [List.forall_mem_singleton] using hb⟩
  · have empty : rest = [] := by simpa using small
    subst rest
    have hb : b ∈ s.2 := sub (by simp)
    have hc : c ∈ s.2 := sub (by simp)
    obtain ⟨t,hx,hy,first,second⟩ := pins b hb c hc x y a
    refine ⟨t,hx,hy,?_⟩
    intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    · exact first
    · exact second

def JointTwoPins (bs : List Block) : Prop := ∀ (x y : Nat) (a : Assignment),
  ∃ t : Assignment, t x = a x ∧ t y = a y ∧ ∀ b ∈ bs, Model b t

theorem jointTwoPins_subset {xs ys : List Block} (pins : JointTwoPins ys) (sub : xs ⊆ ys) : JointTwoPins xs := by
  intro x y a
  obtain ⟨t,hx,hy,all⟩ := pins x y a
  exact ⟨t,hx,hy,fun b hb => all b (sub hb)⟩

theorem jointTwoPins_message {k : Nat} {s : State} {take : List Block} (valid : CheckedInput s)
    (pins : JointTwoPins take)
    (taut : ∀ a : Assignment, s.1.eval a = true) (fits : take.length ≤ k)
    (sub : take ⊆ s.2) (a : Assignment) :
    (Panel.message (cutQuery k (layout s take) take)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨x,y,vars⟩ := test_names r (Panel.message_spec hr).1
  obtain ⟨t,hx,hy,checked⟩ := pins x y a
  have inside : (layout s take).1.1.eval t = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
    (CNF.eval_eq_true_iff ..).mp (taut t) c (List.mem_filter.mp hc).1
  obtain ⟨f,hf,on⟩ := (panels_exact k _ take fits t).mpr ⟨inside,checked⟩
  have eq : r.eval t = r.eval a := Clause.eval_congr fun l hl =>
    (vars l hl).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
  exact eq ▸ (JointPhaseHull.common_spec (cut_binary k valid sub) r).mp (List.mem_filter.mp hr).2 f hf t on

theorem twoPins_message {k : Nat} {s : State} {take : List Block} (valid : CheckedInput s) (pins : TwoPins s)
    (taut : ∀ a : Assignment, s.1.eval a = true) (fits : take.length ≤ k)
    (small : take.length ≤ 2) (sub : take ⊆ s.2) (a : Assignment) :
    (Panel.message (cutQuery k (layout s take) take)).eval a = true :=
  jointTwoPins_message valid (twoPins_batch pins small sub) taut fits sub a

theorem jointTwoPins_nonbinary {k : Nat} {s : State} {take : List Block} (valid : CheckedInput s)
    (pins : JointTwoPins take) (taut : ∀ a : Assignment, s.1.eval a = true)
    (fits : take.length ≤ k) (sub : take ⊆ s.2) {b : Block} (hb : b ∈ take) (scope : names b ⊆ (layout s take).1.2)
    {a : Assignment} (fails : ¬ Model b a) :
    ¬ ∃ g : CNF Nat, Binary g ∧ ∀ x, g.eval x = true ↔ Panel.Projection (cutQuery k (layout s take) take) x := by
  rintro ⟨g,width,exact'⟩
  have implies := Panel.message_implies (cut_binary k valid sub) width (fun x => (exact' x).mpr) (a := a)
  have yes := implies (jointTwoPins_message valid pins taut fits sub a)
  obtain ⟨w,panel,read⟩ := (exact' a).mp yes
  obtain ⟨_,used⟩ := (panels_exact k _ take fits w).mp panel
  have members : ∀ v ∈ bankNames [b], v ∈ names b := by simp [bankNames]
  have copied := (block_agrees (List.mem_cons_self : b ∈ [b]) (fun v hv => read v (scope (members v hv)))).mp (used b hb)
  exact fails copied

theorem jointTwoPins_obstructs {k : Nat} {s : State} {take : List Block} (valid : CheckedInput s)
    (pins : JointTwoPins take) (taut : ∀ a : Assignment, s.1.eval a = true)
    (sub : take ⊆ s.2) {b : Block} (hb : b ∈ take) (scope : names b ⊆ (layout s take).1.2)
    {a : Assignment} (fails : ¬ Model b a) : offer k s take = none := by
  cases out : offer k s take with
  | none => rfl
  | some t =>
    obtain ⟨_,fits,g,checked,_⟩ := offer_spec out
    have width : Binary g := by rw [(Panel.inspect_some checked).2.1]; exact fun _ hr => (Panel.message_spec hr).1
    exact (jointTwoPins_nonbinary valid pins taut fits sub hb scope fails
      ⟨g,width,Panel.inspect_exact (cut_binary k valid sub) checked⟩).elim

theorem twoPins_obstructs {k : Nat} {s : State} {take : List Block} (valid : CheckedInput s)
    (pins : TwoPins s) (taut : ∀ a : Assignment, s.1.eval a = true) (small : take.length ≤ 2)
    (sub : take ⊆ s.2) {b : Block} (hb : b ∈ take) (scope : names b ⊆ (layout s take).1.2)
    {a : Assignment} (fails : ¬ Model b a) : offer k s take = none :=
  jointTwoPins_obstructs valid (twoPins_batch pins small sub) taut sub hb scope fails

theorem genuine_countermodel {r : Row} (dist : Feedback.ThreeDistinct r) :
    ∃ a : Assignment, ¬ Model (blockFor [r] r.2.1) a := by
  by_contra h
  push Not at h
  have no := distinct_singleton_declines r dist.1 dist.2.1 dist.2.2
  have empty : Binary ([] : CNF Nat) := by simp [Binary]
  have left := specialize_width (groupRows [r] r.2.1) (fun _ => false)
  have right := specialize_width (groupRows [r] r.2.1) (fun _ => true)
  have accepted := summary_complete (f := []) (b := blockFor [r] r.2.1) empty left right empty
    (fun a => ⟨fun yes => ⟨yes,h a⟩,And.left⟩)
  simp [no] at accepted

namespace Fano

open CanonicalResidual.NAE (fano)

set_option maxRecDepth 8000 in
private theorem frame_empty : (prepare fano).1 = [] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem scope_test : (choices 2 (prepare fano).2).all (fun take =>
    take.all fun b => (names b).all (layout (prepare fano) take).1.2.contains) = true := by decide +kernel

theorem pick_none : pick 2 (prepare fano) = none := by
  let s := prepare fano
  apply List.findSome?_eq_none_iff.mpr
  intro take ht
  by_cases empty : take = []
  · simp [offer,empty]
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil take empty
  obtain ⟨small,sub⟩ := (choices_spec 2 s.2 take).mp ht
  have all := List.all_eq_true.mp (List.all_eq_true.mp scope_test take ht) b hb
  have scope : names b ⊆ (layout s take).1.2 := fun _ hv => List.contains_iff_mem.mp (List.all_eq_true.mp all _ hv)
  have valid : CheckedInput s := load_checked _
  have taut (a : Assignment) : s.1.eval a = true := by simp [s,frame_empty]
  obtain ⟨r,rfl,dist⟩ := Feedback.Pairwise.Fano.singleton b (sub hb)
  obtain ⟨a,bad⟩ := genuine_countermodel dist
  exact twoPins_obstructs valid Feedback.Pairwise.Fano.twoPins taut small sub hb scope bad

theorem two_group_limit : ¬ fano.Satisfiable ∧ (close 2 (prepare fano)).2.length = 14 := by
  have fixed : step 2 (prepare fano) = prepare fano := by simp [step,pick_none]
  have normalized : Wide.normalize (prepare fano) = prepare fano := by
    apply Prod.ext
    · change (prepare fano).1.dedup = (prepare fano).1
      simp [frame_empty]
    · rfl
  have length : (prepare fano).2.length = 14 := by decide +kernel
  exact ⟨Feedback.Pairwise.Fano.unsat_stalled.1,by rw [close,normalized,Function.iterate_fixed fixed,length]⟩

end Fano
end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch
