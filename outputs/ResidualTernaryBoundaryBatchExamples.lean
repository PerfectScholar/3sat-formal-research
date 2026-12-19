import ResidualTernaryBoundaryBatchBarrier
import ResidualTernaryControlBoundaryWideExamples

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.Examples

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open Feedback.Pairwise (Genuine LinearMeet TwoPins)

private def rows : CNF Nat := [
  [(0,true),(1,true),(2,true)],[(0,true),(3,true),(4,true)],
  [(1,true),(3,true),(5,true)],[(2,true),(4,true),(5,true)]]

private def asRow (r : Clause Nat) : Row := (tripleOf r,(0,false))

private def asBlock (r : Clause Nat) : Block := blockFor [asRow r] 0

private def s : State := ([],rows.map asBlock)

private def aBlock : Block := asBlock [(0,true),(1,true),(2,true)]

private def bBlock : Block := asBlock [(0,true),(3,true),(4,true)]

private theorem start : prepare rows = s := by decide +kernel

private theorem checked : CheckedInput s := start ▸ (show CheckedInput (prepare rows) from load_checked _)

private theorem rowShape : rows.all (fun c => decide (Genuine c ∧ literals (asRow c).1 = c)) = true := by decide +kernel

private theorem data_of {r : Clause Nat} (hr : r ∈ rows) : Genuine r ∧ literals (asRow r).1 = r :=
  of_decide_eq_true (List.all_eq_true.mp rowShape r hr)

private theorem rowPairs : rows.all (fun r => rows.all (fun c => decide (r = c ∨ LinearMeet r c))) = true := by decide +kernel

private theorem pins : TwoPins s := by
  intro b hb c hc x y a
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
  obtain ⟨gr,sourceR⟩ := data_of hr
  obtain ⟨gu,sourceU⟩ := data_of hu
  have relation : r = u ∨ LinearMeet r u := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp rowPairs r hr) u hu)
  have joint : ∃ t : Assignment, t x = a x ∧ t y = a y ∧ r.eval t = true ∧ u.eval t = true := by
    rcases relation with rfl | meet
    · exact Feedback.Pairwise.equal_pair_completes gr x y a
    · exact Feedback.Pairwise.linear_pair_completes gr gu meet x y a
  obtain ⟨t,hx,hy,yes,also⟩ := joint
  exact ⟨t,hx,hy,(singleton_model (asRow r) t).mpr (sourceR.symm ▸ yes),
    (singleton_model (asRow u) t).mpr (sourceU.symm ▸ also)⟩

private theorem distinct {r : Clause Nat} (hr : r ∈ rows) : Feedback.ThreeDistinct (asRow r) := by
  obtain ⟨genuine,source⟩ := data_of hr
  have nd : (Feedback.Pairwise.namesOf (literals (asRow r).1)).Nodup := source.symm ▸ genuine.2
  simpa [literals,Feedback.ThreeDistinct,not_or,and_assoc] using nd

private theorem fullScope : s.2.all (fun b => (names b).all (Boundary.layout s b).1.2.contains) = true := by decide +kernel

theorem singles_stall : Wide.pick s = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro b hb
  have scope : names b ⊆ (Boundary.layout s b).1.2 := fun v hv =>
    List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp fullScope b hb) v hv)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  have no : Wide.inspect (Boundary.layout s (asBlock r)).1 = none :=
    Wide.Examples.full_scope_singleton_is_nonbinary (distinct hr) scope
  change (Wide.inspect (Boundary.layout s (asBlock r)).1).map _ = Option.none
  rw [no]
  rfl

private theorem first_part : (choices 2 s.2).take 4 = [[],[aBlock],[aBlock,aBlock],[aBlock,bBlock]] := rfl

private theorem aFails : ¬ Model aBlock (fun _ => false) := by
  change ¬ Model (blockFor [asRow [(0,true),(1,true),(2,true)]] (asRow [(0,true),(1,true),(2,true)]).2.1)
    (fun _ => false)
  rw [singleton_model]
  decide +kernel

private theorem pair_projects_all (a : Assignment) :
    Panel.Projection (cutQuery 2 (layout s [aBlock,bBlock]) [aBlock,bBlock]) a := by
  have hidden : 0 ∉ (layout s [aBlock,bBlock]).1.2 := by decide +kernel
  let t := Function.update a 0 true
  have set : t 0 = true := by simp [t]
  have first : Model aBlock t := (singleton_model _ _).mpr (by
    change Clause.eval t [(0,true),(1,true),(2,true)] = true
    simp [Clause.eval_cons,Literal.eval,set])
  have second : Model bBlock t := (singleton_model _ _).mpr (by
    change Clause.eval t [(0,true),(3,true),(4,true)] = true
    simp [Clause.eval_cons,Literal.eval,set])
  refine ⟨t,(panels_exact 2 _ _ (by decide) t).mpr ⟨rfl,?_⟩,?_⟩
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact first
    · exact second
  · intro v hv
    have ne : v ≠ 0 := by intro eq; subst v; exact hidden hv
    exact Function.update_of_ne ne _ _

private theorem single : offer 2 s [aBlock] = none := twoPins_obstructs checked pins (fun _ => rfl) (by decide)
  (by decide +kernel) (by simp) (by decide +kernel) aFails

private theorem repeat' : offer 2 s [aBlock,aBlock] = none := twoPins_obstructs checked pins (fun _ => rfl) (by decide)
  (by decide +kernel) (by simp) (by decide +kernel) aFails

private theorem splice_accepted {k : Nat} {q : State} {cs : List Block} {g : Panel.Form}
    (ne : cs ≠ []) (fits : cs.length ≤ k) (ok : Panel.inspect (2^k) (cutQuery k (layout q cs) cs) = some g) :
    offer k q cs = some (commit (layout q cs) g) := by
  simp [offer,List.isEmpty_eq_false_iff.mpr ne,Nat.not_lt.mpr fits,ok]

private theorem first_four {f : List Block → Option State} {b c : Block} {rest : List (List Block)} {t : State}
    (none' : f [] = none) (one : f [b] = none) (again : f [b,b] = none) (yes : f [b,c] = some t) :
    ([[],[b],[b,b],[b,c]] ++ rest).findSome? f = some t := by
  simp [none',one,again,yes]

private theorem first_pick : ∃ t : State, pick 2 s = some t ∧ t.2.length = 2 := by
  let cs : List Block := [aBlock,bBlock]
  let work := cutQuery 2 (layout s cs) cs
  have subset : cs ⊆ s.2 := by decide +kernel
  have narrow : Binary ([] : CNF Nat) := by simp [Binary]
  have passed := (Panel.inspect_iff_binary (cut_binary 2 checked subset)).mpr
    ⟨panels_count 2 (layout s cs).1.1 cs,[],narrow,fun a => ⟨fun _ => pair_projects_all a,fun _ => rfl⟩⟩
  have passes : (Panel.inspect (2^2) work).isSome = true := passed
  obtain ⟨g,yes⟩ := Option.isSome_iff_exists.mp passes
  let t := commit (layout s cs) g
  have ok : offer 2 s cs = some t := splice_accepted (by simp [cs]) (by decide) yes
  have choices_eq : choices 2 s.2 = [[],[aBlock],[aBlock,aBlock],cs] ++ (choices 2 s.2).drop 4 := by
    simpa only [first_part] using (List.take_append_drop 4 (choices 2 s.2)).symm
  refine ⟨t,?_,?_⟩
  · exact (congrArg (fun xs => xs.findSome? (offer 2 s)) choices_eq).trans
      (first_four (show offer 2 s [] = none by rfl) single repeat' ok)
  · change (layout s cs).2.2.length = 2
    decide +kernel

theorem pair_clears : (close 2 s).2 = [] := by
  obtain ⟨t,some',count⟩ := first_pick
  have next : step 2 s = t := by simp [step,some']
  have monotone (q : State) : (step 2 q).2.Sublist q.2 := by
    rcases step_cases 2 q with ⟨_,eq⟩ | ⟨_,_,_,_,_,_,eq⟩
    · rw [eq]
    · rw [eq]
      exact List.filter_sublist
  apply terminal_small_empty checked
  change ((step 2)^[3+1] s).2.length ≤ 2
  rw [Function.iterate_succ_apply,next]
  exact ((monotone _).trans ((monotone _).trans (monotone t))).length_le.trans_eq count

theorem raw_separation : Wide.attempt 0 rows = none ∧ attempt 2 0 rows = some true := by
  have fixed : Wide.step s = s := by simp [Wide.step,singles_stall]
  have sat : rows ∈ ThreeSAT := by
    rw [ThreeSAT,Set.mem_ofPred_eq]
    exact ⟨by decide,fun _ => true,by decide +kernel⟩
  have old : Wide.attempt 0 rows = none := by
    rw [Wide.attempt,start,Wide.close,show Wide.normalize s = s by rfl,Function.iterate_fixed fixed]
    rfl
  have ready (q : State) (empty : q.2 = []) : (finish 0 q).isSome = true := by
    cases h : TwoSAT.solve q.1 <;> simp [finish,h,empty]
  have found : (attempt 2 0 rows).isSome = true := ready _ (start.symm ▸ pair_clears)
  refine ⟨old,?_⟩
  cases h : attempt 2 0 rows with
  | none => simp [h] at found
  | some b => rw [(attempt_exact 2 0 rows h).mpr sat]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.Examples
