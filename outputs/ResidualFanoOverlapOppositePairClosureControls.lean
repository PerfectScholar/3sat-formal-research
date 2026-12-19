import ResidualFanoOverlapOppositePairClosureNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair.Closure.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open Feedback (Base)
open Feedback.Cofactor.Saturation (model_of_subset)
open Projection (packet)

set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

def first : Site := ((0,1,4),5,20,21,22)
def middle : Site := ((0,2,3),20,23,24,25)
def last : Site := ((2,6,7),23,26,27,28)
def sites : List Site := [first,middle,last]

def external (clash : Bool) : CNF Nat :=
  pairRows (4,5) ++ pairRows (0,6) ++ (if clash then Overlap.link 20 26 else [])

private def input (clash : Bool) : Base := (external clash,locate sites)
private def bank (clash : Bool) : Workspace := setup (input clash)
private def firstLoc : Located := (first,20)
private def midLoc : Located := (middle,23)
private def lastLoc : Located := (last,26)
private def aOffer : Offer := (firstLoc,(4,5,0,1))
private def bOffer : Offer := (midLoc,(0,20,2,3))
private def cOffer : Offer := (lastLoc,(2,23,6,7))

private theorem actual_locations : locate sites = [firstLoc,midLoc,lastLoc] := by decide +kernel
private theorem key_of (c : Bool) {e : Offer} (host : e.1 ∈ [firstLoc,midLoc,lastLoc])
    (shape : e.2 ∈ splits e.1.1) : e ∈ (bank c).2 := by
  apply inventory_mem.mpr
  refine ⟨?_,shape⟩
  change e.1 ∈ locate sites
  rwa [actual_locations]

private theorem a_key (c : Bool) : aOffer ∈ (bank c).2 :=
  key_of c (by decide +kernel) (by decide +kernel)
private theorem b_key (c : Bool) : bOffer ∈ (bank c).2 :=
  key_of c (by decide +kernel) (by decide +kernel)
private theorem c_key (c : Bool) : cOffer ∈ (bank c).2 :=
  key_of c (by decide +kernel) (by decide +kernel)

private theorem pair_width {u v : Nat} {r : Clause Nat} (inPair : r ∈ pairRows (u,v)) : r.length ≤ 2 := by
  simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at inPair
  rcases inPair with rfl | rfl <;> exact Nat.le_refl 2

private theorem opposite_from_rows {f : CNF Nat} {u v : Nat} {a : Nat → Bool}
    (rows : pairRows (u,v) ⊆ f) (good : f.eval a = true) : a u ≠ a v :=
  (pairRows_exact a u v).mp (model_of_subset rows good)

private theorem retain_outside {q : Base} {s : State} {r : Clause Nat}
    (seen : r ∈ q.1) (short : r.length ≤ 2) :
    r ∈ HornHull.binaryPart (current ((setup q).1,s)) :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ seen),decide_eq_true short⟩

private theorem first_wire {f : CNF Nat} {s : State} {e : Offer}
    (used : e ∈ s) : pairRows (e.1.2,e.2.2.2.1) ⊆ HornHull.binaryPart (current (f,s)) := by
  intro r seen
  have body : r ∈ reduced e.1.2 e.2 := List.mem_append_left _ seen
  have new : r ∈ facts s := List.mem_flatMap.mpr ⟨e,used,body⟩
  exact List.mem_filter.mpr ⟨List.mem_append_right _ new,decide_eq_true (pair_width seen)⟩

private theorem add_from_wire {w : Workspace} {s : State} {producer consumer : Offer}
    (key : consumer ∈ w.2) (prior : producer ∈ s)
    (u : consumer.2.1 = producer.2.2.2.1) (v : consumer.2.2.1 = producer.1.2) :
    consumer ∈ step w s := by
  refine step_mem.mpr ⟨key,Or.inr ((admits_exact consumer).mpr ?_)⟩
  intro a base
  rw [u,v]
  exact (opposite_from_rows (first_wire prior) base).symm

attribute [local irreducible] GuardImplicationTable.build step close

theorem first_accepted (d : Bool) : aOffer ∈ reached (bank d) 1 := by
  rw [reached_succ]
  refine (step_mem (w := bank d) (s := reached (bank d) 0)).mpr
    ⟨a_key d,Or.inr ((admits_exact aOffer).mpr ?_)⟩
  have inExt : pairRows (4,5) ⊆ external d := by cases d <;> decide +kernel
  have inBinary : pairRows (4,5) ⊆
      HornHull.binaryPart (current ((bank d).1,reached (bank d) 0)) :=
    fun _ h => retain_outside (q := input d) (inExt h) (pair_width h)
  exact fun _ h => opposite_from_rows inBinary h

theorem second_accepted (d : Bool) : bOffer ∈ reached (bank d) 2 := by
  rw [reached_succ]
  exact add_from_wire (b_key d) (first_accepted d) rfl rfl

theorem third_accepted (d : Bool) : cOffer ∈ reached (bank d) 3 := by
  rw [reached_succ]
  exact add_from_wire (c_key d) (second_accepted d) rfl rfl

private def middleQuiet : Nat → Bool := fun v => [5,6].contains v
private def lastQuiet : Nat → Bool := fun v => [0,1,5].contains v

private theorem middle_quiet_frame (d : Bool) : (frame (input d)).eval middleQuiet = true := by
  cases d <;> decide +kernel

private theorem last_quiet_frame (d : Bool) : (frame (input d)).eval lastQuiet = true := by
  cases d <;> decide +kernel

private theorem middle_quiet_pairs : ∀ s ∈ splits middle,middleQuiet s.1 = middleQuiet s.2.1 := by
  decide +kernel

private theorem last_quiet_pairs : ∀ s ∈ splits last,lastQuiet s.1 = lastQuiet s.2.1 := by
  decide +kernel

private theorem initial_certificate {d : Bool} {e : Offer} (seen : e ∈ reached (bank d) 1) :
    admits (GuardImplicationTable.build (HornHull.binaryPart (bank d).1),e) = true := by
  rw [reached_succ] at seen
  have accepted := ((step_mem (w := bank d) (s := reached (bank d) 0)).mp seen).2.resolve_left List.not_mem_nil
  simpa only [reached,Function.iterate_zero,id_eq,current,facts,List.flatMap_nil,List.append_nil] using accepted

private theorem strip_nonbinary {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (HornHull.binaryPart f).eval a = true :=
  model_of_subset (fun _ h => (List.mem_filter.mp h).1) model

theorem only_first_in_round_one (d : Bool) {e : Offer} (seen : e ∈ reached (bank d) 1) :
    e.1 = firstLoc := by
  have inPool : e ∈ inventory (input d).2 := (reached_bounded (bank d) 1).subset seen
  obtain ⟨named,shape⟩ := inventory_mem.mp inPool
  have tags : e.1 = firstLoc ∨ e.1 = midLoc ∨ e.1 = lastLoc := by
    simpa only [input,actual_locations,List.mem_cons,List.not_mem_nil,or_false] using named
  rcases tags with firstSite | midSite | lastSite
  · exact firstSite
  · have order : e.2 ∈ splits middle := by rw [midSite] at shape; exact shape
    have diff := (admits_exact e).mp (initial_certificate seen) middleQuiet
      (strip_nonbinary (middle_quiet_frame d))
    exact (diff (middle_quiet_pairs _ order)).elim
  · have order : e.2 ∈ splits last := by rw [lastSite] at shape; exact shape
    have diff := (admits_exact e).mp (initial_certificate seen) lastQuiet
      (strip_nonbinary (last_quiet_frame d))
    exact (diff (last_quiet_pairs _ order)).elim

private theorem last_quiet_after_one (d : Bool) :
    (current ((bank d).1,reached (bank d) 1)).eval lastQuiet = true := by
  change (frame (input d) ++ facts (reached (bank d) 1)).eval lastQuiet = true
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨last_quiet_frame d,(CNF.eval_flatMap_eq_true_iff ..).mpr ?_⟩
  intro e seen
  have inPool : e ∈ inventory (input d).2 := (reached_bounded (bank d) 1).subset seen
  obtain ⟨on,chosen⟩ := inventory_mem.mp inPool
  obtain ⟨same,ports⟩ := frame_has_tie (last_quiet_frame d) on
  have carries := (admits_exact e).mp (initial_certificate seen) lastQuiet
    (strip_nonbinary (last_quiet_frame d))
  have original : (packet e.1.1).eval lastQuiet = true := by
    rw [only_first_in_round_one d seen]
    decide +kernel
  exact (replacement_exact chosen same ports carries).mpr original

theorem last_absent_in_round_two (d : Bool) {e : Offer} (was : e.1 = lastLoc) :
    e ∉ reached (bank d) 2 := by
  rw [reached_succ]
  intro picked
  rcases ((step_mem (w := bank d) (s := reached (bank d) 1)).mp picked).2 with keep | add
  · have clash := was.symm.trans (only_first_in_round_one d keep)
    exact (by decide +kernel : lastLoc ≠ firstLoc) clash
  · have inPool : e ∈ inventory (input d).2 := (step_bounded _ _).subset picked
    have placed := (inventory_mem.mp inPool).2
    have shape : e.2 ∈ splits last := by rw [was] at placed; exact placed
    have diff := (admits_exact e).mp add lastQuiet (strip_nonbinary (last_quiet_after_one d))
    exact diff (last_quiet_pairs _ shape)

theorem strict_rounds (d : Bool) :
    reached (bank d) 1 ≠ reached (bank d) 2 ∧ reached (bank d) 2 ≠ reached (bank d) 3 := by
  constructor
  · intro eq
    have early : bOffer ∈ reached (bank d) 1 := eq.symm ▸ second_accepted d
    exact (by decide +kernel : bOffer.1 ≠ firstLoc) (only_first_in_round_one d early)
  · intro eq
    have early : cOffer ∈ reached (bank d) 2 := eq.symm ▸ third_accepted d
    exact last_absent_in_round_two d rfl early

theorem all_covered (d : Bool) : ∀ p ∈ (input d).2,∃ t : Split,(p,t) ∈ close (bank d) := by
  intro p present
  have a := reached_least (close_fixed (bank d)) 1 (first_accepted d)
  have b := reached_least (close_fixed (bank d)) 2 (second_accepted d)
  have c := reached_least (close_fixed (bank d)) 3 (third_accepted d)
  change p ∈ locate sites at present
  rw [actual_locations] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl
  · exact ⟨aOffer.2,a⟩
  · exact ⟨bOffer.2,b⟩
  · exact ⟨cOffer.2,c⟩

theorem compiled_binary (d : Bool) : ∀ r ∈ compile (input d),r.length ≤ 2 :=
  compile_binary (q := input d) (by cases d <;> decide +kernel) (all_covered d)

private theorem learned_in_output {q : Base} {e : Offer} (found : e ∈ close (setup q)) :
    reduced e.1.2 e.2 ⊆ compile q := by
  intro r seen
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,found,seen⟩))

private theorem compiled_impossible : ¬(compile (input true)).Satisfiable := by
  rintro ⟨a,model⟩
  have aGround := reached_least (close_fixed (bank true)) 1 (first_accepted true)
  have cGround := reached_least (close_fixed (bank true)) 3 (third_accepted true)
  have startRows : pairRows (20,0) ⊆ compile (input true) :=
    fun _ hr => learned_in_output (q := input true) (e := aOffer) aGround (List.mem_append_left _ hr)
  have endRows : pairRows (26,6) ⊆ compile (input true) :=
    fun _ hr => learned_in_output (q := input true) (e := cOffer) cGround (List.mem_append_left _ hr)
  have firstOpp := opposite_from_rows startRows model
  have lastOpp := opposite_from_rows endRows model
  have outer := ((compile_exact (external true) sites a).mp model).1
  have linkRows : Overlap.link 20 26 ⊆ external true := by decide +kernel
  have oppRows : pairRows (0,6) ⊆ external true := by decide +kernel
  have equal := (Overlap.link_exact a 20 26).mp (model_of_subset linkRows outer)
  have diff := opposite_from_rows oppRows outer
  cases b : a 20 <;> cases x : a 0 <;> cases y : a 6 <;> simp_all

private theorem compiled_satisfiable : (compile (input false)).Satisfiable := by
  let a : Nat → Bool := fun v => [5,6,7,20,21,22,23,24,25].contains v
  exact ⟨a,(compile_exact (external false) sites a).mpr ⟨by decide +kernel,by decide +kernel⟩⟩

attribute [local irreducible] TwoSAT.solve compile in
theorem both_decided :
    decidePrepared (compile (input true)) = some false ∧
    decidePrepared (compile (input false)) = some true := by
  have denied : TwoSAT.solve (compile (input true)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact compiled_impossible ((TwoSAT.solve_eq_true_iff _).mp yes).2
  have accepted : TwoSAT.solve (compile (input false)) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨compiled_binary false,compiled_satisfiable⟩
  exact ⟨(decidePrepared_binary (compiled_binary true)).trans (congrArg some denied),
    (decidePrepared_binary (compiled_binary false)).trans (congrArg some accepted)⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair.Closure.Controls
