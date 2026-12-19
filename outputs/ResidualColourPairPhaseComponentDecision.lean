import ResidualColourPairPhaseComponents

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents

open Cslib.Logic.PL Cslib.Complexity
open Erase (inspect)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build precedes)

def determines (o : Oracle) (x : Nat) (bit : Bool) (v : Nat) : Bool :=
  precedes o (x,bit) (v,false) || precedes o (x,bit) (v,true)

def splits (q : Region) (o : Oracle) (x : Nat) : Bool :=
  q.2.all fun v => determines o x false v && determines o x true v

def pick (q : Region) (o : Oracle) : Option Nat := (0 :: q.2).find? (splits q o)

def candidate (o : Oracle) (root : Nat) (bit : Bool) (v : Nat) : Bool :=
  if v == root then bit else precedes o (root,bit) (v,true)

def phaseTest (q : Region) (o : Oracle) (root : Nat) (bit : Bool) : Bool :=
  let z := candidate o root bit
  (localFrame q).eval z && TwoSAT.solve (LearnedSign.SharedParity.parityCNF q.1 (localOff q.2 z))

def twoTests (q : Region) (o : Oracle) (root : Nat) : Bool :=
  phaseTest q o root false || phaseTest q o root true

def decideWith (q : Region) (o : Oracle) : Option Bool :=
  if o.1 then some false else (pick q o).map (twoTests q o)

def decideRegion (q : Region) : Option Bool :=
  decideWith q (build (localFrame q))

def decideParts (p : Erase.Pattern) : Option Bool :=
  CutFactor.report ((regions p).map fun r => decideRegion (p,r))

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then decideParts p else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

def AtMostTwoProjections (f : CNF Nat) (names : List Nat) : Prop :=
  ∃ a b : Nat → Bool, ∀ z,f.eval z = true →
    (∀ v ∈ names,z v = a v) ∨ (∀ v ∈ names,z v = b v)

def AtMostTwo (q : Region) : Prop := AtMostTwoProjections (localFrame q) q.2

theorem precedes_value {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {u v : Feedback.Lit} :
    precedes (build f) u v = true ↔
      ∀ z,f.eval z = true → z u.1 = u.2 → z v.1 = v.2 := by
  simpa only [GuardAnchorOrder.Precedes,Cslib.Logic.PL.Literal.eval,beq_iff_eq] using
    GuardImplicationTable.precedes_exact width u v

theorem projected_candidate_agrees {q : Region} {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    {root : Nat} (split : splits q (build f) root = true)
    {z : Nat → Bool} (model : f.eval z = true) {v : Nat} (live : v ∈ q.2) :
    candidate (build f) root (z root) v = z v := by
  by_cases equal : v = root
  · subst v
    simp [candidate]
  · rw [candidate,ite_eq_right (fun yes => equal (beq_iff_eq.mp yes))]
    have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp split v live)
    have any : determines (build f) root (z root) v = true := by
      cases hz : z root
      · simpa [hz] using both.1
      · simpa [hz] using both.2
    rcases Bool.or_eq_true_iff.mp any with zero | one
    · have value : z v = false := (precedes_value width).mp zero z model rfl
      rw [value]
      apply Bool.eq_false_iff.mpr
      intro impossible
      exact Bool.false_ne_true (value.symm.trans ((precedes_value width).mp impossible z model rfl))
    · rw [one,(precedes_value width).mp one z model rfl]

theorem candidate_agrees {q : Region} {root : Nat} (split : splits q (build (localFrame q)) root = true)
    {z : Nat → Bool} (model : (localFrame q).eval z = true) {v : Nat} (live : v ∈ q.2) :
    candidate (build (localFrame q)) root (z root) v = z v :=
  projected_candidate_agrees (local_frame_width q) split model live

private theorem eval_agrees {q : Region} {z a : Nat → Bool} (onNames : ∀ v ∈ q.2,a v = z v)
    (model : (localFrame q).eval z = true) : (localFrame q).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c used)
  have good : l.1 ∈ q.2 :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp used).2 l hl)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(onNames l.1 good).trans yes⟩

theorem sat_parity (q : Region) (z : Nat → Bool) :
    TwoSAT.solve (LearnedSign.SharedParity.parityCNF q.1 (localOff q.2 z)) = true ↔
      ∃ d,(Feedback.system q.1 (localOff q.2 z)).Holds d := by
  rw [TwoSAT.solve_eq_true_iff_mem]
  constructor
  · rintro ⟨_,d,fit⟩
    exact ⟨d,(LearnedSign.SharedParity.parity_cnf_exact ..).mp fit⟩
  · rintro ⟨d,fit⟩
    exact ⟨LearnedSign.SharedParity.parity_width q.1 (localOff q.2 z),d,
      (LearnedSign.SharedParity.parity_cnf_exact ..).mpr fit⟩

theorem phase_test_exact {q : Region} {root : Nat} (split : splits q (build (localFrame q)) root = true) (bit : Bool) :
    phaseTest q (build (localFrame q)) root bit = true ↔
      ∃ z d : Nat → Bool,LocalModel q z d ∧ z root = bit := by
  let a := candidate (build (localFrame q)) root bit
  change ((localFrame q).eval a && TwoSAT.solve (LearnedSign.SharedParity.parityCNF q.1 (localOff q.2 a))) = true ↔ _
  rw [Bool.and_eq_true_iff,sat_parity]
  constructor
  · rintro ⟨base,d,parity⟩
    exact ⟨a,d,⟨base,parity⟩,by simp [a,candidate]⟩
  · rintro ⟨z,d,⟨base,parity⟩,pin⟩
    have agrees (v : Nat) (live : v ∈ q.2) : a v = z v := by
      simpa only [a,← pin] using candidate_agrees split base live
    have sameOff : localOff q.2 a = localOff q.2 z :=
      List.filter_congr fun v used => congrArg Bool.not (agrees v used)
    exact ⟨eval_agrees agrees base,d,by rwa [sameOff]⟩

theorem two_tests_exact {q : Region} {root : Nat} (split : splits q (build (localFrame q)) root = true) :
    twoTests q (build (localFrame q)) root = true ↔ LocalFeasible q := by
  rw [twoTests,Bool.or_eq_true_iff,phase_test_exact split false,phase_test_exact split true]
  constructor
  · rintro (⟨z,d,fit,_⟩ | ⟨z,d,fit,_⟩) <;> exact ⟨z,d,fit⟩
  · rintro ⟨z,d,fit⟩
    cases bit : z root with
    | false => exact .inl ⟨z,d,fit,bit⟩
    | true => exact .inr ⟨z,d,fit,bit⟩

theorem decide_region_exact {q : Region} {b : Bool} (got : decideRegion q = some b) :
    b = true ↔ LocalFeasible q := by
  rw [decideRegion,decideWith] at got
  split at got
  · rename_i no
    obtain rfl := Option.some.inj got
    exact iff_of_false (by decide) (by
      rintro ⟨z,d,fit⟩
      exact (GuardImplicationTable.conflict_exact (local_frame_width q)).mp no ⟨z,fit.1⟩)
  · cases h : pick q (build (localFrame q)) with
    | none => simp [h] at got
    | some x =>
      have same : twoTests q (build (localFrame q)) x = b := by simpa [h] using got
      subst b
      have split : splits q (build (localFrame q)) x = true := List.find?_some (p := splits q _) h
      exact two_tests_exact split

private theorem determined_by {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {root v : Nat} {bit : Bool}
    (unique : ∃ t,∀ z,f.eval z = true → z root = bit → z v = t) :
    determines (build f) root bit v = true := by
  obtain ⟨t,proof⟩ := unique
  cases t
  · exact Bool.or_eq_true_iff.mpr (.inl ((precedes_value width).mpr proof))
  · exact Bool.or_eq_true_iff.mpr (.inr ((precedes_value width).mpr proof))

theorem pivot_of_two_projections {q : Region} {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (bound : AtMostTwoProjections f q.2) :
    ∃ root ∈ 0 :: q.2,splits q (build f) root = true := by
  obtain ⟨a,b,all⟩ := bound
  have pivotFits (root : Nat) (known : ∀ v ∈ q.2,∀ bit,
      ∃ t,∀ z,f.eval z = true → z root = bit → z v = t) :
      splits q (build f) root = true :=
    List.all_eq_true.mpr fun v used =>
      Bool.and_eq_true_iff.mpr ⟨determined_by width (known v used false),determined_by width (known v used true)⟩
  by_cases same : ∀ v ∈ q.2,a v = b v
  · refine ⟨0,List.mem_cons_self,pivotFits 0 (fun v live _ => ⟨a v,?_⟩)⟩
    intro z fit _
    rcases all z fit with first | second
    · exact first v live
    · exact (second v live).trans (same v live).symm
  · push Not at same
    obtain ⟨x,used,apart⟩ := same
    refine ⟨x,List.mem_cons_of_mem _ used,pivotFits x ?_⟩
    intro v live bit
    by_cases pinnedA : a x = bit
    · refine ⟨a v,fun z fit pinned => ?_⟩
      rcases all z fit with first | second
      · exact first v live
      · exact (apart (pinnedA.trans (pinned.symm.trans (second x used)))).elim
    · refine ⟨b v,fun z fit pinned => ?_⟩
      rcases all z fit with first | second
      · exact (pinnedA ((first x used).symm.trans pinned)).elim
      · exact second v live

theorem decide_region_total {q : Region} (bound : AtMostTwo q) : ∃ b,decideRegion q = some b := by
  unfold decideRegion decideWith
  split
  · exact ⟨false,rfl⟩
  · obtain ⟨root,used,yes⟩ := pivot_of_two_projections (local_frame_width q) bound
    cases h : pick q (build (localFrame q)) with
    | some x => exact ⟨twoTests q _ x,rfl⟩
    | none => exact ((List.find?_eq_none.mp h root used) yes).elim

theorem decide_parts_exact {p : Erase.Pattern} {b : Bool} (got : decideParts p = some b) :
    b = true ↔ ∀ r ∈ regions p,LocalFeasible (p,r) := by
  cases b
  · have has := CutFactor.report_false got
    obtain ⟨r,listed,bad⟩ := List.mem_map.mp has
    exact iff_of_false (by decide) (fun all => Bool.false_ne_true ((decide_region_exact bad).mpr (all r listed)))
  · have all := CutFactor.report_true got
    exact ⟨fun _ r used => (decide_region_exact (all _ (List.mem_map_of_mem used))).mp rfl,fun _ => rfl⟩

theorem decide_parts_total {p : Erase.Pattern} (bound : ∀ r ∈ regions p,AtMostTwo (p,r)) :
    ∃ b,decideParts p = some b := by
  let answers := (regions p).map fun r => decideRegion (p,r)
  change ∃ b,CutFactor.report answers = some b
  by_cases bad : answers.contains (some false) = true
  · exact ⟨false,by rw [CutFactor.report,ite_eq_left bad]⟩
  · have all : answers.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro a used
      obtain ⟨r,live,rfl⟩ := List.mem_map.mp used
      obtain ⟨b,hit⟩ := decide_region_total (bound r live)
      cases b
      · exact (bad (List.contains_iff_mem.mpr (hit ▸ used))).elim
      · simp [hit]
    exact ⟨true,CutFactor.report_all_true (fun r used => beq_iff_eq.mp (List.all_eq_true.mp all r used))⟩

theorem attempt_exact {g : Graph} {v : Nat} {b : Bool} (live : v ∈ g.1)
    (got : attempt (g,v) = some b) : b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,v)) then decideParts (inspect (g,v)) else none) = some b at got
  split at got
  · rename_i good
    exact (decide_parts_exact got).trans ((components_exact _).trans (boundary_exact live good).symm)
  · contradiction

theorem attempt_total {g : Graph} {v : Nat} (good : shape (inspect (g,v)) = true)
    (bound : ∀ r ∈ regions (inspect (g,v)),AtMostTwo (inspect (g,v),r)) :
    ∃ b,attempt (g,v) = some b := by
  simpa [attempt,good] using decide_parts_total bound

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,step⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live step

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents
