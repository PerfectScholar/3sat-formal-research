import ResidualScopeExteriorTrace
import ResidualScopeMomentModelDensity
import Mathlib.Data.List.Sublists

/-! Exact bounded-scope recognition and search on the raw binary names. -/
namespace CanonicalResidual.PinSummary.ExteriorScope

open Cslib.Logic.PL
open MomentBall (selections selections_exact selections_count frame readName rank readName_rank readName_mem
  readName_injective decode_rank decode degreeHull)

def passes (f : CNF Nat) (s a x : List Nat) : Bool :=
  f.eval (blend s x.contains a.contains)

def complete (d : Nat) (f : CNF Nat) (s a : List Nat) : Option (List Nat) :=
  (selections d s).find? (passes f s a)

def probeLimit (d : Nat) : Nat := min (footprint d) (3*2^d)

def checkPrepared (d : Nat) (f : CNF Nat) (exteriors : List (List Nat)) (s : List Nat) : Bool :=
  let choices := selections d s
  exteriors.all (fun a => choices.any (passes f s a))

def check (d : Nat) (f : CNF Nat) (s : List Nat) : Bool :=
  checkPrepared d f (selections (probeLimit d) f.distinctVars) s

def widthCheck (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

theorem widthCheck_exact (f : CNF Nat) : widthCheck f = true ↔ WidthThree f := by
  simp [widthCheck,WidthThree,List.all_eq_true]

def findScope (d : Nat) (f : CNF Nat) : Option (List Nat) :=
  if widthCheck f then
    let exteriors := selections (probeLimit d) f.distinctVars
    (selections d f.distinctVars).find? (checkPrepared d f exteriors)
  else none

def solve (d : Nat) (f : CNF Nat) : Option (List Nat) :=
  (findScope d f).bind (fun s => complete d f s [])

private theorem inner_list (s : List Nat) (x : Nat → Bool) (a : Nat → Bool) :
    blend s (s.filter x).contains a = blend s x a := by
  funext v
  by_cases h : v ∈ s
  · cases chosen : x v <;> simp [blend,List.mem_filter,h,chosen]
  · simp [blend,h]

private theorem footprint_mono : Monotone footprint := by
  intro a b h
  unfold footprint
  gcongr

theorem failed_exterior_has_branch_trace {f : CNF Nat} (wide : WidthThree f)
    {s : List Nat} {a : Nat → Bool} (fails : Fails f s a) :
    ∃ trace : List Nat, trace.length ≤ 3*2^s.length ∧ trace ⊆ f.distinctVars ∧
      (∀ v ∈ trace, v ∉ s) ∧ ∀ b : Nat → Bool, (∀ v ∈ trace, b v = a v) → Fails f s b := by
  classical
  let choices := s.sublists
  have blocked (p : {xs // xs ∈ choices}) :=
    false_clause (fails p.val.contains)
  choose chosen used rejected using blocked
  let names (p : {xs // xs ∈ choices}) := (outer s (chosen p)).map Prod.fst
  let trace := choices.attach.flatMap names
  have length : trace.length ≤ 3*2^s.length := by
    have bound (xs : List {ys // ys ∈ choices}) : (xs.flatMap names).length ≤ 3*xs.length := by
      induction xs with
      | nil => simp
      | cons p tail ih =>
        have cap : (names p).length ≤ 3 := by
          simp only [names,List.length_map]
          exact (List.length_filter_le _ _).trans (wide _ (used p))
        simp only [List.flatMap_cons,List.length_append,List.length_cons]
        omega
    simpa only [trace,List.length_attach,choices,List.length_sublists] using bound choices.attach
  have occurs {v : Nat} (h : v ∈ trace) : ∃ p : {xs // xs ∈ choices}, ∃ l ∈ outer s (chosen p), l.1 = v := by
    obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp mem
    exact ⟨p,l,hl,eq⟩
  refine ⟨trace,length,?_,?_,?_⟩
  · intro v hv
    obtain ⟨p,l,hl,rfl⟩ := occurs hv
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,used p,l.2,(List.mem_filter.mp hl).1⟩)
  · intro v hv
    obtain ⟨p,l,hl,rfl⟩ := occurs hv
    simpa [List.contains_iff_mem] using (List.mem_filter.mp hl).2
  · intro b agrees x
    let p : {xs // xs ∈ choices} := ⟨s.filter x,List.mem_sublists.mpr List.filter_sublist⟩
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have still := (CNF.eval_eq_true_iff ..).mp yes _ (used p)
    have kept : (chosen p).eval (blend s x b) = (chosen p).eval (blend s x a) := by
      apply Clause.eval_congr
      intro l hl
      by_cases same : l.1 ∈ s
      · simp [blend,same]
      · have marked : l.1 ∈ trace := List.mem_flatMap.mpr ⟨p,by simp,
          List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hl,by simp [same]⟩,rfl⟩⟩
        simpa [blend,same] using agrees l.1 marked
    rw [kept,← inner_list] at still
    exact Bool.false_ne_true ((rejected p).symm.trans still)

private theorem failed_exterior_has_probe {d : Nat} {f : CNF Nat} (wide : WidthThree f)
    {s : List Nat} (small : s.length ≤ d) {a : Nat → Bool} (fails : Fails f s a) :
    ∃ trace : List Nat, trace.length ≤ probeLimit d ∧ trace ⊆ f.distinctVars ∧
      ∀ b : Nat → Bool, (∀ v ∈ trace, b v = a v) → Fails f s b := by
  by_cases few : footprint d ≤ 3*2^d
  · obtain ⟨trace,count,live,_,locked⟩ := failed_exterior_has_trace wide fails
    exact ⟨trace,by rw [probeLimit,min_eq_left few]; exact count.trans (footprint_mono small),live,locked⟩
  · obtain ⟨trace,count,live,_,locked⟩ := failed_exterior_has_branch_trace wide fails
    refine ⟨trace,?_,live,locked⟩
    rw [probeLimit,min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge few))]
    exact count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small))

theorem complete_sound {d : Nat} {f : CNF Nat} {s a x : List Nat}
    (yes : complete d f s a = some x) : passes f s a x = true ∧ x ⊆ s := by
  exact ⟨List.find?_some (p := passes f s a) yes,
    ((selections_exact d s x).mp (List.mem_of_find?_eq_some yes)).2⟩

theorem complete_none_iff {d : Nat} (f : CNF Nat) (s a : List Nat) (small : s.length ≤ d) :
    complete d f s a = none ↔ Fails f s a.contains := by
  rw [complete,List.find?_eq_none]
  constructor
  · intro none x
    have hs : s.filter x ∈ selections d s := (selections_exact ..).mpr
      ⟨(List.length_filter_le ..).trans small,List.filter_sublist.subset⟩
    have no := Bool.eq_false_of_not_eq_true (none (s.filter x) hs)
    change f.eval (blend s (s.filter x).contains a.contains) = false at no
    rwa [inner_list] at no
  · intro no x hx
    exact Bool.eq_false_iff.mp (no x.contains)

theorem check_complete {d : Nat} {f : CNF Nat} {s : List Nat}
    (small : s.length ≤ d) (cover : Universal f s) : check d f s = true := by
  apply List.all_eq_true.mpr
  intro a _
  obtain ⟨x,yes⟩ := cover a.contains
  have hs : s.filter x ∈ selections d s := (selections_exact ..).mpr
    ⟨(List.length_filter_le ..).trans small,List.filter_sublist.subset⟩
  apply List.any_eq_true.mpr
  exact ⟨s.filter x,hs,by change f.eval (blend s (s.filter x).contains a.contains) = true; rwa [inner_list]⟩

theorem check_sound {d : Nat} {f : CNF Nat} {s : List Nat} (small : s.length ≤ d)
    (wide : WidthThree f) (checked : check d f s = true) : Universal f s := by
  classical
  intro a
  by_contra! no
  have bad : Fails f s a := fun x => Bool.eq_false_of_not_eq_true (no x)
  obtain ⟨trace,count,known,locked⟩ := failed_exterior_has_probe wide small bad
  let b := trace.filter a
  have candidate : b ∈ selections (probeLimit d) f.distinctVars := (selections_exact ..).mpr
    ⟨(List.length_filter_le ..).trans count,
      fun v hv => known (List.mem_filter.mp hv).1⟩
  have agrees : ∀ v ∈ trace, b.contains v = a v := by
    intro v seen
    cases flag : a v <;> simp [b,List.mem_filter,seen,flag]
  have kills := locked b.contains agrees
  obtain ⟨moves,_,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked b candidate)
  have none := kills moves.contains
  exact Bool.false_ne_true (none.symm.trans yes)

theorem check_exact {d : Nat} {f : CNF Nat} {s : List Nat} (small : s.length ≤ d) (wide : WidthThree f) :
    check d f s = true ↔ Universal f s := ⟨check_sound small wide,check_complete small⟩

theorem find_sound {d : Nat} {f : CNF Nat} {s : List Nat} (found : findScope d f = some s) :
    WidthThree f ∧ s.length ≤ d ∧ s ⊆ f.distinctVars ∧ Universal f s := by
  unfold findScope at found
  split at found
  · rename_i wide
    have first := (selections_exact d f.distinctVars s).mp (List.mem_of_find?_eq_some found)
    have checked := List.find?_some (p := check d f) found
    have valid := (widthCheck_exact f).mp wide
    exact ⟨valid,first.1,first.2,check_sound first.1 valid checked⟩
  · contradiction

theorem find_complete {d : Nat} {f : CNF Nat} {s : List Nat}
    (wide : WidthThree f) (small : s.length ≤ d) (live : s ⊆ f.distinctVars)
    (cover : Universal f s) : ∃ got, findScope d f = some got := by
  have seen := (selections_exact d f.distinctVars s).mpr ⟨small,live⟩
  have good := check_complete small cover
  cases returned : findScope d f with
  | some got => exact ⟨got,rfl⟩
  | none =>
    have flag := (widthCheck_exact f).mpr wide
    simp only [findScope,flag,ite_true] at returned
    exact (((List.find?_eq_none.mp returned) s seen) good).elim

theorem solve_sound {d : Nat} {f : CNF Nat} {x : List Nat} (answer : solve d f = some x) :
    f.eval x.contains = true := by
  obtain ⟨s,found,returned⟩ := Option.bind_eq_some_iff.mp answer
  have yes := (complete_sound returned).1
  rw [passes] at yes
  have same : blend s x.contains (List.contains ([] : List Nat)) = x.contains := by
    funext v
    by_cases hv : v ∈ s
    · simp [blend,hv]
    · have no : v ∉ x := fun h => hv ((complete_sound returned).2 h)
      simp [blend,hv,no]
  rwa [same] at yes

theorem solve_complete {d : Nat} {f : CNF Nat} {s : List Nat}
    (wide : WidthThree f) (small : s.length ≤ d) (live : s ⊆ f.distinctVars) (cover : Universal f s) :
    ∃ x, solve d f = some x := by
  obtain ⟨got,found⟩ := find_complete wide small live cover
  have fit := find_sound found
  cases ready : complete d f got [] with
  | some x => exact ⟨x,by simp [solve,found,ready]⟩
  | none =>
    have no := (complete_none_iff f got [] fit.2.1).mp ready
    obtain ⟨x,yes⟩ := fit.2.2.2 (List.contains ([] : List Nat))
    exact (Bool.false_ne_true ((no x).symm.trans yes)).elim

theorem proper_hull_has_scope {f : CNF Nat} {d : Nat} (proper : degreeHull d f ≠ ⊤) :
    ∃ s : List Nat, s.length ≤ d ∧ s ⊆ f.distinctVars ∧ Universal f s := by
  classical
  obtain ⟨positions,small,covers⟩ := MomentCofactor.proper_hull_supported_fibres f d proper
  let names := positions.toList.map (readName f)
  refine ⟨names,by simpa [names] using small,?_,?_⟩
  · intro v seen
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
    exact readName_mem f i
  · intro a
    obtain ⟨x,yes,agrees⟩ := covers (fun i => a (readName f i))
    refine ⟨decode f x,?_⟩
    rw [← yes]
    apply CNF.eval_congr
    intro v hv
    have live := CNF.mem_distinctVars.mpr hv
    by_cases seen : v ∈ names
    · simp [blend,seen]
    · have off : rank f live ∉ positions := fun in_ => seen (List.mem_map.mpr
        ⟨rank f live,Finset.mem_toList.mpr in_,readName_rank f live⟩)
      have same := agrees (rank f live) off
      rw [readName_rank f live] at same
      simpa [blend,List.contains_iff_mem,seen,decode_rank f x live] using same.symm

theorem solve_on_proper_hull {f : CNF Nat} {d : Nat} (wide : WidthThree f)
    (proper : degreeHull d f ≠ ⊤) : ∃ x, solve d f = some x := by
  obtain ⟨s,small,live,cover⟩ := proper_hull_has_scope proper
  exact solve_complete wide small live cover

theorem candidate_counts (d : Nat) (f : CNF Nat) (s : List Nat) :
    (selections d f.distinctVars).length = (f.numVars+1)^d ∧
      (selections (probeLimit d) f.distinctVars).length = (f.numVars+1)^(probeLimit d) ∧
      (selections d s).length = (s.length+1)^d := by
  simp only [selections_count,CNF.length_distinctVars,and_self]

end CanonicalResidual.PinSummary.ExteriorScope
