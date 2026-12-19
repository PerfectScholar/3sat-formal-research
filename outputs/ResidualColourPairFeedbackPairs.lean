import ResidualColourPairChoiceFeedbackNative
import BinaryCoreBarrier

/-! Two compatible pins share the union of their separately forced nonmembers. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback.Pair

open Cslib.Logic.PL Cslib.Complexity
open Erase (Pattern inspect erase)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle Rows build precedes read recordRows)
open BoundaryStates (majority majorityFirstSecond majorityFirstThird majoritySecondThird)

abbrev Pins := Lit × Lit
abbrev Catalogue := List Pins

def approved (l r : Lit) : Bool :=
  decide (l.1 < r.1) || (l.1 == r.1 && (!l.2 || r.2))

def literals (p : Pattern) : Clause Nat := (Feedback.pool p).dedup

def catalogue (p : Pattern) : Catalogue :=
  let ls := literals p
  ls.flatMap fun l => (ls.filter (approved l)).map (l,·)

def book (p : Pattern) (o : Oracle) : Rows :=
  recordRows (literals p) fun l => (under p o l).map (·,false)

def combined (rs : Rows) (pins : Pins) : List Nat :=
  ((read rs pins.1).map Prod.fst) ++ ((read rs pins.2).map Prod.fst)

def skip (o : Oracle) (pins : Pins) : Bool := precedes o pins.1 pins.2.negate

def trialPair (p : Pattern) (o : Oracle) (rs : Rows) (q : Pins) : Bool :=
  !skip o q && clashes p (combined rs q)

def denial (q : Pins) : Clause Nat := [q.1.negate,q.2.negate]

def premise (p : Pattern) (known : Catalogue) : CNF Nat := frame p ++ known.map denial

def gather (p : Pattern) (o : Oracle) (rs : Rows) (known : Catalogue) : Catalogue :=
  (catalogue p).filter fun q => known.contains q || trialPair p o rs q

def pass (p : Pattern) (known : Catalogue) : Catalogue :=
  if known == catalogue p then known else
    let o := build (premise p known)
    if Feedback.dead p o then catalogue p
    else gather p o (book p o) known

def run (p : Pattern) (n : Nat) : Catalogue := (pass p)^[n] []

def close (p : Pattern) : Catalogue := run p (catalogue p).length

abbrev State := Bool × Catalogue

def advance (p : Pattern) (s : State) : State :=
  if s.1 then s else
    let result := pass p s.2
    (result == s.2,result)

def execute (p : Pattern) : Catalogue := ((advance p)^[(catalogue p).length] (false,[])).2

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then Feedback.finish p (premise p (execute p)) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun v => attempt (g,v)

private theorem forces_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) (l r : Lit) :
    precedes (build f) l r = true ↔ ∀ a, f.eval a = true → a l.1 = l.2 → a r.1 = r.2 := by
  simpa only [GuardAnchorOrder.Precedes,Cslib.Logic.PL.Literal.eval,beq_iff_eq] using
    GuardImplicationTable.precedes_exact width l r

private theorem opposite (a b : Bool) : a = !b ↔ a ≠ b := by cases a <;> cases b <;> decide

private theorem negate_value (l : Lit) (a : Nat → Bool) :
    a l.negate.1 = l.negate.2 ↔ a l.1 ≠ l.2 := opposite _ _

theorem skip_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) (q : Pins) :
    skip (build f) q = true ↔ ¬ ∃ a, f.eval a = true ∧ a q.1.1 = q.1.2 ∧ a q.2.1 = q.2.2 := by
  rw [skip,forces_exact width,not_exists]
  simp only [negate_value,not_and,ne_eq]

theorem forced_by_either {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) {q : Pins}
    (compatible : ∃ a, f.eval a = true ∧ a q.1.1 = q.1.2 ∧ a q.2.1 = q.2.2) (r : Lit) :
    (∀ a, f.eval a = true → a q.1.1 = q.1.2 → a q.2.1 = q.2.2 → a r.1 = r.2) ↔
      precedes (build f) q.1 r = true ∨ precedes (build f) q.2 r = true := by
  rw [forces_exact width,forces_exact width]
  constructor
  · intro joint
    by_contra no
    push Not at no
    obtain ⟨a,ha,aL,aR⟩ := compatible
    obtain ⟨b,hb,bL,bNo⟩ := no.1
    obtain ⟨c,hc,cR,cNo⟩ := no.2
    have mb : b r.1 = !r.2 := (opposite ..).mpr bNo
    have mc : c r.1 = !r.2 := (opposite ..).mpr cNo
    have good := BinaryCoreSummary.widthTwo_majority f width a b c ha hb hc
    have yes := joint _ good (majorityFirstSecond _ _ _ _ aL bL) (majorityFirstThird _ _ _ _ aR cR)
    have absent := majoritySecondThird (a r.1) _ _ _ mb mc
    exact ((opposite ..).mp absent) yes
  · rintro (left | right) a sat hl hr
    · exact left a sat hl
    · exact right a sat hr

theorem catalogue_names {p : Pattern} {q : Pins} (used : q ∈ catalogue p) :
    q.1 ∈ literals p ∧ q.2 ∈ literals p := by
  obtain ⟨l,left,listed⟩ := List.mem_flatMap.mp used
  obtain ⟨r,right,rfl⟩ := List.mem_map.mp listed
  exact ⟨left,(List.mem_filter.mp right).1⟩

theorem combined_iff {p : Pattern} {o : Oracle} {q : Pins} {v : Nat} (used : q ∈ catalogue p) :
    v ∈ combined (book p o) q ↔ v ∈ under p o q.1 ∨ v ∈ under p o q.2 := by
  obtain ⟨l,r⟩ := catalogue_names used
  simp [combined,book,GuardImplicationTable.read_records,l,r,List.map_map,Function.comp_def]

theorem forced_names_exact {p : Pattern} {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2)
    {q : Pins} (used : q ∈ catalogue p)
    (compatible : ∃ a, f.eval a = true ∧ a q.1.1 = q.1.2 ∧ a q.2.1 = q.2.2) (v : Nat) :
    v ∈ combined (book p (build f)) q ↔ v ∈ (erase p).1 ∧
      ∀ a, f.eval a = true → a q.1.1 = q.1.2 → a q.2.1 = q.2.2 → a v = false := by
  rw [combined_iff used,forced_by_either width compatible (v,false)]
  simp only [under,List.mem_filter]
  tauto

theorem trial_sound {p : Pattern} {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) {q : Pins}
    (used : q ∈ catalogue p) (bad : trialPair p (build f) (book p (build f)) q = true) {z d : Nat → Bool}
    (sat : f.eval z = true) (fits : ResidualSigns p z d) : denies z q.1 ∨ denies z q.2 := by
  by_contra oops
  simp only [denies,not_or,not_not] at oops
  have together : ∃ a, f.eval a = true ∧ a q.1.1 = q.1.2 ∧ a q.2.1 = q.2.2 :=
    ⟨z,sat,oops.1,oops.2⟩
  have sub : combined (book p (build f)) q ⊆ outside p z := by
    intro v hv
    obtain ⟨live,h⟩ := (forced_names_exact width used together v).mp hv
    exact List.mem_filter.mpr ⟨live,by simp [h z sat oops.1 oops.2]⟩
  have wrong := (Bool.and_eq_true_iff.mp bad).2
  exact (clashes_exact ..).mp (clashes_mono sub wrong) ⟨d,(outside_exact ..).mpr fits⟩

theorem denial_exact (q : Pins) (z : Nat → Bool) :
    (denial q).eval z = true ↔ denies z q.1 ∨ denies z q.2 := by
  simp only [denial,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true_iff,
    Cslib.Logic.PL.Literal.eval,beq_iff_eq,negate_value,denies]

theorem premise_exact (p : Pattern) (known : Catalogue) (z : Nat → Bool) :
    (premise p known).eval z = true ↔ (frame p).eval z = true ∧
      ∀ q ∈ known,denies z q.1 ∨ denies z q.2 := by
  constructor
  · intro sat
    have all := (CNF.eval_eq_true_iff ..).mp sat
    exact ⟨(CNF.eval_eq_true_iff ..).mpr fun c hs => all c (List.mem_append_left _ hs),
      fun q used => (denial_exact ..).mp (all _ (List.mem_append_right _ (List.mem_map_of_mem used)))⟩
  · rintro ⟨fit,denialProof⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rcases List.mem_append.mp used with prior | found
    · exact (CNF.eval_eq_true_iff ..).mp fit c prior
    · obtain ⟨q,listed,rfl⟩ := List.mem_map.mp found
      exact (denial_exact ..).mpr (denialProof q listed)

theorem premise_width (p : Pattern) (known : Catalogue) :
    ∀ r ∈ premise p known,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with old | new
  · exact frame_width p r old
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp new
    exact Nat.le_refl 2

theorem pass_sound {p : Pattern} {known : Catalogue} {z d : Nat → Bool}
    (sat : (premise p known).eval z = true) (fits : ResidualSigns p z d) :
    (premise p (pass p known)).eval z = true := by
  obtain ⟨original,prior⟩ := (premise_exact ..).mp sat
  rw [pass]
  split
  · exact sat
  · dsimp only
    split
    · rename_i clash
      exact (dead_sound (premise_width p known) sat fits clash).elim
    · apply (premise_exact ..).mpr
      refine ⟨original,fun q used => ?_⟩
      obtain ⟨listed,retained⟩ := List.mem_filter.mp used
      rcases Bool.or_eq_true_iff.mp retained with old | new
      · exact prior q (List.contains_iff_mem.mp old)
      · exact trial_sound (premise_width p known) listed new sat fits

theorem run_sound {p : Pattern} {z d : Nat → Bool} (sat : (frame p).eval z = true)
    (fits : ResidualSigns p z d) (n : Nat) : (premise p (run p n)).eval z = true := by
  induction n with
  | zero => exact (premise_exact ..).mpr ⟨sat,by simp [run]⟩
  | succ k ih => rw [run,Function.iterate_succ_apply']; exact pass_sound ih fits

theorem pass_sublist (p : Pattern) (s : Catalogue) : (pass p s).Sublist (catalogue p) := by
  unfold pass
  split
  · rename_i yes
    rw [beq_iff_eq.mp yes]
  · dsimp only
    split
    · exact List.Sublist.refl _
    · exact List.filter_sublist

theorem pass_grows {p : Pattern} {s : Catalogue} (sub : s.Sublist (catalogue p)) : s.Sublist (pass p s) := by
  unfold pass
  split
  · exact List.Sublist.refl _
  · dsimp only
    split
    · exact sub
    · apply List.sublist_filter_iff.mpr
      exact ⟨s,sub,(List.filter_eq_self.mpr fun q used =>
        Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used))).symm⟩

private theorem fixed_after (p : Pattern) (n : Nat) (s : Catalogue) (sub : s.Sublist (catalogue p))
    (budget : (catalogue p).length ≤ s.length + n) : pass p ((pass p)^[n] s) = (pass p)^[n] s := by
  induction n generalizing s with
  | zero =>
    change pass p s = s
    have bound := (pass_sublist p s).length_le
    exact ((pass_grows sub).eq_of_length_le (by omega)).symm
  | succ n ih =>
    by_cases stable : pass p s = s
    · rwa [Function.iterate_fixed stable]
    · have progress : s.length < (pass p s).length :=
        Nat.lt_of_not_ge fun h => stable ((pass_grows sub).eq_of_length_le h).symm
      rw [Function.iterate_succ_apply]
      exact ih _ (pass_sublist ..) (by omega)

theorem close_fixed (p : Pattern) : pass p (close p) = close p :=
  fixed_after p (catalogue p).length [] (List.nil_sublist _) (by simp)

private theorem advance_projects (p : Pattern) (s : State) (ready : s.1 = true → pass p s.2 = s.2) :
    (advance p s).2 = pass p s.2 := by
  by_cases done : s.1 = true
  · simpa [advance,done] using (ready done).symm
  · simp [advance,done]

private theorem advance_stable (p : Pattern) (s : State) (ready : s.1 = true → pass p s.2 = s.2) :
    (advance p s).1 = true → pass p (advance p s).2 = (advance p s).2 := by
  by_cases done : s.1 = true
  · simpa [advance,done] using ready done
  · simp [advance,done]
    exact fun eq => congrArg (pass p) eq

theorem execute_eq (p : Pattern) : execute p = close p := by
  have same (i : Nat) :
      let s := (advance p)^[i] (false,[])
      s.2 = run p i ∧ (s.1 = true → pass p s.2 = s.2) := by
    induction i with
    | zero => simp [run]
    | succ i ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply',run,Function.iterate_succ_apply']
      exact ⟨(advance_projects _ _ ih.2).trans (congrArg (pass p) ih.1),advance_stable _ _ ih.2⟩
  exact (same (catalogue p).length).1

theorem finish_exact {p : Pattern} {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) {b : Bool}
    (got : Feedback.finish p f = some b) : b = true ↔ ∃ z d : Nat → Bool, f.eval z = true ∧ ResidualSigns p z d := by
  rw [Feedback.finish] at got
  split at got
  · rename_i bad
    obtain rfl := Option.some.inj got
    exact iff_of_false (by decide) (by rintro ⟨z,d,sat,fits⟩; exact dead_sound width sat fits bad)
  · rename_i safe
    split at got
    · rename_i solved
      obtain rfl := Option.some.inj got
      have noConflict : (build f).1 ≠ true := fun h => safe (Bool.or_eq_true_iff.mpr (.inl h))
      have sat : f.Satisfiable := Classical.byContradiction fun bad =>
        noConflict ((GuardImplicationTable.conflict_exact width).mpr bad)
      obtain ⟨d,holds⟩ := (XORSAT.solve_eq_true_iff _).mp solved
      exact ⟨fun _ => ⟨_,d,TwoSAT.eval_assignment_of_satisfiable width sat,(outside_exact ..).mp holds⟩,fun _ => rfl⟩
    · contradiction

theorem attempt_exact {g : Graph} {v : Nat} {b : Bool} (live : v ∈ g.1)
    (got : attempt (g,v) = some b) : b = true ↔ Colourable g 3 := by
  let p := inspect (g,v)
  change (if shape p then Feedback.finish p (premise p (execute p)) else none) = some b at got
  rw [execute_eq] at got
  split at got
  · rename_i good
    refine (finish_exact (premise_width p (close p)) got).trans ⟨?_,?_⟩
    · rintro ⟨z,d,sat,fits⟩
      exact (boundary_exact live good).mpr ⟨z,d,((premise_exact ..).mp sat).1,fits⟩
    · intro colour
      obtain ⟨z,d,sat,fits⟩ := (boundary_exact live good).mp colour
      exact ⟨z,d,run_sound sat fits (catalogue p).length,fits⟩
  · contradiction

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,step⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live step

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback.Pair
