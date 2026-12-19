import ResidualTwoTerminalSearch
import ResidualPhaseEnvelopes

/-! A two-name interface can summarize an arbitrarily large binary interior. -/
namespace CanonicalResidual.BinaryInterface

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names Ends Region Allowed Closed bits bits_complete localRows outsideRows
  mem_local mem_outside specification forbidden)

def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 2 := by
  simp [widthCheck,List.all_eq_true]

def reject (f : CNF Nat) : Bool := !TwoSAT.solve f

def binaryPhases (f : CNF Nat) (q : Region) : Bool :=
  bits.all fun p => widthCheck (specification f q.1 q.2 p.1 p.2)

def strip (e : Ends) (r : Clause Nat) : Clause Nat :=
  r.filter (fun l => decide (l.1 ≠ e.2) && decide (l.1 ≠ e.1))

private theorem erase_eq_strip {r : Clause Nat} {v : Nat} {b : Bool} (kept : (v,b) ∉ r) :
    r.filter (fun l => decide (l ≠ (v,!b))) = r.filter (fun l => decide (l.1 ≠ v)) := by
  apply List.filter_congr
  rintro ⟨w,s⟩ listed
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  by_cases eq : w = v
  · subst w
    have different : s ≠ b := fun h => kept (h ▸ listed)
    cases s <;> cases b <;> simp_all
  · simp [eq]

private theorem specification_rows {f : CNF Nat} {q : Region} {a b : Bool} {r : Clause Nat}
    (listed : r ∈ specification f q.1 q.2 a b) :
    ∃ original ∈ localRows f q.2, r = strip q.1 original := by
  obtain ⟨left,hl,keepRight,rfl⟩ := CNF.mem_restrict.mp listed
  obtain ⟨orig,ho,keepLeft,rfl⟩ := CNF.mem_restrict.mp hl
  refine ⟨orig,ho,?_⟩
  rw [erase_eq_strip keepRight,erase_eq_strip keepLeft,List.filter_filter]
  rfl

theorem binaryPhases_of_strip {f : CNF Nat} {q : Region}
    (short : ∀ r ∈ localRows f q.2, (strip q.1 r).length ≤ 2) : binaryPhases f q = true := by
  apply List.all_eq_true.mpr
  intro p _
  apply (widthCheck_iff _).mpr
  intro r hr
  obtain ⟨orig,ho,rfl⟩ := specification_rows hr
  exact short orig ho

theorem binaryPhases_iff_strip {f : CNF Nat} {q : Region}
    (clean : ∀ r ∈ localRows f q.2, ∀ v, ¬ ((v,true) ∈ r ∧ (v,false) ∈ r)) :
    binaryPhases f q = true ↔ ∀ r ∈ localRows f q.2, (strip q.1 r).length ≤ 2 := by
  refine ⟨?_,binaryPhases_of_strip⟩
  intro binary r hr
  let falsifies (v : Nat) : Bool := if (v,true) ∈ r then false else true
  have no (v : Nat) : (v,falsifies v) ∉ r := by
    unfold falsifies
    split
    · rename_i pos
      exact fun neg => clean r hr v ⟨pos,neg⟩
    · assumption
  let a := falsifies q.1.1
  let b := falsifies q.1.2
  let old := r.filter (fun l => decide (l ≠ (q.1.1,!a)))
  have first : old ∈ (localRows f q.2).restrict q.1.1 a :=
    CNF.mem_restrict.mpr ⟨r,hr,no _,rfl⟩
  have keepRight : (q.1.2,b) ∉ old := fun h => no _ (List.mem_filter.mp h).1
  have both : old.filter (fun l => decide (l ≠ (q.1.2,!b))) ∈ specification f q.1 q.2 a b :=
    CNF.mem_restrict.mpr ⟨old,first,keepRight,rfl⟩
  have same : old.filter (fun l => decide (l ≠ (q.1.2,!b))) = strip q.1 r := by
    rw [erase_eq_strip keepRight]
    change (r.filter (fun l => decide (l ≠ (q.1.1,!a)))).filter _ = _
    rw [erase_eq_strip (no q.1.1),List.filter_filter]
    rfl
  have check : widthCheck (specification f q.1 q.2 a b) = true :=
    List.all_eq_true.mp binary _ (bits_complete a b)
  exact (widthCheck_iff _).mp check _ (same ▸ both)

def summarize (f : CNF Nat) (q : Region) : CNF Nat :=
  TwoTerminal.summarizeWith reject f q.1 q.2

theorem summarize_length (f : CNF Nat) (q : Region) : (summarize f q).length ≤ 4 := by
  simpa only [summarize,TwoTerminal.summarizeWith,List.length_map,show bits.length = 4 from rfl] using
    (List.length_filter_le (l := bits) (fun p => reject (specification f q.1 q.2 p.1 p.2)))

theorem summary_row {f : CNF Nat} {q : Region} {r : Clause Nat} (hr : r ∈ summarize f q) :
    ∃ p, r = forbidden q.1 p := by
  obtain ⟨p,_,same⟩ := List.mem_map.mp hr
  exact ⟨p,same.symm⟩

def replace (f : CNF Nat) (q : Region) : CNF Nat := outsideRows f q.2 ++ summarize f q

theorem summarize_exact {f : CNF Nat} {q : Region} {k : Nat}
    (layout : Allowed f k q.1 q.2) (binary : binaryPhases f q = true) (a : Nat → Bool) :
    (summarize f q).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ (localRows f q.2).eval b = true := by
  let s := specification f q.1 q.2 (a q.1.1) (a q.1.2)
  have check : widthCheck s = true := List.all_eq_true.mp binary _ (bits_complete _ _)
  have sat : reject s = false ↔ s.Satisfiable := by
    have flip : reject s = false ↔ TwoSAT.solve s = true := by
      unfold reject
      cases TwoSAT.solve s <;> decide
    exact flip.trans (PhaseEnvelopes.twoSAT_correct ((widthCheck_iff s).mp check))
  exact (TwoTerminal.summarizeWith_eval reject f q.1 q.2 a).trans (sat.trans
    (TwoTerminal.specification_extends layout.1 layout.2.1 layout.2.2.1 layout.2.2.2.2.2.2 a))

theorem replace_exact {f : CNF Nat} {q : Region} {k : Nat}
    (layout : Allowed f k q.1 q.2) (binary : binaryPhases f q = true) (a : Nat → Bool) :
    (replace f q).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ f.eval b = true :=
  TwoTerminal.combine_exact a (summarize_exact layout binary a)

theorem replace_sat {f : CNF Nat} {q : Region} {k : Nat}
    (layout : Allowed f k q.1 q.2) (binary : binaryPhases f q = true) :
    (replace f q).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,_,source⟩ := (replace_exact layout binary a).mp good
    exact ⟨b,source⟩
  · rintro ⟨a,good⟩
    exact ⟨a,(replace_exact layout binary a).mpr ⟨a,fun _ _ => rfl,good⟩⟩

theorem replace_rows {f : CNF Nat} {q : Region} {r : Clause Nat} (hr : r ∈ replace f q) :
    r ∈ f ∨ r.length ≤ 2 := by
  rcases List.mem_append.mp hr with old | new
  · exact Or.inl (mem_outside.mp old).1
  · obtain ⟨p,rfl⟩ := summary_row new
    exact Or.inr (Nat.le_refl 2)

theorem replace_vars {f : CNF Nat} {q : Region} {k : Nat} (layout : Allowed f k q.1 q.2)
    (first : q.1.1 ∈ f.vars) (second : q.1.2 ∈ f.vars) :
    ∀ v ∈ (replace f q).vars, v ∈ f.vars ∧ v ∉ q.2 := by
  intro v hv
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp hr with old | new
  · exact ⟨CNF.mem_vars.mpr ⟨r,(mem_outside.mp old).1,b,lit⟩,
      (mem_outside.mp old).2 (v,b) lit⟩
  · obtain ⟨p,rfl⟩ := summary_row new
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨first,layout.2.1⟩
    · exact ⟨second,layout.2.2.1⟩

theorem replace_count {f : CNF Nat} {q : Region}
    (cost : (summarize f q).length ≤ (localRows f q.2).length) :
    (replace f q).length ≤ f.length := by
  have partition : f.length = (localRows f q.2).length + (outsideRows f q.2).length := by
    simpa [localRows,outsideRows,List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP (l := f) (TwoTerminal.touches q.2)
  simp only [replace,List.length_append]
  omega

def accepts (f : CNF Nat) (q : Region) : Bool :=
  if TwoTerminal.checkLayout true f q && binaryPhases f q then
    decide ((summarize f q).length ≤ (localRows f q.2).length)
  else false

theorem accepts_iff (f : CNF Nat) (q : Region) :
    accepts f q = true ↔ Allowed f q.2.length q.1 q.2 ∧ binaryPhases f q = true ∧
      (summarize f q).length ≤ (localRows f q.2).length := by
  simp [accepts,Bool.and_eq_true,TwoTerminal.checkLayout_iff,and_assoc]

def candidates (f : CNF Nat) : List Region :=
  TwoTerminal.candidates f.distinctVars.length f

theorem candidates_length (f : CNF Nat) : (candidates f).length = f.numVars ^ 3 :=
  TwoTerminal.candidates_length _ f

def locate (f : CNF Nat) : Option Region :=
  let propose := TwoTerminal.propose f.distinctVars.length f
  ((TwoTerminal.seeds f.distinctVars).find? (fun p => accepts f (propose p))).map propose

theorem locate_eq (f : CNF Nat) : locate f = (candidates f).find? (accepts f) := by
  unfold locate candidates TwoTerminal.candidates
  rw [List.find?_map]
  rfl

theorem locate_spec {f : CNF Nat} {q : Region} (h : locate f = some q) :
    accepts f q = true ∧ q.1.1 ∈ f.vars ∧ q.1.2 ∈ f.vars := by
  have picked : (candidates f).find? (accepts f) = some q := (locate_eq f).symm.trans h
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some picked)
  subst q
  have used := TwoTerminal.mem_seeds.mp hs
  exact ⟨List.find?_some (p := accepts f) picked,CNF.mem_distinctVars.mp used.1,
    CNF.mem_distinctVars.mp used.2.1⟩

theorem locate_complete {f : CNF Nat} {p : TwoTerminal.Seed}
    (left : p.1.1 ∈ f.distinctVars) (right : p.1.2 ∈ f.distinctVars)
    (seed : p.2 ∈ f.distinctVars)
    (valid : accepts f (TwoTerminal.propose f.distinctVars.length f p) = true) :
    ∃ q, locate f = some q := by
  have listed : TwoTerminal.propose f.distinctVars.length f p ∈ candidates f :=
    List.mem_map.mpr ⟨p,TwoTerminal.mem_seeds.mpr ⟨left,right,seed⟩,rfl⟩
  cases found : locate f with
  | none => exact ((List.find?_eq_none.mp ((locate_eq f).symm.trans found) _ listed) valid).elim
  | some q => exact ⟨q,rfl⟩

def step (f : CNF Nat) : CNF Nat := (locate f).elim f (replace f)

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases found : locate f with
  | none => simp [step,found]
  | some q =>
    obtain ⟨layout,binary,_⟩ := (accepts_iff f q).mp (locate_spec found).1
    simpa [step,found] using replace_sat layout binary

theorem step_progress {f : CNF Nat} {q : Region} (found : locate f = some q) :
    (step f).vars.toFinset ⊂ f.vars.toFinset ∧ (step f).length ≤ f.length := by
  obtain ⟨yes,left,right⟩ := locate_spec found
  obtain ⟨layout,_,cost⟩ := (accepts_iff f q).mp yes
  have sub := replace_vars layout left right
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ layout.2.2.2.1
  have absent : v ∉ (replace f q).vars.toFinset :=
    fun h => (sub v (List.mem_toFinset.mp h)).2 hv
  have present : v ∈ f.vars.toFinset :=
    List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (layout.2.2.2.2.1 hv))
  simpa [step,found] using And.intro
    (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun w hw => List.mem_toFinset.mpr (sub w (List.mem_toFinset.mp hw)).1,
        fun eq => absent (eq.symm ▸ present)⟩) (replace_count cost)

end CanonicalResidual.BinaryInterface

#print axioms CanonicalResidual.BinaryInterface.replace_exact
#print axioms CanonicalResidual.BinaryInterface.binaryPhases_iff_strip
#print axioms CanonicalResidual.BinaryInterface.locate_complete
#print axioms CanonicalResidual.BinaryInterface.step_progress
