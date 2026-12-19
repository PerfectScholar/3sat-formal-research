import ResidualPhaseHullRegionNative
import ResidualConsequenceClosureNative

/-! Binary summaries for three boundary variables, conditioned on the binary exterior. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows outsideRows)

abbrev Border := Nat × Nat × Nat
abbrev Phase := Bool × Bool × Bool
abbrev Region := Border × List Nat
abbrev Answers := List (Phase × Option Bool)

def names (border : Border) : List Nat := [border.1,border.2.1,border.2.2]

def Distinct (border : Border) : Prop :=
  border.1 ≠ border.2.1 ∧ border.1 ≠ border.2.2 ∧ border.2.1 ≠ border.2.2

def phaseOf (border : Border) (a : Nat → Bool) : Phase :=
  (a border.1,a border.2.1,a border.2.2)

def phases : List Phase :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem mem_phases (s : Phase) : s ∈ phases := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

def values (border : Border) (s : Phase) : Clause Nat :=
  [(border.1,s.1),(border.2.1,s.2.1),(border.2.2,s.2.2)]

def evalPhase (border : Border) (s : Phase) (r : Clause Nat) : Bool :=
  r.any (values border s).contains

def evalTable (border : Border) (s : Phase) (g : CNF Nat) : Bool :=
  g.all (evalPhase border s)

def WidthTwo (border : Border) (g : CNF Nat) : Prop :=
  ∀ r ∈ g, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ names border

private theorem mem_values {border : Border} {a : Nat → Bool} {l : Literal Nat}
    (scope : l.1 ∈ names border) : l ∈ values border (phaseOf border a) ↔ a l.1 = l.2 := by
  rcases l with ⟨v,b⟩
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at scope
  simp only [values,phaseOf,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩) <;> exact h.symm
  · intro eq
    rcases scope with h | h | h
    · subst v; exact Or.inl ⟨rfl,eq.symm⟩
    · subst v; exact Or.inr (Or.inl ⟨rfl,eq.symm⟩)
    · subst v; exact Or.inr (Or.inr ⟨rfl,eq.symm⟩)

theorem evalTable_scope_eq {border : Border} {g : CNF Nat}
    (fits : ∀ r ∈ g, ∀ l ∈ r, l.1 ∈ names border) (a : Nat → Bool) :
    evalTable border (phaseOf border a) g = g.eval a := by
  rw [Bool.eq_iff_iff,evalTable,List.all_eq_true,CNF.eval_eq_true_iff]
  apply forall₂_congr
  intro r hr
  simp only [evalPhase,List.any_eq_true,List.contains_iff_mem,Clause.eval_eq_true_iff]
  exact exists_congr (fun l => and_congr_right (fun hl => mem_values (fits r hr l hl)))

theorem evalTable_eq {border : Border} {g : CNF Nat} (fits : WidthTwo border g) (a : Nat → Bool) :
    evalTable border (phaseOf border a) g = g.eval a :=
  evalTable_scope_eq (fun r hr => (fits r hr).2) a

def alphabet (border : Border) : List (Literal Nat) := ConsequenceClosure.signedNames (names border)

theorem mem_candidates {border : Border} {r : Clause Nat} :
    r ∈ ConsequenceClosure.shortWords (alphabet border) 2 ↔
      r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ names border := by
  rw [ConsequenceClosure.mem_shortWords]
  apply and_congr_right
  intro _
  constructor <;> intro h <;> rintro ⟨v,b⟩ hl
  · exact ConsequenceClosure.signedNames_mem.mp (h hl)
  · exact ConsequenceClosure.signedNames_mem.mpr (h (v,b) hl)

theorem candidate_count (border : Border) : (ConsequenceClosure.shortWords (alphabet border) 2).length = 43 := rfl

def yesPhases (answers : Answers) : List Phase :=
  ((answers.filter fun e => e.2 == some true).map Prod.fst)

def noPhases (answers : Answers) : List Phase :=
  ((answers.filter fun e => e.2 == some false).map Prod.fst)

theorem mem_yes {answers : Answers} {s : Phase} : s ∈ yesPhases answers ↔ (s,some true) ∈ answers := by
  constructor
  · intro h
    obtain ⟨⟨t,b⟩,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,he⟩ := List.mem_filter.mp ht
    have eq : b = some true := by simpa using he
    subst b
    exact hm
  · intro h
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨h,by simp⟩)

theorem mem_no {answers : Answers} {s : Phase} : s ∈ noPhases answers ↔ (s,some false) ∈ answers := by
  constructor
  · intro h
    obtain ⟨⟨t,b⟩,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,he⟩ := List.mem_filter.mp ht
    have eq : b = some false := by simpa using he
    subst b
    exact hm
  · intro h
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨h,by simp⟩)

def hull (border : Border) (positive : List Phase) : CNF Nat :=
  (ConsequenceClosure.shortWords (alphabet border) 2).filter fun r =>
    positive.all fun s => evalPhase border s r

theorem hull_width (border : Border) (positive : List Phase) : WidthTwo border (hull border positive) :=
  fun _ hr => mem_candidates.mp (List.mem_filter.mp hr).1

theorem hull_keeps {border : Border} {positive : List Phase} {s : Phase} (hs : s ∈ positive) :
    evalTable border s (hull border positive) = true :=
  List.all_eq_true.mpr fun _ hr => List.all_eq_true.mp (List.mem_filter.mp hr).2 _ hs

theorem hull_dominates {border : Border} {positive : List Phase} {g : CNF Nat} {s : Phase}
    (width : WidthTwo border g) (keeps : ∀ p ∈ positive, evalTable border p g = true)
    (pass : evalTable border s (hull border positive) = true) : evalTable border s g = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have member : r ∈ hull border positive := List.mem_filter.mpr ⟨mem_candidates.mpr (width r hr),
    List.all_eq_true.mpr (fun p hp => List.all_eq_true.mp (keeps p hp) r hr)⟩
  exact List.all_eq_true.mp pass r member

def Ready (answers : Answers) : Prop := ∀ item ∈ answers, item.2.isSome = true

def Represents (border : Border) (answers : Answers) (g : CNF Nat) : Prop :=
  ∀ s b, (s,some b) ∈ answers → evalTable border s g = b

def read (border : Border) (answers : Answers) : Option (CNF Nat) :=
  if answers.all (fun item => item.2.isSome) then
    let g := hull border (yesPhases answers)
    if (noPhases answers).all (fun s => !evalTable border s g) then some g else none
  else none

theorem read_sound {border : Border} {answers : Answers} {g : CNF Nat}
    (hit : read border answers = some g) : Ready answers ∧ WidthTwo border g ∧ Represents border answers g := by
  unfold read at hit
  split at hit
  · rename_i ready
    dsimp only at hit
    split at hit
    · rename_i excludes
      replace hit := Option.some.inj hit
      subst g
      refine ⟨List.all_eq_true.mp ready,hull_width border (yesPhases answers),?_⟩
      intro s b hs
      cases b
      · simpa using List.all_eq_true.mp excludes s (mem_no.mpr hs)
      · exact hull_keeps (mem_yes.mpr hs)
    · contradiction
  · contradiction

theorem read_complete {border : Border} {answers : Answers} (ready : Ready answers) {g : CNF Nat}
    (width : WidthTwo border g) (rep : Represents border answers g) :
    read border answers = some (hull border (yesPhases answers)) := by
  have excludes : (noPhases answers).all (fun s => !evalTable border s (hull border (yesPhases answers))) := by
    apply List.all_eq_true.mpr
    intro s hs
    cases hs' : evalTable border s (hull border (yesPhases answers))
    · rfl
    · have passes := hull_dominates width (fun p hp => rep p true (mem_yes.mp hp)) hs'
      rw [rep s false (mem_no.mp hs)] at passes
      contradiction
  simp [read,List.all_eq_true.mpr ready,excludes]

theorem read_iff {border : Border} {answers : Answers} :
    (read border answers).isSome = true ↔
      Ready answers ∧ ∃ g, WidthTwo border g ∧ Represents border answers g := by
  constructor
  · cases h : read border answers with
    | none => simp
    | some g =>
      intro _
      exact ⟨(read_sound h).1,g,(read_sound h).2⟩
  · rintro ⟨ready,g,width,rep⟩
    rw [read_complete ready width rep]
    rfl

def pin (f : CNF Nat) (border : Border) (s : Phase) : CNF Nat :=
  ((f.restrict border.1 s.1).restrict border.2.1 s.2.1).restrict border.2.2 s.2.2

def patch (border : Border) (a : Nat → Bool) (s : Phase) : Nat → Bool :=
  Function.update (Function.update (Function.update a border.2.2 s.2.2) border.2.1 s.2.1) border.1 s.1

theorem pin_eval (f : CNF Nat) (border : Border) (s : Phase) (a : Nat → Bool) :
    (pin f border s).eval a = f.eval (patch border a s) := by
  rw [pin,CNF.eval_restrict,CNF.eval_restrict,CNF.eval_restrict,patch]

theorem patch_self (border : Border) (a : Nat → Bool) : patch border a (phaseOf border a) = a := by
  rw [patch,phaseOf,Function.update_eq_self,Function.update_eq_self,Function.update_eq_self]

theorem phase_patch {border : Border} (distinct : Distinct border) (s : Phase) (a : Nat → Bool) :
    phaseOf border (patch border a s) = s := by
  rcases distinct with ⟨xy,xz,yz⟩
  simp [phaseOf,patch,Function.update_of_ne xy.symm,Function.update_of_ne xz.symm,
    Function.update_of_ne yz.symm]

theorem pin_sat {f : CNF Nat} {border : Border} {s : Phase} (distinct : Distinct border) :
    (pin f border s).Satisfiable ↔ ∃ a, f.eval a = true ∧ phaseOf border a = s := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨patch border a s,(pin_eval ..).symm.trans model,phase_patch distinct s a⟩
  · rintro ⟨a,model,rfl⟩
    exact ⟨a,by rwa [pin_eval,patch_self]⟩

private theorem restrict_width {f : CNF Nat} {v : Nat} {b : Bool}
    (wide : ∀ r ∈ f, r.length ≤ 2) : ∀ r ∈ f.restrict v b, r.length ≤ 2 := by
  intro r hr
  obtain ⟨original,present,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (List.length_filter_le ..).trans (wide original present)

def core (f : CNF Nat) (q : Region) : CNF Nat := HornHull.binaryPart (outsideRows f q.2)

theorem core_width (f : CNF Nat) (q : Region) : ∀ r ∈ core f q, r.length ≤ 2 :=
  fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2

def live (f : CNF Nat) (q : Region) (s : Phase) : Bool := TwoSAT.solve (pin (core f q) q.1 s)

theorem live_iff {f : CNF Nat} {q : Region} {s : Phase} (distinct : Distinct q.1) :
    live f q s = true ↔ ∃ a, (core f q).eval a = true ∧ phaseOf q.1 a = s := by
  have width : ∀ r ∈ pin (core f q) q.1 s, r.length ≤ 2 :=
    restrict_width (restrict_width (restrict_width (core_width f q)))
  rw [live,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width,pin_sat distinct]

def phaseAnswers (f : CNF Nat) (q : Region) : Answers :=
  (phases.filter (live f q)).map fun s => (s,HullSplit.solve (pin (localRows f q.2) q.1 s))

theorem answer_count (f : CNF Nat) (q : Region) : (phaseAnswers f q).length ≤ 8 := by
  rw [phaseAnswers,List.length_map]
  exact (List.length_filter_le ..).trans (by decide)

theorem mem_phaseAnswers {f : CNF Nat} {q : Region} {s : Phase} {b : Option Bool} :
    (s,b) ∈ phaseAnswers f q ↔ live f q s = true ∧ HullSplit.solve (pin (localRows f q.2) q.1 s) = b := by
  simp only [phaseAnswers,List.mem_map,List.mem_filter,mem_phases,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨t,ht,rfl,answer⟩
    exact ⟨ht,answer⟩
  · rintro ⟨hs,answer⟩
    exact ⟨s,hs,rfl,answer⟩

def summarize (f : CNF Nat) (q : Region) : Option (CNF Nat) := read q.1 (phaseAnswers f q)

theorem summarize_rows {f : CNF Nat} {q : Region} {g : CNF Nat} (hit : summarize f q = some g) :
    g.length ≤ 43 := by
  have ready := read_sound hit
  have expected := read_complete ready.1 ready.2.1 ready.2.2
  have eq := Option.some.inj (hit.symm.trans expected)
  rw [eq,hull,← candidate_count q.1]
  exact List.length_filter_le ..

def Closed (f : CNF Nat) (q : Region) : Prop :=
  Distinct q.1 ∧ (∀ v ∈ names q.1, v ∉ q.2) ∧
    ∀ r ∈ localRows f q.2, ∀ l ∈ r, l.1 ∈ q.2 ∨ l.1 ∈ names q.1

private theorem local_agreement {f : CNF Nat} {a b : Nat → Bool}
    (agree : ∀ r ∈ f, ∀ l ∈ r, a l.1 = b l.1) : f.eval a = f.eval b := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  apply forall₂_congr
  intro r hr
  simp only [Clause.eval_eq_true_iff]
  exact exists_congr (fun l => and_congr_right (fun hl => by rw [agree r hr l hl]))

private theorem same_boundary {border : Border} {a b : Nat → Bool}
    (h : phaseOf border a = phaseOf border b) {v : Nat} (hv : v ∈ names border) : a v = b v := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact congrArg Prod.fst h
  · exact congrArg (fun s : Phase => s.2.1) h
  · exact congrArg (fun s : Phase => s.2.2) h

theorem local_extends {f : CNF Nat} {q : Region} (closed : Closed f q) (a : Nat → Bool) :
    (pin (localRows f q.2) q.1 (phaseOf q.1 a)).Satisfiable ↔
      ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ (localRows f q.2).eval b = true := by
  rw [pin_sat closed.1]
  constructor
  · rintro ⟨w,model,same⟩
    let b (v : Nat) := if v ∈ q.2 then w v else a v
    refine ⟨b,fun v hv => by simp [b,hv],(local_agreement ?_).trans model⟩
    intro r hr l hl
    rcases closed.2.2 r hr l hl with within | onBorder
    · simp [b,within]
    · simp [b,closed.2.1 _ onBorder,same_boundary same onBorder]
  · rintro ⟨b,fix,model⟩
    refine ⟨b,model,?_⟩
    exact Prod.ext (fix _ (closed.2.1 _ (by simp [names])))
      (Prod.ext (fix _ (closed.2.1 _ (by simp [names]))) (fix _ (closed.2.1 _ (by simp [names]))))

theorem core_model {f : CNF Nat} {q : Region} {a : Nat → Bool}
    (outside : (outsideRows f q.2).eval a = true) : (core f q).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp outside r (List.mem_filter.mp hr).1

theorem summarize_model {f : CNF Nat} {q : Region} {g : CNF Nat}
    (hit : summarize f q = some g) (closed : Closed f q) (a : Nat → Bool)
    (outside : (core f q).eval a = true) :
    g.eval a = true ↔ (pin (localRows f q.2) q.1 (phaseOf q.1 a)).Satisfiable := by
  have all := read_sound hit
  have yes := (live_iff closed.1).mpr ⟨a,outside,rfl⟩
  cases h : HullSplit.solve (pin (localRows f q.2) q.1 (phaseOf q.1 a)) with
  | none =>
    have impossible := all.1 (phaseOf q.1 a,none) (mem_phaseAnswers.mpr ⟨yes,h⟩)
    contradiction
  | some b =>
    have rep := all.2.2 _ b (mem_phaseAnswers.mpr ⟨yes,h⟩)
    rw [evalTable_eq all.2.1 a] at rep
    rw [rep,HullSplit.solve_exact h]

private theorem outside_agreement {f : CNF Nat} {inside : List Nat} {a b : Nat → Bool}
    (fix : ∀ v ∉ inside, b v = a v) : (outsideRows f inside).eval b = (outsideRows f inside).eval a :=
  local_agreement (fun _ hr l hl => fix _ ((TwoTerminal.mem_outside.mp hr).2 l hl))

private theorem extend_formula {f : CNF Nat} {inside : List Nat} {a : Nat → Bool}
    (outside : (outsideRows f inside).eval a = true) :
    (∃ b : Nat → Bool, (∀ v ∉ inside, b v = a v) ∧ (localRows f inside).eval b = true) ↔
      ∃ b : Nat → Bool, (∀ v ∉ inside, b v = a v) ∧ f.eval b = true := by
  constructor
  · rintro ⟨b,fix,loc⟩
    refine ⟨b,fix,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    cases h : TwoTerminal.touches inside r
    · have yes := (outside_agreement (f := f) fix).trans outside
      exact (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mpr ⟨hr,by simp [h]⟩)
    · exact (CNF.eval_eq_true_iff ..).mp loc r (List.mem_filter.mpr ⟨hr,h⟩)
  · rintro ⟨b,fix,model⟩
    exact ⟨b,fix,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (TwoTerminal.mem_local.mp hr).1⟩

theorem summary_replacement {f : CNF Nat} {q : Region} {g : CNF Nat}
    (closed : Closed f q) (hit : summarize f q = some g) (a : Nat → Bool) :
    (outsideRows f q.2 ++ g : CNF Nat).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ f.eval b = true := by
  by_cases outside : (outsideRows f q.2).eval a = true
  · rw [CNF.eval_append,Bool.and_eq_true,and_iff_right outside]
    exact (summarize_model hit closed a (core_model outside)).trans
      ((local_extends closed a).trans (extend_formula outside))
  · constructor
    · intro model
      rw [CNF.eval_append,Bool.and_eq_true] at model
      exact (outside model.1).elim
    · rintro ⟨b,fix,model⟩
      have agree := outside_agreement (f := f) fix
      apply (outside (agree ▸ ?_)).elim
      exact (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
        (CNF.eval_eq_true_iff ..).mp model r (TwoTerminal.mem_outside.mp hr).1)

theorem summarize_iff {f : CNF Nat} {q : Region} (closed : Closed f q) :
    (summarize f q).isSome = true ↔
      Ready (phaseAnswers f q) ∧ ∃ g, WidthTwo q.1 g ∧ ∀ a : Nat → Bool,
        (core f q).eval a = true →
        (g.eval a = true ↔ (pin (localRows f q.2) q.1 (phaseOf q.1 a)).Satisfiable) := by
  constructor
  · cases h : summarize f q with
    | none => simp
    | some g =>
      intro _
      exact ⟨(read_sound h).1,g,(read_sound h).2.1,fun a => summarize_model h closed a⟩
  · rintro ⟨ready,g,width,rep⟩
    apply read_iff.mpr ⟨ready,g,width,?_⟩
    intro s b hs
    obtain ⟨livePhase,solve⟩ := mem_phaseAnswers.mp hs
    obtain ⟨a,ext,rfl⟩ := (live_iff closed.1).mp livePhase
    apply Bool.eq_iff_iff.mpr
    rw [evalTable_eq width a,rep a ext,HullSplit.solve_exact solve]

theorem summarize_iff_binary_exterior {f : CNF Nat} {q : Region} (closed : Closed f q)
    (binary : ∀ r ∈ outsideRows f q.2, r.length ≤ 2) :
    (summarize f q).isSome = true ↔
      Ready (phaseAnswers f q) ∧ ∃ g, WidthTwo q.1 g ∧ ∀ a : Nat → Bool,
        ((outsideRows f q.2 ++ g : CNF Nat).eval a = true ↔
          ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ f.eval b = true) := by
  constructor
  · intro hit
    obtain ⟨g,h⟩ := Option.isSome_iff_exists.mp hit
    have facts := read_sound h
    exact ⟨facts.1,g,facts.2.1,summary_replacement closed h⟩
  · rintro ⟨ready,g,width,rep⟩
    apply (summarize_iff closed).mpr ⟨ready,g,width,?_⟩
    intro a model
    have same : core f q = outsideRows f q.2 :=
      List.filter_eq_self.mpr (fun r hr => decide_eq_true (binary r hr))
    have exterior : (outsideRows f q.2).eval a = true := same ▸ model
    have exactAt := rep a
    rw [CNF.eval_append,Bool.and_eq_true,and_iff_right exterior] at exactAt
    exact exactAt.trans ((extend_formula exterior).symm.trans (local_extends closed a).symm)

end CanonicalResidual.ProjectionWidth.RelativeBorder
