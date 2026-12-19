import ResidualSharedMinorityTail

/-! Recognize shared guards from the input clauses and alias them before pivot expansion. -/
namespace CanonicalResidual.SharedMinorityTail

open Cslib.Logic.PL

abbrev Query := CNF Nat × Clause Nat

def carriesOpposite (v : Nat) (sign : Bool) (r : Clause Nat) : Bool :=
  r.contains (v,!sign)

def validates (p : Query) (v : Nat) (sign : Bool) : Bool :=
  !(p.2.any fun l => l.1 == v) && p.1.any (carriesOpposite v sign) &&
    p.1.all (fun r => !(carriesOpposite v sign r) ||
      (!r.contains (v,sign) && eraseName v r == p.2))

theorem validates_exact (p : Query) (v : Nat) (sign : Bool) : validates p v sign = true ↔
    (∀ l ∈ p.2, l.1 ≠ v) ∧ (∃ r ∈ p.1, GuardRow v sign p.2 r) ∧
      (∀ r ∈ p.1, (v,!sign) ∈ r → GuardRow v sign p.2 r) := by
  simp only [validates,carriesOpposite,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,List.any_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq,Bool.or_eq_true,
    not_exists,not_and]
  constructor
  · rintro ⟨⟨free,⟨r,inInput,negative⟩⟩,checks⟩
    have checked (s : Clause Nat) (used : s ∈ p.1) (opp : (v,!sign) ∈ s) : GuardRow v sign p.2 s := by
      rcases checks s used with absent | ⟨noPositive,tailEq⟩
      · exact (absent opp).elim
      · exact ⟨opp,noPositive,tailEq⟩
    exact ⟨free,⟨r,inInput,checked r inInput negative⟩,checked⟩
  · rintro ⟨free,⟨r,used,guard⟩,checks⟩
    refine ⟨⟨free,⟨r,used,guard.negative⟩⟩,fun s inInput => ?_⟩
    by_cases opposite : (v,!sign) ∈ s
    · have checked := checks s inInput opposite
      exact Or.inr ⟨checked.noPositive,checked.erased⟩
    · exact Or.inl opposite

def orientation (p : Query) : Orientation := fun v =>
  if validates p v true then some true else if validates p v false then some false else none

private theorem orient_valid {p : Query} {v : Nat} {sign : Bool} (found : orientation p v = some sign) :
    validates p v sign = true := by
  unfold orientation at found
  split at found
  · cases found
    assumption
  · split at found
    · cases found
      assumption
    · simp at found

theorem discovered_guard (p : Query) : SharedGuard p.1 p.2 (orientation p) := by
  refine ⟨?_,fun v sign hit => ((validates_exact p v sign).mp (orient_valid hit)).2.1,?_⟩
  · intro l inTail
    cases hit : orientation p l.1 with
    | none => rfl
    | some sign => exact (((validates_exact p l.1 sign).mp (orient_valid hit)).1 l inTail rfl).elim
  · intro r used v sign hit negative
    exact ((validates_exact p v sign).mp (orient_valid hit)).2.2 r used negative

def tailsIn (r : Clause Nat) : List (Clause Nat) := r.map fun l => eraseName l.1 r

def candidateTails (f : CNF Nat) : List (Clause Nat) := f.flatMap tailsIn

theorem candidateTails_length (f : CNF Nat) : (candidateTails f).length = f.vars.length := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    simp only [candidateTails,tailsIn,CNF.vars,List.flatMap_cons,List.flatten_cons,List.length_append,List.length_map] at ih ⊢
    omega

theorem guard_tail_candidate {p : Query} {v : Nat} {sign : Bool} (hit : orientation p v = some sign) :
    p.2 ∈ candidateTails p.1 := by
  obtain ⟨r,used,guard⟩ := (discovered_guard p).witnessed v sign hit
  exact List.mem_flatMap.mpr ⟨r,used,List.mem_map.mpr ⟨(v,!sign),guard.negative,guard.erased⟩⟩

def distinctNames (f : CNF Nat) : List Nat := f.vars.dedup

def normalizedShare (p : Query) (rep : Nat) : CNF Nat :=
  ((sharedCNF p.1 (orientation p) rep).map List.dedup).dedup

theorem normalizedShare_eval (p : Query) (rep : Nat) (a : Assignment) :
    (normalizedShare p rep).eval a = true ↔ (sharedCNF p.1 (orientation p) rep).eval a = true := by
  simp only [normalizedShare,CNF.eval_eq_true_iff,List.mem_dedup]
  constructor
  · intro holds r used
    simpa only [Clause.eval_eq_true_iff,List.mem_dedup] using
      holds _ (List.mem_map_of_mem used)
  · intro holds r used
    obtain ⟨s,inInput,rfl⟩ := List.mem_map.mp used
    simpa only [Clause.eval_eq_true_iff,List.mem_dedup] using holds s inInput

def repFor (p : Query) : Option Nat := p.1.vars.find? fun v => (orientation p v).isSome

def improve (p : Query) (rep : Nat) : Bool :=
  decide ((distinctNames (normalizedShare p rep)).length < (distinctNames p.1).length)

def propose (p : Query) : Option (CNF Nat) := (repFor p).elim none fun rep =>
  if improve p rep then some (normalizedShare p rep) else none

def pickTail (f : CNF Nat) : Option (Clause Nat) :=
  (candidateTails f).find? (fun tail => (propose (f,tail)).isSome)

def shareStep (f : CNF Nat) : CNF Nat := (pickTail f).elim f fun tail => (propose (f,tail)).getD f

theorem propose_spec {p : Query} {g : CNF Nat} (picked : propose p = some g) :
    ∃ rep, (orientation p rep).isSome = true ∧ rep ∈ p.1.vars ∧ g = normalizedShare p rep ∧
      (distinctNames g).length < (distinctNames p.1).length := by
  unfold propose at picked
  cases found : repFor p with
  | none => simp [found] at picked
  | some rep =>
    simp only [found,Option.elim_some] at picked
    split at picked
    · have same := Option.some.inj picked
      subst g
      exact ⟨rep,List.find?_some (p := fun v => (orientation p v).isSome) found,
        List.mem_of_find?_eq_some found,rfl,of_decide_eq_true ‹_›⟩
    · simp at picked

theorem shareStep_cases (f : CNF Nat) : (pickTail f = none ∧ shareStep f = f) ∨
    ∃ tail ∈ candidateTails f, propose (f,tail) = some (shareStep f) := by
  cases found : pickTail f with
  | none => exact Or.inl ⟨rfl,by simp [shareStep,found]⟩
  | some tail =>
    have yes := List.find?_some (p := fun t => (propose (f,t)).isSome) found
    cases parsed : propose (f,tail) with
    | none => simp [parsed] at yes
    | some g => exact Or.inr ⟨tail,List.mem_of_find?_eq_some found,by simp [shareStep,found,parsed]⟩

theorem shareStep_sat (f : CNF Nat) : (shareStep f).Satisfiable ↔ f.Satisfiable := by
  rcases shareStep_cases f with ⟨_,fixed⟩ | ⟨tail,_,hit⟩
  · rw [fixed]
  · obtain ⟨rep,active,_,normalized,_⟩ := propose_spec hit
    rw [normalized]
    have agree : (normalizedShare (f,tail) rep).Satisfiable ↔
        (sharedCNF f (orientation (f,tail)) rep).Satisfiable :=
      exists_congr (normalizedShare_eval (f,tail) rep)
    exact agree.trans (sharedCNF_sat (discovered_guard (f,tail)) active)

theorem shareStep_descends (f : CNF Nat) (found : pickTail f ≠ none) :
    (distinctNames (shareStep f)).length < (distinctNames f).length := by
  rcases shareStep_cases f with ⟨none,_⟩ | ⟨tail,_,hit⟩
  · exact (found none).elim
  · obtain ⟨_,_,_,_,less⟩ := propose_spec hit
    exact less

theorem shareStep_width (f : CNF Nat) (bound : Nat) (width : ∀ r ∈ f, r.length ≤ bound) :
    ∀ r ∈ shareStep f, r.length ≤ bound := by
  rcases shareStep_cases f with ⟨_,fixed⟩ | ⟨tail,_,hit⟩
  · rw [fixed]
    exact width
  · obtain ⟨rep,_,_,normalized,_⟩ := propose_spec hit
    rw [normalized]
    intro r used
    simp only [normalizedShare,sharedCNF,List.mem_dedup] at used
    obtain ⟨renamed,seen,rfl⟩ := List.mem_map.mp used
    obtain ⟨source,inInput,rfl⟩ := List.mem_map.mp seen
    exact (List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using width source inInput)

theorem shareStep_rows (f : CNF Nat) : (shareStep f).length ≤ f.length := by
  rcases shareStep_cases f with ⟨_,fixed⟩ | ⟨tail,_,hit⟩
  · rw [fixed]
  · obtain ⟨rep,_,_,normalized,_⟩ := propose_spec hit
    rw [normalized]
    exact (List.dedup_sublist _).length_le.trans (by simp [sharedCNF])

theorem shareStep_names (f : CNF Nat) : (shareStep f).vars ⊆ f.vars := by
  rcases shareStep_cases f with ⟨_,fixed⟩ | ⟨tail,_,hit⟩
  · rw [fixed]
  · obtain ⟨rep,_,repUsed,normalized,_⟩ := propose_spec hit
    rw [normalized]
    intro v used
    change v ∈ ((normalizedShare (f,tail) rep).flatten.map Prod.fst) at used
    obtain ⟨l,seen,name⟩ := List.mem_map.mp used
    obtain ⟨r,usedRow,inRow⟩ := List.mem_flatten.mp seen
    simp only [normalizedShare,sharedCNF,List.mem_dedup] at usedRow
    obtain ⟨renamed,usedRenamed,rfl⟩ := List.mem_map.mp usedRow
    rw [List.mem_dedup] at inRow
    obtain ⟨source,inInput,rfl⟩ := List.mem_map.mp usedRenamed
    obtain ⟨original,usedOriginal,rfl⟩ := List.mem_map.mp inRow
    cases chosen : orientation (f,tail) original.1 with
    | none =>
      rw [show v = original.1 by simpa [renameLiteral,chosen] using name.symm]
      exact List.mem_map_of_mem (List.mem_flatten.mpr ⟨source,inInput,usedOriginal⟩)
    | some sign =>
      rw [show v = rep by simpa [renameLiteral,chosen] using name.symm]
      exact repUsed

end CanonicalResidual.SharedMinorityTail
