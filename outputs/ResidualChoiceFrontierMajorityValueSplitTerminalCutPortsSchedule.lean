import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsClosure

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Closure

open SignedSharing (Form Triple)

abbrev Region := Ends × Names

def keys (q : Query) : Names := (q.2.1 :: q.2.2 :: Pivot.names q.1).dedup

def pairs (ns : Names) : List Ends :=
  ns.flatMap fun a => (ns.filter (fun b => a < b)).map fun b => (a,b)

theorem pairs_exact {ns : Names} {p : Ends} :
    p ∈ pairs ns ↔ p.1 ∈ ns ∧ p.2 ∈ ns ∧ p.1 < p.2 := by
  rcases p with ⟨a,b⟩
  constructor
  · intro good
    obtain ⟨l,hl,rest⟩ := List.mem_flatMap.mp good
    obtain ⟨r,rr,eq⟩ := List.mem_map.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨member,order⟩ := List.mem_filter.mp rr
    exact ⟨hl,member,of_decide_eq_true order⟩
  · rintro ⟨hl,hr,lt⟩
    exact List.mem_flatMap.mpr ⟨a,hl,List.mem_map.mpr ⟨b,List.mem_filter.mpr
      ⟨hr,decide_eq_true lt⟩,rfl⟩⟩

def regions (q : Query) : List Region :=
  (pairs (keys q)).flatMap fun p => (parts q.1 p).map fun inside => (p,inside)

theorem regions_exact {q : Query} {r : Region} :
    r ∈ regions q ↔ r.1 ∈ pairs (keys q) ∧ r.2 ∈ parts q.1 r.1 := by
  rcases r with ⟨p,inside⟩
  constructor
  · intro h
    obtain ⟨e,he,inners⟩ := List.mem_flatMap.mp h
    obtain ⟨i,inPart,eq⟩ := List.mem_map.mp inners
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨he,inPart⟩
  · rintro ⟨known,insideKnown⟩
    exact List.mem_flatMap.mpr ⟨p,known,List.mem_map_of_mem insideKnown⟩

def proposal (q : Query) (r : Region) : Option Query :=
  let localRows := body q.1 r.2
  if !localRows.isEmpty && checkRegion q r.1 r.2 then
    (Branch.solve (localRows,r.1)).map (summarized q r.1 r.2)
  else none

theorem proposal_known {q : Query} {r : Region} {out : Query}
    (result : proposal q r = some out) :
    body q.1 r.2 ≠ [] ∧ checkRegion q r.1 r.2 = true ∧
      ∃ answer,Branch.solve (body q.1 r.2,r.1) = some answer ∧
        out = summarized q r.1 r.2 answer := by
  change (if !List.isEmpty (body q.1 r.2) && checkRegion q r.1 r.2 then
    (Branch.solve (body q.1 r.2,r.1)).map (summarized q r.1 r.2) else none) = some out at result
  split at result
  · rename_i guard
    change (!List.isEmpty (body q.1 r.2) && checkRegion q r.1 r.2) = true at guard
    have valid : body q.1 r.2 ≠ [] ∧ checkRegion q r.1 r.2 = true := by
      simpa [Bool.and_eq_true] using guard
    cases done : Branch.solve (body q.1 r.2,r.1) with
    | none => simp [done] at result
    | some answer => exact ⟨valid.1,valid.2,answer,rfl,by simpa [done] using result.symm⟩
  · contradiction

theorem proposal_pinned {q : Query} {r : Region} {out : Query}
    (result : proposal q r = some out) : Pinned out ↔ Pinned q := by
  obtain ⟨_,good,b,known,rfl⟩ := proposal_known result
  exact summarized_pinned good known

theorem proposal_shrinks {q : Query} {r : Region} {out : Query}
    (result : proposal q r = some out) : out.1.length < q.1.length := by
  obtain ⟨nonempty,_,_,_,rfl⟩ := proposal_known result
  exact summarized_length nonempty

def firstAvailable (options : List (Option Query)) : Option Query :=
  (options.find? Option.isSome).getD none

theorem firstAvailable_some {xs : List (Option Query)} {out : Query}
    (done : firstAvailable xs = some out) : some out ∈ xs := by
  cases h : xs.find? Option.isSome with
  | none => simp [firstAvailable,h] at done
  | some x =>
    have eq : x = some out := by simpa [firstAvailable,h] using done
    rw [← eq]
    exact List.mem_of_find?_eq_some h

theorem firstAvailable_none (xs : List (Option Query)) :
    firstAvailable xs = none ↔ ∀ x ∈ xs,x = none := by
  cases found : xs.find? Option.isSome with
  | none =>
    have no := List.find?_eq_none.mp found
    refine ⟨fun _ x hx => ?_,fun _ => by simp [firstAvailable,found]⟩
    cases x with
    | none => rfl
    | some y => exact (no _ hx rfl).elim
  | some x =>
    have live := List.mem_of_find?_eq_some found
    have status := List.find?_some (p := Option.isSome) found
    have someValue : x ≠ none := by rintro rfl; contradiction
    refine ⟨fun h => (someValue (by simpa [firstAvailable,found] using h)).elim,
      fun h => (someValue (h _ live)).elim⟩

def select (q : Query) : Option Query :=
  (cleanStep q).or (firstAvailable ((regions q).map (proposal q)))

theorem select_cases {q out : Query} (result : select q = some out) :
    cleanStep q = some out ∨ ∃ r ∈ regions q,proposal q r = some out := by
  cases clean : cleanStep q with
  | none =>
    have chosen : firstAvailable ((regions q).map (proposal q)) = some out := by
      simpa [select,clean] using result
    exact .inr (List.mem_map.mp (firstAvailable_some chosen))
  | some x => exact .inl (by simpa [select,clean] using result)

def Stable (q : Query) : Prop := cleanStep q = none ∧ ∀ r ∈ regions q,proposal q r = none

theorem select_none (q : Query) : select q = none ↔ Stable q := by
  cases clean : cleanStep q <;>
    simp only [select,Stable,clean,Option.none_or,Option.some_or,Option.some_ne_none,false_and,
      true_and,firstAvailable_none,List.forall_mem_map]

theorem select_pinned {q out : Query} (result : select q = some out) : Pinned out ↔ Pinned q := by
  rcases select_cases result with early | ⟨region,_,late⟩
  · exact cleanStep_pinned early
  · exact proposal_pinned late

theorem select_shrinks {q out : Query} (result : select q = some out) :
    out.1.length < q.1.length := by
  rcases select_cases result with early | ⟨region,_,late⟩
  · exact cleanStep_shrinks early
  · exact proposal_shrinks late

def step (q : Query) : Query := (select q).getD q

def core (q : Query) : Query := step^[q.1.length] q

theorem step_pinned (q : Query) : Pinned (step q) ↔ Pinned q := by
  cases h : select q with
  | none => simp [step,h]
  | some out => simpa only [step,h,Option.getD_some] using select_pinned h

theorem iterate_pinned (q : Query) (n : Nat) : Pinned (step^[n] q) ↔ Pinned q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step_pinned,ih]

theorem core_pinned (q : Query) : Pinned (core q) ↔ Pinned q := iterate_pinned q _

theorem iterate_stable (n : Nat) {q : Query} (bound : q.1.length ≤ n) : Stable (step^[n] q) := by
  induction n generalizing q with
  | zero =>
    change Stable q
    apply (select_none q).mp
    cases h : select q with
    | none => rfl
    | some out => have shrink := select_shrinks h; omega
  | succ n ih =>
    cases h : select q with
    | none =>
      have fixed : step q = q := by simp [step,h]
      rw [Function.iterate_fixed fixed]
      exact (select_none q).mp h
    | some out =>
      rw [Function.iterate_succ_apply]
      have shrink := select_shrinks h
      apply ih
      rw [step,h,Option.getD_some]
      omega

theorem core_stable (q : Query) : Stable (core q) := iterate_stable _ le_rfl

inductive Move : Query → Query → Prop where
  | clean {q out : Query} : cleanStep q = some out → Move q out
  | region {q out : Query} {r : Region} : cleanStep q = none → r ∈ regions q →
      proposal q r = some out → Move q out

theorem move_pinned {q out : Query} (move : Move q out) : Pinned out ↔ Pinned q := by
  cases move with
  | clean checked => exact cleanStep_pinned checked
  | region _ _ checked => exact proposal_pinned checked

theorem reach_pinned {q out : Query} (path : Relation.ReflTransGen Move q out) :
    Pinned out ↔ Pinned q := by
  induction path with
  | refl => rfl
  | tail _ move earlier => exact (move_pinned move).trans earlier

theorem reachable_answers_agree {q a b : Query} {x y : Bool}
    (left : Relation.ReflTransGen Move q a) (right : Relation.ReflTransGen Move q b)
    (one : Ports.solve a = some x) (two : Ports.solve b = some y) : x = y :=
  Bool.eq_iff_iff.mpr ((Ports.solve_sound one).trans ((reach_pinned left).trans
    ((reach_pinned right).symm.trans (Ports.solve_sound two).symm)))

def solve (q : Query) : Option Bool := (Ports.solve (core q)).or (Ports.solve q)

theorem solve_sound {q : Query} {b : Bool} (answer : solve q = some b) :
    b = true ↔ Pinned q := by
  cases earlier : Ports.solve (core q) with
  | none => exact Ports.solve_sound (by simpa [solve,earlier] using answer)
  | some x =>
    have result : Ports.solve (core q) = some b := by simpa [solve,earlier] using answer
    exact (Ports.solve_sound result).trans (core_pinned q)

theorem solve_retains {q : Query} {b : Bool} (previous : Ports.solve q = some b) :
    solve q = some b := by
  cases earlier : Ports.solve (core q) with
  | none => simpa [solve,earlier] using previous
  | some x =>
    have same := Bool.eq_iff_iff.mpr
      ((Ports.solve_sound earlier).trans ((core_pinned q).trans (Ports.solve_sound previous).symm))
    simp [solve,earlier,same]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Closure
