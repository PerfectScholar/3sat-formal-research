import ResidualChoiceFrontierMajorityValueSplitTerminalCutBranchCore

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports

open SignedSharing (Form Triple Source rowHolds complement_source)

abbrev Ends := Nat × Nat
abbrev Names := List Nat

def isPort (ports : Ends) (x : Nat) : Bool := x == ports.1 || x == ports.2

theorem isPort_exact (ports : Ends) (x : Nat) :
    isPort ports x = true ↔ x = ports.1 ∨ x = ports.2 := by
  simp only [isPort,Bool.or_eq_true,beq_iff_eq]

def touches (inside : Names) (r : Triple) : Bool :=
  (Pivot.rowNames r).any inside.contains

theorem touches_exact (inside : Names) (r : Triple) :
    touches inside r = true ↔ ∃ x ∈ Pivot.rowNames r,x ∈ inside := by
  simp only [touches,List.any_eq_true,List.contains_iff_mem]

def body (f : Form) (inside : Names) : Form := f.filter (touches inside)

def exterior (f : Form) (inside : Names) : Form := f.filter fun r => !touches inside r

def Closed (f : Form) (ports : Ends) (inside : Names) : Prop :=
  ∀ r ∈ body f inside,∀ x ∈ Pivot.rowNames r,x ∈ inside ∨ x = ports.1 ∨ x = ports.2

def closedCheck (f : Form) (ports : Ends) (inside : Names) : Bool :=
  (body f inside).all fun r => (Pivot.rowNames r).all fun x => inside.contains x || isPort ports x

theorem closedCheck_exact (f : Form) (ports : Ends) (inside : Names) :
    closedCheck f ports inside = true ↔ Closed f ports inside := by
  simp only [closedCheck,Closed,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem,isPort_exact]

theorem row_congr {r : Triple} {a b : Nat → Bool}
    (same : ∀ x ∈ Pivot.rowNames r,a x = b x) : rowHolds r a ↔ rowHolds r b := by
  have u := same r.1 (by simp [Pivot.rowNames])
  have v := same r.2.1 (by simp [Pivot.rowNames])
  have w := same r.2.2 (by simp [Pivot.rowNames])
  simp only [rowHolds,u,v,w]

theorem boundary_exact (f : Form) (ports : Ends) (b : Nat → Bool) :
    (∃ a,Source f a ∧ a ports.1 = b ports.1 ∧ a ports.2 = b ports.2) ↔
      b ports.1 = b ports.2 ∨ Pinned (f,ports) := by
  constructor
  · rintro ⟨a,sol,lo,hi⟩
    cases x : b ports.1 <;> cases y : b ports.2
    · exact .inl rfl
    · exact .inr ⟨fun v => !(a v),complement_source sol,
        congrArg Bool.not (lo.trans x),congrArg Bool.not (hi.trans y)⟩
    · exact .inr ⟨a,sol,lo.trans x,hi.trans y⟩
    · exact .inl rfl
  · rintro (equal | ⟨a,sol,lo,hi⟩)
    · exact ⟨fun _ => b ports.1,fun _ _ => .inl rfl,rfl,equal⟩
    · have left : a ports.1 = true := lo
      have right : a ports.2 = false := hi
      cases x : b ports.1 <;> cases y : b ports.2
      · exact ⟨fun _ => false,fun _ _ => .inl rfl,rfl,rfl⟩
      · exact ⟨fun v => !(a v),complement_source sol,congrArg Bool.not left,congrArg Bool.not right⟩
      · exact ⟨a,sol,left,right⟩
      · exact ⟨fun _ => true,fun _ _ => .inl rfl,rfl,rfl⟩

def summary (ports : Ends) (differentAllowed : Bool) : Form :=
  if differentAllowed then [] else [(ports.1,ports.2,ports.2)]

theorem summary_exact {f : Form} {ports : Ends} {answer : Bool}
    (checked : Branch.solve (f,ports) = some answer) (b : Nat → Bool) :
    Source (summary ports answer) b ↔
      ∃ a,Source f a ∧ a ports.1 = b ports.1 ∧ a ports.2 = b ports.2 := by
  have spec := Branch.solve_sound checked
  rw [boundary_exact]
  cases answer <;> simp_all [summary,Source,rowHolds]

def replaced (q : Query) (ports : Ends) (inside : Names) (answer : Bool) : Query :=
  (exterior q.1 inside ++ summary ports answer,q.2)

theorem replace_projects {q : Query} {ports : Ends} {inside : Names} {answer : Bool}
    (first : ports.1 ∉ inside) (second : ports.2 ∉ inside)
    (closed : Closed q.1 ports inside) (checked : Branch.solve (body q.1 inside,ports) = some answer)
    (b : Nat → Bool) :
    Source (replaced q ports inside answer).1 b ↔
      ∃ a,Source q.1 a ∧ ∀ x ∉ inside,a x = b x := by
  constructor
  · intro holds
    have out : Source (exterior q.1 inside) b := fun r used => holds r (List.mem_append_left _ used)
    have spec : Source (summary ports answer) b := fun r used => holds r (List.mem_append_right _ used)
    obtain ⟨localModel,works,lo,hi⟩ := (summary_exact checked b).mp spec
    let a (x : Nat) := if x ∈ inside then localModel x else b x
    have agree (x : Nat) (off : x ∉ inside) : a x = b x := by simp [a,off]
    refine ⟨a,fun r used => ?_,agree⟩
    cases h : touches inside r
    · have rest := out r (List.mem_filter.mpr ⟨used,by simp [h]⟩)
      exact (row_congr (fun x hx => agree x (fun hit => by
        have yes := (touches_exact ..).mpr ⟨x,hx,hit⟩
        rw [h] at yes
        contradiction))).mpr rest
    · have here : r ∈ body q.1 inside := List.mem_filter.mpr ⟨used,h⟩
      have same (x : Nat) (usedName : x ∈ Pivot.rowNames r) : a x = localModel x := by
        rcases closed r here x usedName with insideName | rfl | rfl
        · simp [a,insideName]
        · exact (agree _ first).trans lo.symm
        · exact (agree _ second).trans hi.symm
      exact (row_congr same).mpr (works r here)
  · rintro ⟨a,works,agree⟩ r live
    rcases List.mem_append.mp live with out | insideSummary
    · obtain ⟨used,skip⟩ := List.mem_filter.mp out
      have same (x : Nat) (inRow : x ∈ Pivot.rowNames r) : a x = b x := by
        apply agree x
        intro incl
        have yes := (touches_exact ..).mpr ⟨x,inRow,incl⟩
        simp [yes] at skip
      exact (row_congr same).mp (works r used)
    · have spec := (summary_exact checked b).mpr
        ⟨a,fun r used => works r (List.mem_filter.mp used).1,agree _ first,agree _ second⟩
      exact spec r insideSummary

theorem replace_pinned {q : Query} {ports : Ends} {inside : Names} {answer : Bool}
    (first : ports.1 ∉ inside) (second : ports.2 ∉ inside)
    (sOff : q.2.1 ∉ inside) (tOff : q.2.2 ∉ inside)
    (closed : Closed q.1 ports inside) (checked : Branch.solve (body q.1 inside,ports) = some answer) :
    Pinned (replaced q ports inside answer) ↔ Pinned q := by
  constructor
  · rintro ⟨b,yes,lo,hi⟩
    obtain ⟨a,works,agree⟩ := (replace_projects first second closed checked b).mp yes
    exact ⟨a,works,(agree _ sOff).trans lo,(agree _ tOff).trans hi⟩
  · rintro ⟨a,works,lo,hi⟩
    exact ⟨a,(replace_projects first second closed checked a).mpr ⟨a,works,fun _ _ => rfl⟩,lo,hi⟩

def checkRegion (q : Query) (ports : Ends) (inside : Names) : Bool :=
  !inside.contains ports.1 && !inside.contains ports.2 &&
    !inside.contains q.2.1 && !inside.contains q.2.2 && closedCheck q.1 ports inside

theorem checkRegion_exact (q : Query) (ports : Ends) (inside : Names) : checkRegion q ports inside = true ↔
    ports.1 ∉ inside ∧ ports.2 ∉ inside ∧ q.2.1 ∉ inside ∧ q.2.2 ∉ inside ∧ Closed q.1 ports inside := by
  simp only [checkRegion,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,
    closedCheck_exact,and_assoc]

def tryReplace (q : Query) (ports : Ends) (inside : Names) : Query :=
  if checkRegion q ports inside then
    (Branch.solve (body q.1 inside,ports)).elim q (replaced q ports inside)
  else q

theorem tryReplace_pinned (q : Query) (ports : Ends) (inside : Names) :
    Pinned (tryReplace q ports inside) ↔ Pinned q := by
  by_cases good : checkRegion q ports inside = true
  · rw [tryReplace,ite_eq_left good]
    cases result : Branch.solve (body q.1 inside,ports) with
    | none => rfl
    | some b =>
      obtain ⟨a,c,s,t,closed⟩ := (checkRegion_exact ..).mp good
      exact replace_pinned a c s t closed result
  · simp [tryReplace,good]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports
