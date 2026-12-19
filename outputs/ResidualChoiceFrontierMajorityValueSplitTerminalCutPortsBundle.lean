import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsScheduleNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Bundle

open SignedSharing (Form Source rowHolds)
abbrev Region := Closure.Region

/-- Components that can be deleted without deleting the pinned variables. -/
def withinPins (q : Query) (ports : Ends) : List Names :=
  (parts q.1 ports).filter fun c => !(c.contains q.2.1) && !(c.contains q.2.2)

theorem withinPins_exact {q : Query} {ports : Ends} {inside : Names} :
    inside ∈ withinPins q ports ↔ inside ∈ parts q.1 ports ∧ q.2.1 ∉ inside ∧ q.2.2 ∉ inside := by
  simp only [withinPins,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.contains_iff_mem]

def gathered (q : Query) (ports : Ends) : Names := (withinPins q ports).flatten

theorem gathered_exact {q : Query} {ports : Ends} {x : Nat} :
    x ∈ gathered q ports ↔ ∃ inside ∈ withinPins q ports,x ∈ inside := by
  simp only [gathered,List.mem_flatten]

theorem gathered_covers {q : Query} {ports : Ends} {inside : Names}
    (covered : inside ∈ withinPins q ports) : inside ⊆ gathered q ports :=
  fun _ hx => gathered_exact.mpr ⟨inside,covered,hx⟩

theorem member_check {q : Query} {ports : Ends} {inside : Names}
    (active : inside ∈ withinPins q ports) : checkRegion q ports inside = true := by
  obtain ⟨part,l,r⟩ := withinPins_exact.mp active
  exact (checkRegion_exact ..).mpr
    ⟨fun m => (parts_interior part m).2.1 rfl,fun m => (parts_interior part m).2.2 rfl,l,r,parts_closed part⟩

theorem gathered_check (q : Query) (ports : Ends) : checkRegion q ports (gathered q ports) = true := by
  apply (checkRegion_exact ..).mpr
  have off (x : Nat) (h : ∀ c ∈ withinPins q ports,x ∉ c) : x ∉ gathered q ports := by
    rintro seen
    obtain ⟨c,active,xin⟩ := gathered_exact.mp seen
    exact h c active xin
  refine ⟨off _ (fun _ hc m => (parts_interior (withinPins_exact.mp hc).1 m).2.1 rfl),
    off _ (fun _ hc m => (parts_interior (withinPins_exact.mp hc).1 m).2.2 rfl),
    off _ (fun _ hc => (withinPins_exact.mp hc).2.1),
    off _ (fun _ hc => (withinPins_exact.mp hc).2.2),?_⟩
  intro t mem x xt
  obtain ⟨inSource,touch⟩ := List.mem_filter.mp mem
  obtain ⟨y,yt,yin⟩ := (touches_exact ..).mp touch
  obtain ⟨c,active,yc⟩ := gathered_exact.mp yin
  have ct : t ∈ body q.1 c := List.mem_filter.mpr ⟨inSource,(touches_exact ..).mpr ⟨y,yt,yc⟩⟩
  exact (parts_closed (withinPins_exact.mp active).1 t ct x xt).imp
    (fun h => gathered_covers active h) id

theorem body_mono {f : Form} {a b : Names} (h : a ⊆ b) : body f a ⊆ body f b := by
  intro t inBody
  obtain ⟨inSource,touch⟩ := List.mem_filter.mp inBody
  obtain ⟨x,xin,xa⟩ := (touches_exact ..).mp touch
  exact List.mem_filter.mpr ⟨inSource,(touches_exact ..).mpr ⟨x,xin,h xa⟩⟩

/-- An equality already implied by the body suffices to delete the whole checked scope. -/
theorem forced_pinned {q : Query} {ports : Ends} {inside : Names}
    (checked : checkRegion q ports inside = true)
    (forced : ¬ Pinned (body q.1 inside,ports)) :
    Pinned (Closure.summarized q ports inside false) ↔ Pinned q := by
  obtain ⟨p₁,p₂,s,t,closed⟩ := (checkRegion_exact ..).mp checked
  change Pinned (Closure.quotient (exterior q.1 inside,q.2) ports) ↔ _
  rw [Closure.quotient_exact]
  constructor
  · rintro ⟨b,outer,lo,hi,equal⟩
    let a (x : Nat) : Bool := if x ∈ inside then b ports.1 else b x
    have unchanged (x : Nat) (off : x ∉ inside) : a x = b x := by simp [a,off]
    refine ⟨a,?_,(unchanged _ s).trans lo,(unchanged _ t).trans hi⟩
    intro row used
    cases touch : touches inside row
    · have outside : row ∈ exterior q.1 inside := List.mem_filter.mpr ⟨used,by simp [touch]⟩
      have same (x : Nat) (r : x ∈ Pivot.rowNames row) : a x = b x := by
        apply unchanged
        intro xseen
        have impossible := (touches_exact ..).mpr ⟨x,r,xseen⟩
        rw [touch] at impossible
        cases impossible
      exact (row_congr same).mpr (outer row outside)
    · have inner : row ∈ body q.1 inside := List.mem_filter.mpr ⟨used,touch⟩
      have same (x : Nat) (r : x ∈ Pivot.rowNames row) : a x = b ports.1 := by
        rcases closed row inner x r with h | rfl | rfl
        · simp [a,h]
        · exact unchanged _ p₁
        · exact (unchanged _ p₂).trans equal.symm
      exact (row_congr (b := fun _ => b ports.1) same).mpr (.inl rfl)
  · rintro ⟨b,all,lo,hi⟩
    have onBody : Source (body q.1 inside) b := fun r h => all r (List.mem_filter.mp h).1
    have extension := (boundary_exact (body q.1 inside) ports b).mp ⟨b,onBody,rfl,rfl⟩
    exact ⟨b,fun r h => all r (List.mem_filter.mp h).1,lo,hi,extension.resolve_right forced⟩

theorem equality_gathers {q : Query} {ports : Ends} {inside : Names}
    (member : inside ∈ withinPins q ports)
    (known : Branch.solve (body q.1 inside,ports) = some false) :
    Pinned (Closure.summarized q ports (gathered q ports) false) ↔ Pinned q := by
  apply forced_pinned (gathered_check ..)
  rintro ⟨b,localModel,lo,hi⟩
  have small : Source (body q.1 inside) b :=
    fun r listed => localModel r (body_mono (gathered_covers member) listed)
  exact Bool.noConfusion ((Branch.solve_sound known).mpr ⟨b,small,lo,hi⟩)

def selectedInside (inside merged : Names) (free : Bool) : Names :=
  if free then inside else merged

def scopedProposal (q : Query) (ports : Ends) (merged inside : Names) : Option Query :=
  let localRows := body q.1 inside
  if !localRows.isEmpty then
    (Branch.solve (localRows,ports)).map fun b => Closure.summarized q ports (selectedInside inside merged b) b
  else none

def proposal (q : Query) (r : Region) : Option Query :=
  if (withinPins q r.1).contains r.2 then
    scopedProposal q r.1 (gathered q r.1) r.2
  else none

theorem proposal_known {q : Query} {r : Region} {out : Query}
    (result : proposal q r = some out) :
    body q.1 r.2 ≠ [] ∧ r.2 ∈ withinPins q r.1 ∧
      ∃ b, Branch.solve (body q.1 r.2,r.1) = some b ∧
        out = Closure.summarized q r.1 (selectedInside r.2 (gathered q r.1) b) b := by
  by_cases listed : (withinPins q r.1).contains r.2 = true
  · rw [proposal,ite_eq_left listed] at result
    change (if !List.isEmpty (body q.1 r.2) then
      (Branch.solve (body q.1 r.2,r.1)).map
        (fun b => Closure.summarized q r.1 (selectedInside r.2 (gathered q r.1) b) b)
      else none) = some out at result
    by_cases hasRows : (!List.isEmpty (body q.1 r.2)) = true
    · rw [ite_eq_left hasRows] at result
      have nonempty : body q.1 r.2 ≠ [] := by simpa using hasRows
      cases h : Branch.solve (body q.1 r.2,r.1) with
      | none => simp [h] at result
      | some b => exact ⟨nonempty,List.contains_iff_mem.mp listed,b,rfl,by simpa [h] using result.symm⟩
    · rw [ite_eq_right hasRows] at result
      cases result
  · rw [proposal,ite_eq_right listed] at result
    cases result

theorem proposal_pinned {q : Query} {r : Region} {out : Query} (success : proposal q r = some out) :
    Pinned out ↔ Pinned q := by
  obtain ⟨_,part,b,known,rfl⟩ := proposal_known success
  cases b
  · exact equality_gathers part known
  · exact Closure.summarized_pinned (member_check part) known

theorem proposal_shrinks {q : Query} {r : Region} {out : Query} (success : proposal q r = some out) :
    out.1.length < q.1.length := by
  obtain ⟨nonempty,part,b,_,rfl⟩ := proposal_known success
  cases b
  · apply Closure.summarized_length
    obtain ⟨t,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    intro vanished
    change body q.1 (gathered q r.1) = [] at vanished
    have full : t ∈ body q.1 (gathered q r.1) := body_mono (gathered_covers part) mem
    rw [vanished] at full
    exact List.not_mem_nil full
  · exact Closure.summarized_length nonempty

def pairProposal (q : Query) (ports : Ends) : Option Query :=
  let scopes := withinPins q ports
  scopes.findSome? (scopedProposal q ports scopes.flatten)

theorem pairProposal_hit {q : Query} {ports : Ends} {out : Query}
    (success : pairProposal q ports = some out) :
    ∃ inside ∈ withinPins q ports, proposal q (ports,inside) = some out := by
  obtain ⟨inside,listed,hit⟩ := List.exists_of_findSome?_eq_some success
  have member := List.contains_iff_mem.mpr listed
  exact ⟨inside,listed,by simpa only [proposal,member,ite_true,gathered] using hit⟩

def select (q : Query) : Option Query :=
  (Closure.cleanStep q).or ((Closure.pairs (Closure.keys q)).findSome? (pairProposal q))

theorem select_cases {q out : Query} (success : select q = some out) :
    Closure.cleanStep q = some out ∨ ∃ r ∈ Closure.regions q,proposal q r = some out := by
  cases clean : Closure.cleanStep q with
  | none =>
    have chosen : (Closure.pairs (Closure.keys q)).findSome? (pairProposal q) = some out := by
      simpa [select,clean] using success
    obtain ⟨ports,pair,hit⟩ := List.exists_of_findSome?_eq_some chosen
    obtain ⟨inside,active,value⟩ := pairProposal_hit hit
    exact .inr ⟨(ports,inside),Closure.regions_exact.mpr ⟨pair,(withinPins_exact.mp active).1⟩,value⟩
  | some x => exact .inl (by simpa [select,clean] using success)

theorem select_pinned {q out : Query} (success : select q = some out) : Pinned out ↔ Pinned q := by
  rcases select_cases success with first | ⟨r,_,second⟩
  · exact Closure.cleanStep_pinned first
  · exact proposal_pinned second

theorem select_shrinks {q out : Query} (success : select q = some out) : out.1.length < q.1.length := by
  rcases select_cases success with first | ⟨r,_,second⟩
  · exact Closure.cleanStep_shrinks first
  · exact proposal_shrinks second

def step (q : Query) : Query := (select q).getD q

def core (q : Query) : Query := step^[q.1.length] q

theorem step_pinned (q : Query) : Pinned (step q) ↔ Pinned q := by
  cases h : select q with
  | none => simp [step,h]
  | some out => simpa only [step,h,Option.getD_some] using select_pinned h

theorem core_pinned (q : Query) : Pinned (core q) ↔ Pinned q := by
  have it (n : Nat) : Pinned (step^[n] q) ↔ Pinned q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_pinned,ih]
  apply it

theorem core_fixed (q : Query) : select (core q) = none := by
  have it (n : Nat) (q : Query) (bound : q.1.length ≤ n) : select (step^[n] q) = none := by
    induction n generalizing q with
    | zero =>
      change select q = none
      cases h : select q with
      | none => rfl
      | some out => have short := select_shrinks h; omega
    | succ n ih =>
      cases h : select q with
      | none =>
        have fixed : step q = q := by simp [step,h]
        rwa [Function.iterate_fixed fixed]
      | some out =>
        rw [Function.iterate_succ_apply]
        apply ih
        have short := select_shrinks h
        rw [step,h,Option.getD_some]
        omega
  exact it _ _ le_rfl

def solve (q : Query) : Option Bool := (Ports.solve (core q)).or (Closure.solve q)

theorem solve_sound {q : Query} {b : Bool} (answer : solve q = some b) : b = true ↔ Pinned q := by
  cases h : Ports.solve (core q) with
  | none => exact Closure.solve_sound (by simpa [solve,h] using answer)
  | some x =>
    have first : Ports.solve (core q) = some b := by simpa [solve,h] using answer
    exact (Ports.solve_sound first).trans (core_pinned q)

theorem solve_retains {q : Query} {b : Bool} (known : Closure.solve q = some b) : solve q = some b := by
  cases h : Ports.solve (core q) with
  | none => simpa [solve,h] using known
  | some x =>
    have eq := Bool.eq_iff_iff.mpr ((Ports.solve_sound h).trans ((core_pinned q).trans (Closure.solve_sound known).symm))
    simp [solve,h,eq]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Bundle
