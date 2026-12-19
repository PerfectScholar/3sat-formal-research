import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBoundedFreeNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.BoundedPhase

open SignedSharing (Form)

abbrev Ticket := Names × Option Bool

def inspect (limit : Nat) (q : Query) (ports : Ends) (inside : Names) : Option Bool :=
  let localRows := body q.1 inside
  let keys := inside.dedup
  if !localRows.isEmpty && Decidable.decide (keys.length ≤ limit) then
    some (BoundedFree.freeTest limit (localRows,ports,keys)) else none

theorem inspect_ready {limit : Nat} {q : Query} {ports : Ends} {inside : Names}
    (live : body q.1 inside ≠ []) (small : inside.dedup.length ≤ limit) :
    inspect limit q ports inside = some (BoundedFree.freeTest limit (body q.1 inside,ports,inside.dedup)) := by
  simp [inspect,live,small]

theorem inspect_facts {limit : Nat} {q : Query} {ports : Ends} {inside : Names} {b : Bool}
    (hit : inspect limit q ports inside = some b) :
    body q.1 inside ≠ [] ∧ inside.dedup.length ≤ limit ∧
      BoundedFree.freeTest limit (body q.1 inside,ports,inside.dedup) = b := by
  unfold inspect at hit
  dsimp only at hit
  split at hit
  · rename_i pass
    obtain ⟨live,small⟩ := Bool.and_eq_true_iff.mp pass
    exact ⟨by simpa using live,of_decide_eq_true small,Option.some.inj hit⟩
  · cases hit

theorem inspect_positive {limit : Nat} {q : Query} {ports : Ends} {inside : Names}
    (hit : inspect limit q ports inside = some true) (b : Nat → Bool) :
    ∃ a, SignedSharing.Source (body q.1 inside) a ∧ a ports.1 = b ports.1 ∧ a ports.2 = b ports.2 :=
  BoundedFree.freeTest_extends (inspect_facts hit).2.2 b

theorem inspect_negative {limit : Nat} {q : Query} {ports : Ends} {inside : Names}
    (part : inside ∈ Bundle.withinPins q ports) (hit : inspect limit q ports inside = some false) :
    ports.1 ≠ ports.2 ∧ ¬ Pinned (body q.1 inside,ports) := by
  obtain ⟨_,small,test⟩ := inspect_facts hit
  have apart : ports.1 ≠ ports.2 := by
    intro eq
    simp [BoundedFree.freeTest,eq] at test
  refine ⟨apart,fun model => ?_⟩
  have closed := parts_closed (Bundle.withinPins_exact.mp part).1
  have complete := BoundedFree.oppositeTest_complete (t := (body q.1 inside,ports,inside.dedup)) apart small
    (fun r hr x hx => (closed r hr x hx).imp List.mem_dedup.mpr id) model
  simp [BoundedFree.freeTest,complete] at test

theorem inspect_negative_of_no_model {limit : Nat} {q : Query} {ports : Ends} {inside : Names}
    (apart : ports.1 ≠ ports.2) (live : body q.1 inside ≠ []) (small : inside.dedup.length ≤ limit)
    (noModel : ¬ Pinned (body q.1 inside,ports)) : inspect limit q ports inside = some false := by
  rw [inspect_ready live small]
  have miss : BoundedFree.oppositeTest limit (body q.1 inside,ports,inside.dedup) = false :=
    Bool.eq_false_iff.mpr fun hit => noModel (BoundedFree.oppositeTest_sound apart hit)
  simp [BoundedFree.freeTest,apart,miss]

theorem inspect_positive_of_model {limit : Nat} {q : Query} {ports : Ends} {inside : Names}
    (live : body q.1 inside ≠ []) (small : inside.dedup.length ≤ limit)
    (closed : Closed q.1 ports inside)
    (model : ports.1 = ports.2 ∨ Pinned (body q.1 inside,ports)) : inspect limit q ports inside = some true := by
  rw [inspect_ready live small]
  by_cases same : ports.1 = ports.2
  · simp [BoundedFree.freeTest,same]
  · have complete := BoundedFree.oppositeTest_complete (t := (body q.1 inside,ports,inside.dedup)) same small
      (fun r hr x hx => (closed r hr x hx).imp List.mem_dedup.mpr id) (model.resolve_left same)
    simp [BoundedFree.freeTest,complete]

def assess (limit : Nat) (q : Query) (ports : Ends) (scopes : List Names) : List Ticket :=
  scopes.map fun inside => (inside,inspect limit q ports inside)

def blocked (tickets : List Ticket) : Bool := tickets.any fun t => t.2 == some false

def feasibleProposal (q : Query) (ports : Ends) (t : Ticket) : Option Query :=
  if t.2 == some true then some (Closure.summarized q ports t.1 true) else none

def action (q : Query) (ports : Ends) (all : Names) (tickets : List Ticket) : Option Query :=
  if blocked tickets then some (Closure.summarized q ports all false)
  else Closure.firstAvailable (tickets.map (feasibleProposal q ports))

def pairProposal (limit : Nat) (q : Query) (ports : Ends) : Option Query :=
  let scopes := Bundle.withinPins q ports
  action q ports scopes.flatten (assess limit q ports scopes)

theorem blocked_exact (limit : Nat) (q : Query) (ports : Ends) (scopes : List Names) :
    blocked (assess limit q ports scopes) = true ↔
      ∃ inside ∈ scopes, inspect limit q ports inside = some false := by
  simp only [blocked,List.any_eq_true,beq_iff_eq,List.mem_map,assess]
  constructor
  · rintro ⟨_,⟨inside,live,rfl⟩,eq⟩
    exact ⟨inside,live,eq⟩
  · rintro ⟨inside,live,eq⟩
    exact ⟨_,⟨inside,live,rfl⟩,eq⟩

theorem pair_forces {limit : Nat} {q : Query} {ports : Ends} {inside : Names}
    (part : inside ∈ Bundle.withinPins q ports) (hit : inspect limit q ports inside = some false) :
    pairProposal limit q ports = some (Closure.summarized q ports (Bundle.gathered q ports) false) := by
  have choice := (blocked_exact limit q ports _).mpr ⟨inside,part,hit⟩
  simp [pairProposal,action,choice,Bundle.gathered]

theorem pair_cases {limit : Nat} {q out : Query} {ports : Ends}
    (hit : pairProposal limit q ports = some out) :
    ∃ inside ∈ Bundle.withinPins q ports, ∃ b, inspect limit q ports inside = some b ∧
      out = Closure.summarized q ports (Bundle.selectedInside inside (Bundle.gathered q ports) b) b := by
  let s := Bundle.withinPins q ports
  change action q ports s.flatten (assess limit q ports s) = some out at hit
  unfold action at hit
  split at hit
  · rename_i blockedNow
    obtain ⟨inside,part,proof⟩ := (blocked_exact limit q ports s).mp blockedNow
    exact ⟨inside,part,false,proof,(Option.some.inj hit).symm⟩
  · have gave := Closure.firstAvailable_some hit
    obtain ⟨t,use,result⟩ := List.mem_map.mp gave
    obtain ⟨inside,part,rfl⟩ := List.mem_map.mp use
    unfold feasibleProposal at result
    split at result
    · rename_i ok
      exact ⟨inside,part,true,beq_iff_eq.mp ok,(Option.some.inj result).symm⟩
    · cases result

private theorem borrowed_negative {q : Query} {ports : Ends} {inside : Names}
    (part : inside ∈ Bundle.withinPins q ports) (negative : ¬ Pinned (body q.1 inside,ports)) :
    ¬ Pinned (body q.1 (Bundle.gathered q ports),ports) := by
  rintro ⟨a,works,l,r⟩
  exact negative ⟨a,fun t ht => works t (Bundle.body_mono (Bundle.gathered_covers part) ht),l,r⟩

theorem pair_pinned {limit : Nat} {q out : Query} {ports : Ends}
    (hit : pairProposal limit q ports = some out) : Pinned out ↔ Pinned q := by
  obtain ⟨inside,part,b,proof,rfl⟩ := pair_cases hit
  cases b
  · exact Bundle.forced_pinned (Bundle.gathered_check ..) (borrowed_negative part (inspect_negative part proof).2)
  · exact BoundedFree.erase_pinned (Bundle.member_check part) (inspect_positive proof)

theorem pair_shrinks {limit : Nat} {q out : Query} {ports : Ends}
    (hit : pairProposal limit q ports = some out) : out.1.length < q.1.length := by
  obtain ⟨inside,part,b,proof,rfl⟩ := pair_cases hit
  have live := (inspect_facts proof).1
  cases b
  · apply Closure.summarized_length
    intro empty
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ live
    have inBig := Bundle.body_mono (Bundle.gathered_covers part) hr
    change body q.1 (Bundle.gathered q ports) = [] at empty
    rw [empty] at inBig
    exact List.not_mem_nil inBig
  · exact Closure.summarized_length live

def select (limit : Nat) (q : Query) : Option Query :=
  Closure.firstAvailable ((BoundedFree.portPairs q).map (pairProposal limit q))

theorem select_case {limit : Nat} {q out : Query} (hit : select limit q = some out) :
    ∃ ports ∈ BoundedFree.portPairs q, pairProposal limit q ports = some out :=
  List.mem_map.mp (Closure.firstAvailable_some hit)

theorem select_possible {limit : Nat} {q out : Query} {ports : Ends}
    (listed : ports ∈ BoundedFree.portPairs q) (hit : pairProposal limit q ports = some out) :
    ∃ result, select limit q = some result := by
  cases outcome : select limit q with
  | some result => exact ⟨result,rfl⟩
  | none =>
    have fail := (Closure.firstAvailable_none _).mp outcome _ (List.mem_map_of_mem listed)
    rw [hit] at fail
    cases fail

def step (limit : Nat) (q : Query) : Query := (select limit q).getD q

def core (limit : Nat) (q : Query) : Query := (step limit)^[q.1.length] q

theorem core_pinned (limit : Nat) (q : Query) : Pinned (core limit q) ↔ Pinned q := by
  have perStep (p : Query) : Pinned (step limit p) ↔ Pinned p := by
    cases h : select limit p with
    | none => simp [step,h]
    | some out =>
      obtain ⟨_,_,one⟩ := select_case h
      simpa [step,h] using pair_pinned one
  have it (n : Nat) : Pinned ((step limit)^[n] q) ↔ Pinned q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',perStep,ih]
  exact it _

theorem core_fixed (limit : Nat) (q : Query) : select limit (core limit q) = none := by
  have it (n : Nat) (p : Query) (bound : p.1.length ≤ n) :
      select limit ((step limit)^[n] p) = none := by
    induction n generalizing p with
    | zero =>
      change select limit p = none
      cases h : select limit p with
      | none => rfl
      | some out =>
        obtain ⟨_,_,one⟩ := select_case h
        have short := pair_shrinks one
        omega
    | succ n ih =>
      cases h : select limit p with
      | none =>
        have fixed : step limit p = p := by simp [step,h]
        rwa [Function.iterate_fixed fixed]
      | some out =>
        rw [Function.iterate_succ_apply]
        apply ih
        obtain ⟨_,_,one⟩ := select_case h
        have short := pair_shrinks one
        rw [step,h,Option.getD_some]
        omega
  exact it _ _ le_rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.BoundedPhase
