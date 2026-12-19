import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBundleNative
import ResidualConsequenceClosure
import ResidualUniformAutarkyRecoveryNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.BoundedFree

open SignedSharing (Form Source)
open Cslib.Logic.PL (Clause)

abbrev Trial := Form × Ends × Names

def trialAssignment (p : Ends) (keys : Names) (word : List Bool) : Nat → Bool :=
  UniformAutarky.read ((p.1,true) :: (p.2,false) :: keys.zip word)

theorem read_cons (xs : Clause Nat) (v w : Nat) (b : Bool) :
    UniformAutarky.read ((w,b) :: xs) v = if w = v then b else UniformAutarky.read xs v := by
  by_cases h : w = v <;> simp [UniformAutarky.read,h]

theorem read_zip (keys : Names) (a : Nat → Bool) {x : Nat} (live : x ∈ keys) :
    UniformAutarky.read (keys.zip (keys.map a)) x = a x := by
  induction keys with
  | nil => cases live
  | cons v tail ih =>
    by_cases h : v = x
    · subst v
      simp [read_cons]
    · have later := (List.mem_cons.mp live).resolve_left (Ne.symm h)
      simpa [read_cons,h] using ih later

def trial (t : Trial) (word : List Bool) : Bool :=
  t.1.all fun r => rowEval r (trialAssignment t.2.1 t.2.2 word)

def oppositeTest (limit : Nat) (t : Trial) : Bool :=
  (ConsequenceClosure.shortWords [false,true] limit).any (trial t)

theorem trial_count (limit : Nat) :
    (ConsequenceClosure.shortWords [false,true] limit).length + 1 = 2^(limit+1) := by
  induction limit with
  | zero => rfl
  | succ n ih =>
    rw [ConsequenceClosure.length_shortWords_succ,Nat.pow_succ,← ih]
    simp only [List.length_cons,List.length_nil]
    omega

theorem oppositeTest_sound {limit : Nat} {t : Trial} (different : t.2.1.1 ≠ t.2.1.2)
    (hit : oppositeTest limit t = true) : Pinned (t.1,t.2.1) := by
  obtain ⟨word,_,yes⟩ := List.any_eq_true.mp hit
  refine ⟨trialAssignment t.2.1 t.2.2 word,fun r hr => (rowEval_exact ..).mp (List.all_eq_true.mp yes r hr),?_,?_⟩
  · simp [trialAssignment,read_cons]
  · simp [trialAssignment,read_cons,different]

theorem oppositeTest_complete {limit : Nat} {t : Trial} (different : t.2.1.1 ≠ t.2.1.2)
    (small : t.2.2.length ≤ limit)
    (closed : ∀ r ∈ t.1, ∀ x ∈ Pivot.rowNames r, x ∈ t.2.2 ∨ x = t.2.1.1 ∨ x = t.2.1.2)
    (hit : Pinned (t.1,t.2.1)) : oppositeTest limit t = true := by
  obtain ⟨a,works,left,right⟩ := hit
  let word := t.2.2.map a
  refine List.any_eq_true.mpr ⟨word,ConsequenceClosure.mem_shortWords.mpr ⟨by simpa [word],?_⟩,?_⟩
  · intro b _
    cases b <;> simp
  · apply List.all_eq_true.mpr
    intro r hr
    apply (rowEval_exact ..).mpr
    refine (row_congr (b := a) ?_).mpr (works r hr)
    intro x hx
    by_cases l : x = t.2.1.1
    · subst x
      simpa [trialAssignment,read_cons] using left.symm
    by_cases rP : x = t.2.1.2
    · subst x
      simpa [trialAssignment,read_cons,different] using right.symm
    have live := (closed r hr x hx).resolve_right (fun h => h.elim l rP)
    simpa [trialAssignment,read_cons,Ne.symm l,Ne.symm rP,word] using read_zip t.2.2 a live

def freeTest (limit : Nat) (t : Trial) : Bool :=
  (t.2.1.1 == t.2.1.2) || oppositeTest limit t

theorem freeTest_extends {limit : Nat} {t : Trial} (found : freeTest limit t = true) (b : Nat → Bool) :
    ∃ a, Source t.1 a ∧ a t.2.1.1 = b t.2.1.1 ∧ a t.2.1.2 = b t.2.1.2 := by
  apply (boundary_exact ..).mpr
  by_cases same : t.2.1.1 = t.2.1.2
  · exact .inl (congrArg b same)
  · have known : oppositeTest limit t = true := by simpa [freeTest,same] using found
    exact .inr (oppositeTest_sound same known)

theorem erase_pinned {q : Query} {p : Ends} {inside : Names}
    (safe : checkRegion q p inside = true)
    (free : ∀ b : Nat → Bool, ∃ a, Source (body q.1 inside) a ∧ a p.1 = b p.1 ∧ a p.2 = b p.2) :
    Pinned (Closure.summarized q p inside true) ↔ Pinned q := by
  change Pinned (exterior q.1 inside,q.2) ↔ Pinned q
  obtain ⟨left,right,first,second,closed⟩ := (checkRegion_exact ..).mp safe
  constructor
  · rintro ⟨b,works,pin₁,pin₂⟩
    obtain ⟨localModel,yes,lo,hi⟩ := free b
    let a (x : Nat) := if x ∈ inside then localModel x else b x
    have off (x : Nat) (h : x ∉ inside) : a x = b x := by simp [a,h]
    refine ⟨a,fun r hr => ?_,(off _ first).trans pin₁,(off _ second).trans pin₂⟩
    cases h : touches inside r
    · apply (row_congr (b := b) ?_).mpr (works r (List.mem_filter.mpr ⟨hr,by simp [h]⟩))
      intro x hx
      exact off x (fun insideX => Bool.noConfusion (h.symm.trans ((touches_exact ..).mpr ⟨x,hx,insideX⟩)))
    · have here : r ∈ body q.1 inside := List.mem_filter.mpr ⟨hr,h⟩
      apply (row_congr (b := localModel) ?_).mpr (yes r here)
      intro x hx
      rcases closed r here x hx with live | rfl | rfl
      · simp [a,live]
      · exact (off _ left).trans lo.symm
      · exact (off _ right).trans hi.symm
  · rintro ⟨a,works,lo,hi⟩
    exact ⟨a,fun r hr => works r (List.mem_filter.mp hr).1,lo,hi⟩

def proposal (limit : Nat) (q : Query) (p : Ends) (inside : Names) : Option Query :=
  let rows := body q.1 inside
  let keys := inside.dedup
  if !rows.isEmpty && (Decidable.decide (keys.length ≤ limit) && freeTest limit (rows,p,keys)) then
    some (Closure.summarized q p inside true) else none

theorem proposal_result {limit : Nat} {q out : Query} {p : Ends} {inside : Names}
    (hit : proposal limit q p inside = some out) :
    body q.1 inside ≠ [] ∧ freeTest limit (body q.1 inside,p,inside.dedup) = true ∧
      out = Closure.summarized q p inside true := by
  unfold proposal at hit
  dsimp only at hit
  split at hit
  · rename_i pass
    have parts := Bool.and_eq_true_iff.mp pass
    exact ⟨by simpa using parts.1,(Bool.and_eq_true_iff.mp parts.2).2,(Option.some.inj hit).symm⟩
  · cases hit

theorem proposal_hit {limit : Nat} {q : Query} {p : Ends} {inside : Names}
    (nonempty : body q.1 inside ≠ []) (small : inside.dedup.length ≤ limit)
    (known : p.1 = p.2 ∨ Pinned (body q.1 inside,p))
    (closed : Closed q.1 p inside) :
    proposal limit q p inside = some (Closure.summarized q p inside true) := by
  have test : freeTest limit (body q.1 inside,p,inside.dedup) = true := by
    by_cases same : p.1 = p.2
    · simp [freeTest,same]
    · have ok := oppositeTest_complete (t := (body q.1 inside,p,inside.dedup)) same small
        (fun r hr x hx => (closed r hr x hx).imp List.mem_dedup.mpr id) (known.resolve_left same)
      simp [freeTest,ok]
  simp [proposal,nonempty,small,test]

def portPairs (q : Query) : List Ends :=
  (Closure.keys q).flatMap fun a => (Closure.keys q).map fun b => (a,b)

theorem portPairs_exact {q : Query} {p : Ends} :
    p ∈ portPairs q ↔ p.1 ∈ Closure.keys q ∧ p.2 ∈ Closure.keys q := by
  rcases p with ⟨a,b⟩
  constructor
  · intro used
    obtain ⟨x,hx,entry⟩ := List.mem_flatMap.mp used
    obtain ⟨y,hy,same⟩ := List.mem_map.mp entry
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨hx,hy⟩
  · rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨a,x,List.mem_map_of_mem y⟩

def pairProposal (limit : Nat) (q : Query) (p : Ends) : Option Query :=
  Closure.firstAvailable ((Bundle.withinPins q p).map (proposal limit q p))

def select (limit : Nat) (q : Query) : Option Query :=
  Closure.firstAvailable ((portPairs q).map (pairProposal limit q))

theorem selected_scope {limit : Nat} {q out : Query} (hit : select limit q = some out) :
    ∃ p ∈ portPairs q, ∃ inside ∈ Bundle.withinPins q p, proposal limit q p inside = some out := by
  obtain ⟨p,present,hp⟩ := List.mem_map.mp (Closure.firstAvailable_some hit)
  obtain ⟨inside,allowed,hi⟩ := List.mem_map.mp (Closure.firstAvailable_some hp)
  exact ⟨p,present,inside,allowed,hi⟩

theorem select_possible {limit : Nat} {q out : Query} {p : Ends} {inside : Names}
    (ports : p ∈ portPairs q) (scope : inside ∈ Bundle.withinPins q p)
    (hit : proposal limit q p inside = some out) : ∃ result, select limit q = some result := by
  cases h : select limit q with
  | some result => exact ⟨result,rfl⟩
  | none =>
    have pairNone := (Closure.firstAvailable_none _).mp h _ (List.mem_map_of_mem ports)
    have proposalNone := (Closure.firstAvailable_none _).mp pairNone _ (List.mem_map_of_mem scope)
    rw [hit] at proposalNone
    cases proposalNone

theorem select_pinned {limit : Nat} {q out : Query} (hit : select limit q = some out) :
    Pinned out ↔ Pinned q := by
  obtain ⟨p,_,inside,allowed,proposalHit⟩ := selected_scope hit
  obtain ⟨_,free,rfl⟩ := proposal_result proposalHit
  exact erase_pinned (Bundle.member_check allowed) (freeTest_extends free)

theorem select_sublist {limit : Nat} {q out : Query} (hit : select limit q = some out) :
    out.1.Sublist q.1 ∧ out.2 = q.2 := by
  obtain ⟨_,_,inside,_,proposalHit⟩ := selected_scope hit
  obtain ⟨_,_,rfl⟩ := proposal_result proposalHit
  exact ⟨Closure.exterior_sublist _ inside,rfl⟩

theorem select_shrinks {limit : Nat} {q out : Query} (hit : select limit q = some out) :
    out.1.length < q.1.length := by
  obtain ⟨_,_,_,_,proposalHit⟩ := selected_scope hit
  obtain ⟨nonempty,_,rfl⟩ := proposal_result proposalHit
  exact Closure.summarized_length nonempty

def step (limit : Nat) (q : Query) : Query := (select limit q).getD q

def core (limit : Nat) (q : Query) : Query := (step limit)^[q.1.length] q

theorem core_spec (limit : Nat) (q : Query) :
    (Pinned (core limit q) ↔ Pinned q) ∧ (core limit q).1.Sublist q.1 ∧ (core limit q).2 = q.2 := by
  have one (p : Query) : (Pinned (step limit p) ↔ Pinned p) ∧
      (step limit p).1.Sublist p.1 ∧ (step limit p).2 = p.2 := by
    cases h : select limit p with
    | none => simp [step,h]
    | some chosen => simpa only [step,h,Option.getD_some] using ⟨select_pinned h,select_sublist h⟩
  have iter (n : Nat) : (Pinned ((step limit)^[n] q) ↔ Pinned q) ∧
      (((step limit)^[n] q).1).Sublist q.1 ∧ ((step limit)^[n] q).2 = q.2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have now := one ((step limit)^[n] q)
      exact ⟨now.1.trans ih.1,now.2.1.trans ih.2.1,now.2.2.trans ih.2.2⟩
  exact iter _

theorem core_fixed (limit : Nat) (q : Query) : select limit (core limit q) = none := by
  have it (n : Nat) (p : Query) (bound : p.1.length ≤ n) :
      select limit ((step limit)^[n] p) = none := by
    induction n generalizing p with
    | zero =>
      change select limit p = none
      cases h : select limit p with
      | none => rfl
      | some out => have short := select_shrinks h; omega
    | succ n ih =>
      cases h : select limit p with
      | none =>
        have fixed : step limit p = p := by simp [step,h]
        rwa [Function.iterate_fixed fixed]
      | some out =>
        rw [Function.iterate_succ_apply]
        apply ih
        have short := select_shrinks h
        rw [step,h,Option.getD_some]
        omega
  exact it _ _ le_rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.BoundedFree
