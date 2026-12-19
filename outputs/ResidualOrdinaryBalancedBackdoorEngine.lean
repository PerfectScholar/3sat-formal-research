import ResidualOrdinaryBalancedBackdoorMass

namespace CanonicalResidual.OrdinaryBalancedBackdoor

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
  (Verdict Section Cut Token value ask op sectionCode cutCode boards cutBoards invert meet tickStack readStack sectionResult)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents (combine combine_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor
  (Cover supports attempt_total)

set_option maxRecDepth 23000
set_option maxHeartbeats 9500000

def offer (s : Packet) : List Token :=
  match leaf s with
  | some b => [value (some b)]
  | none =>
    match choose s with
    | none => [value none]
    | some v => cutCode (cut s v)

def step (t : Token) : List Token :=
  t.elim (offer) (fun t => [.inr t])

def expand (xs : List Token) : List Token := xs.flatMap (step)

private theorem readStack_append (xs ys : List Token) (stk : List Verdict) :
    readStack (xs ++ ys) stk = readStack ys (readStack xs stk) :=
  List.foldl_append ..

private theorem readStack_single (t : Token) (stk : List Verdict) :
    readStack [t] stk = tickStack stk t := rfl

def program (f : Formula) : List Token :=
  expand^[f.distinctVars.length+1] (sectionCode (separate f))

def run (f : Formula) : Verdict := ((program f).foldl tickStack []).headD none

theorem expand_mass (xs : List Token) : mass (expand xs) ≤ mass xs := by
  have one (t : Token) : mass (step t) ≤ tokenWeight t := by
    cases t with
    | inr a => simp [step,mass]
    | inl s =>
      cases h : leaf s with
      | some b =>
        have cap : 1 ≤ budget s := by unfold budget; omega
        simpa [step,offer,h,mass,value,tokenWeight] using cap
      | none =>
        cases pick : choose s with
        | some v => simpa [step,offer,h,pick,tokenWeight] using cuts_mass pick
        | none =>
          have cap : 1 ≤ budget s := by unfold budget; omega
          simpa [step,offer,h,pick,mass,value,tokenWeight] using cap
  induction xs with
  | nil => simp [expand,mass]
  | cons t ts ih =>
    change mass (step t ++ expand ts) ≤ tokenWeight t + mass ts
    rw [mass_append]
    exact Nat.add_le_add (one t) ih

theorem iterate_mass (n : Nat) (xs : List Token) : mass ((expand)^[n] xs) ≤ mass xs := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (expand_mass _).trans ih

theorem program_count (f : Formula) : (program f).length ≤ rootBudget f :=
  (length_le_mass _).trans ((iterate_mass ..).trans (root_mass f))

def spec : Nat → Packet → Verdict
  | 0,_ => none
  | n+1,s =>
    (leaf s).orElse fun _ => (choose s).elim none (fun v =>
      combine (sectionResult (spec n) (cut s v).1) (sectionResult (spec n) (cut s v).2))

private theorem meet_exact {a b : Verdict} {answer : Bool} {A B : Prop}
    (left : ∀ v, a = some v → (v = true ↔ A))
    (right : ∀ v, b = some v → (v = true ↔ B))
    (found : meet a b = some answer) : answer = true ↔ A ∧ B := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    cases answer <;> simp_all [meet,invert,combine]

private theorem meet_fold_exact (f : Packet → Verdict) (bs : List Packet)
    (valid : ∀ b ∈ bs,∀ v, f b = some v → (v = true ↔ Sat b))
    {a : Verdict} {A : Prop} (start : ∀ v, a = some v → (v = true ↔ A))
    {answer : Bool} (found : bs.foldl (fun acc b => meet acc (f b)) a = some answer) :
    answer = true ↔ A ∧ ∀ b ∈ bs,Sat b := by
  induction bs generalizing a A with
  | nil =>
    simpa using start answer found
  | cons b bs ih =>
    have inner := ih (fun c hc => valid c (List.mem_cons_of_mem _ hc))
      (fun _ h => meet_exact start (valid b List.mem_cons_self) h) found
    simpa only [List.forall_mem_cons,and_assoc] using inner

theorem section_result_exact {f : Packet → Verdict} {side : Section}
    (valid : ∀ b ∈ boards side, ∀ v, f b = some v → (v = true ↔ Sat b))
    {answer : Bool} (found : sectionResult f side = some answer) :
    answer = true ↔ Fits side := by
  cases side with
  | none => cases answer <;> simp_all [sectionResult,Fits]
  | some bs =>
    have result := meet_fold_exact f bs valid (A := True) (fun v h => by simpa [eq_comm] using h)
      found
    simpa [Fits] using result

theorem spec_exact {d : Nat} {s : Packet} {answer : Bool}
    (found : spec d s = some answer) : answer = true ↔ Sat s := by
  induction d generalizing s answer with
  | zero => simp [spec] at found
  | succ d ih =>
    cases now : leaf s with
    | some b =>
      have eq : b = answer := by simpa [spec,now] using found
      exact leaf_exact (now.trans (congrArg some eq))
    | none =>
      cases choice : choose s with
      | none => simp [spec,now,choice] at found
      | some v =>
        have result : combine (sectionResult (spec d) (cut s v).1)
            (sectionResult (spec d) (cut s v).2) = some answer := by simpa [spec,now,choice] using found
        exact (combine_exact
          (fun _ found => section_result_exact (fun _ _ _ h => ih h) found)
          (fun _ found => section_result_exact (fun _ _ _ h => ih h) found)
          result).trans (cut_exact s v)

private theorem expand_append (xs ys : List Token) :
    expand (xs ++ ys) = expand xs ++ expand ys := by
  simp [expand,List.flatMap_append]

private theorem waves_append (d : Nat) (xs ys : List Token) :
    (expand)^[d] (xs ++ ys) = (expand)^[d] xs ++ (expand)^[d] ys := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Function.iterate_succ_apply',ih,expand_append]

private theorem waves_nonask (d : Nat) (t : Verdict ⊕ Bool) : (expand)^[d] [.inr t] = [.inr t] := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih]; rfl

private theorem waves_nil (d : Nat) : (expand)^[d] [] = [] := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih]; rfl

private theorem evaluate_section (d : Nat) (side : Section)
    (rec : ∀ s stk, readStack ((expand)^[d] [ask s]) stk = spec d s :: stk)
    (stk : List Verdict) :
    readStack ((expand)^[d] (sectionCode side)) stk = sectionResult (spec d) side :: stk := by
  have each (bs : List Packet) (acc : Verdict) :
      readStack ((expand)^[d] (bs.flatMap (fun b => [ask b,op false]))) (acc :: stk) =
        bs.foldl (fun a b => meet a (spec d b)) acc :: stk := by
    induction bs generalizing acc with
    | nil => simp [readStack,waves_nil]
    | cons b bs ih =>
      change readStack ((expand)^[d] ([ask b] ++ [op false] ++
        bs.flatMap (fun b => [ask b,op false]))) (acc :: stk) = _
      rw [waves_append,waves_append]
      have marker : (expand)^[d] [op false] = [op false] := waves_nonask ..
      rw [marker,readStack_append,readStack_append,readStack_single,rec]
      exact ih (meet acc (spec d b))
  cases side with
  | none =>
    unfold sectionCode sectionResult value
    rw [waves_nonask]
    rfl
  | some bs =>
    change readStack ((expand)^[d] ([value (some true)] ++ _)) stk = _
    rw [waves_append,show (expand)^[d] [value (some true)] = _ from waves_nonask ..,
      readStack_append,readStack_single]
    exact each bs (some true)

theorem read_waves (d : Nat) (s : Packet) (stk : List Verdict) :
    readStack ((expand)^[d] [ask s]) stk = spec d s :: stk := by
  induction d generalizing s stk with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    rw [show expand [ask s] = offer s by simp [expand,step,ask]]
    cases now : leaf s with
    | some b =>
      simp only [spec,offer,now,Option.orElse_some]
      rw [show (expand)^[d] [value (some b)] = _ from waves_nonask ..]
      rfl
    | none =>
      cases choice : choose s with
      | none =>
        simp only [spec,offer,now,choice,Option.orElse_none,Option.elim_none]
        rw [show (expand)^[d] [value none] = _ from waves_nonask ..]
        rfl
      | some v =>
        simp only [spec,offer,now,choice,Option.orElse_none,Option.elim_some,cutCode]
        rw [waves_append,waves_append,show (expand)^[d] [op true] = _ from waves_nonask ..]
        rw [readStack_append,readStack_append,readStack_single,evaluate_section d _ ih,evaluate_section d _ ih]
        rfl

theorem run_spec (f : Formula) : run f = sectionResult (spec (f.distinctVars.length+1)) (separate f) := by
  unfold run program
  change (readStack (expand^[f.distinctVars.length+1] (sectionCode (separate f))) []).headD none = _
  rw [evaluate_section _ _ (read_waves _) []]
  rfl

theorem run_exact {f : Formula} {b : Bool} (found : run f = some b) :
    b = true ↔ f.Satisfiable :=
  (section_result_exact (fun _ _ _ h => spec_exact h) ((run_spec f).symm.trans found)).trans (section_exact f)

inductive Covered : Packet → Prop
  | done {s : Packet} {b : Bool} : leaf s = some b → Covered s
  | split {s : Packet} {v : Nat} : choose s = some v →
      (∀ b ∈ cutBoards (cut s v), Covered b) → Covered s

private theorem section_defined {f : Packet → Verdict} {o : Section}
    (known : ∀ b ∈ boards o, ∃ v,f b = some v) : ∃ answer,sectionResult f o = some answer := by
  have each (bs : List Packet) (available : ∀ b ∈ bs,∃ v,f b = some v) (a : Bool) :
      ∃ value,bs.foldl (fun acc b => meet acc (f b)) (some a) = some value := by
    induction bs generalizing a with
    | nil => exact ⟨a,rfl⟩
    | cons b bs ih =>
      obtain ⟨v,picked⟩ := available b List.mem_cons_self
      have step : meet (some a) (f b) = some (a && v) := by rw [picked]; cases a <;> cases v <;> rfl
      change ∃ value,bs.foldl (fun acc b => meet acc (f b)) (meet (some a) (f b)) = some value
      rw [step]
      exact ih (fun c hc => available c (List.mem_cons_of_mem _ hc)) _
  cases o with
  | none => exact ⟨false,rfl⟩
  | some bs => exact each bs known true

theorem spec_total {s : Packet} (covered : Covered s) {d : Nat} (enough : size s < d) :
    ∃ answer, spec d s = some answer := by
  induction covered generalizing d with
  | @done s b found =>
    cases d with
    | zero => omega
    | succ d => exact ⟨b,by simp [spec,found]⟩
  | @split s v pick kb ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases present : leaf s with
      | some b => exact ⟨b,by simp [spec,present]⟩
      | none =>
        have children (b : Packet) (used : b ∈ cutBoards (cut s v)) : ∃ v,spec d b = some v := by
          have smaller := chosen_smaller pick used
          exact ih b used (by omega)
        obtain ⟨a,left⟩ := section_defined (o := (cut s v).1) (fun b h => children b (List.mem_append_left _ h))
        obtain ⟨b,right⟩ := section_defined (o := (cut s v).2) (fun b h => children b (List.mem_append_right _ h))
        refine ⟨a || b,?_⟩
        simp only [spec,present,pick,Option.orElse_none,Option.elim_some,left,right]
        cases a <;> cases b <;> rfl

theorem run_total {f : Formula} (covered : ∀ b ∈ boards (separate f),Covered b) :
    ∃ answer, run f = some answer := by
  rw [run_spec]
  refine section_defined (fun b used => spec_total (covered b used) ?_)
  have cap := part_small used
  omega

theorem Covered.of_backdoor {f : Formula} (width : ∀ r ∈ f,r.length ≤ 3)
    (found : ∃ xs, Cover (supports f) xs ∧ xs.length ≤ CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor.budget f) :
    Covered (packet f) := by
  obtain ⟨answer,known⟩ := attempt_total width found
  exact .done known

#print axioms expand_mass
#print axioms program_count
#print axioms spec_exact
#print axioms read_waves
#print axioms run_exact
#print axioms run_total
#print axioms Covered.of_backdoor

end CanonicalResidual.OrdinaryBalancedBackdoor
