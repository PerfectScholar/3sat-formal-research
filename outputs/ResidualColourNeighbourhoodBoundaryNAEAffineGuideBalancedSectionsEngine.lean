import ResidualColourNeighbourhoodBoundaryNAEAffineGuideBalancedSectionsHalving

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open ConditionedComponents (leaf leaf_exact combine combine_exact)

set_option maxRecDepth 22500
set_option maxHeartbeats 11000000

def invert (b : Verdict) : Verdict := b.map (!·)
def meet (a b : Verdict) : Verdict := invert (combine (invert a) (invert b))

def offer (k : Nat) (s : Board) : List Token :=
  match leaf k s with
  | some b => [value (some b)]
  | none =>
    match choose s with
    | none => [value none]
    | some v => cutCode (cutFor s v)

def step (k : Nat) (t : Token) : List Token :=
  t.elim (offer k) (fun t => [.inr t])

def expand (k : Nat) (xs : List Token) : List Token := xs.flatMap (step k)

def tickStack (stack : List Verdict) (t : Token) : List Verdict :=
  match t with
  | .inl _ => none :: stack
  | .inr (.inl v) => v :: stack
  | .inr (.inr disjoin) =>
    let left := stack.tail.headD none
    let right := stack.headD none
    (if disjoin then combine left right else meet left right) :: stack.tail.tail

def readStack (xs : List Token) (stack : List Verdict) : List Verdict := xs.foldl tickStack stack

private theorem readStack_append (xs ys : List Token) (stk : List Verdict) :
    readStack (xs ++ ys) stk = readStack ys (readStack xs stk) :=
  List.foldl_append ..

private theorem readStack_single (t : Token) (stk : List Verdict) :
    readStack [t] stk = tickStack stk t := rfl

def program (k : Nat) (s : Board) : List Token := (expand k)^[s.2.length+1] [ask s]

def run (k : Nat) (s : Board) : Verdict := ((program k s).foldl tickStack []).headD none

theorem length_le_mass (xs : List Token) : xs.length ≤ mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons t ts ih =>
    have lower : 1 ≤ tokenWeight t := by
      cases t
      · simp [tokenWeight,weight]
        omega
      · exact le_rfl
    change ts.length+1 ≤ tokenWeight t + mass ts
    omega

theorem expand_mass (k : Nat) (xs : List Token) : mass (expand k xs) ≤ mass xs := by
  have one (t : Token) : mass (step k t) ≤ tokenWeight t := by
    cases t with
    | inr a => simp [step,mass]
    | inl s =>
      cases h : leaf k s with
      | some b =>
        have cap : 1 ≤ weight s := by unfold weight; omega
        simpa [step,offer,h,mass,value,tokenWeight] using cap
      | none =>
        cases pick : choose s with
        | some v => simpa [step,offer,h,pick,tokenWeight] using (choose_spec pick).2.2
        | none =>
          have cap : 1 ≤ weight s := by unfold weight; omega
          simpa [step,offer,h,pick,mass,value,tokenWeight] using cap
  induction xs with
  | nil => simp [expand,mass]
  | cons t ts ih =>
    change mass (step k t ++ expand k ts) ≤ tokenWeight t + mass ts
    rw [mass_append]
    exact Nat.add_le_add (one t) ih

theorem iterate_mass (k n : Nat) (xs : List Token) : mass ((expand k)^[n] xs) ≤ mass xs := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (expand_mass _ _).trans ih

theorem program_count (k : Nat) (s : Board) : (program k s).length ≤ weight s :=
  (length_le_mass _).trans ((iterate_mass ..).trans_eq (by simp [mass,ask,tokenWeight]))

def sectionResult (f : Board → Verdict) : Section → Verdict
  | none => some false
  | some bs => bs.foldl (fun a b => meet a (f b)) (some true)

def spec (k : Nat) : Nat → Board → Verdict
  | 0,_ => none
  | n+1,s =>
    (leaf k s).orElse fun _ => (choose s).elim none (fun v =>
      combine (sectionResult (spec k n) (cutFor s v).1) (sectionResult (spec k n) (cutFor s v).2))

private theorem meet_exact {a b : Verdict} {answer : Bool} {A B : Prop}
    (left : ∀ v, a = some v → (v = true ↔ A))
    (right : ∀ v, b = some v → (v = true ↔ B))
    (found : meet a b = some answer) : answer = true ↔ A ∧ B := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    cases answer <;> simp_all [meet,invert,combine]

private theorem meet_fold_exact (f : Board → Verdict) (bs : List Board)
    (valid : ∀ b ∈ bs,∀ v, f b = some v → (v = true ↔ BoardSat b))
    {a : Verdict} {A : Prop} (start : ∀ v, a = some v → (v = true ↔ A))
    {answer : Bool} (found : bs.foldl (fun acc b => meet acc (f b)) a = some answer) :
    answer = true ↔ A ∧ ∀ b ∈ bs,BoardSat b := by
  induction bs generalizing a A with
  | nil =>
    simpa using start answer found
  | cons b bs ih =>
    have inner := ih (fun c hc => valid c (List.mem_cons_of_mem _ hc))
      (fun _ h => meet_exact start (valid b List.mem_cons_self) h) found
    simpa only [List.forall_mem_cons,and_assoc] using inner

theorem section_result_exact {f : Board → Verdict} {side : Section}
    (valid : ∀ b ∈ boards side, ∀ v, f b = some v → (v = true ↔ BoardSat b))
    {answer : Bool} (found : sectionResult f side = some answer) :
    answer = true ↔ SectionSat side := by
  cases side with
  | none => cases answer <;> simp_all [sectionResult,SectionSat]
  | some bs =>
    have result := meet_fold_exact f bs valid (A := True) (fun v h => by simpa [eq_comm] using h)
      found
    simpa [SectionSat] using result

theorem spec_exact {k d : Nat} {s : Board} (valid : Valid s) {answer : Bool}
    (found : spec k d s = some answer) : answer = true ↔ BoardSat s := by
  induction d generalizing s answer with
  | zero => simp [spec] at found
  | succ d ih =>
    cases now : leaf k s with
    | some b =>
      have eq : b = answer := by simpa [spec,now] using found
      exact leaf_exact valid.1 valid.2 (now.trans (congrArg some eq))
    | none =>
      cases choice : choose s with
      | none => simp [spec,now,choice] at found
      | some v =>
        have result : combine (sectionResult (spec k d) (cutFor s v).1)
            (sectionResult (spec k d) (cutFor s v).2) = some answer := by simpa [spec,now,choice] using found
        exact (combine_exact
          (fun _ found => section_result_exact (fun b here _ h => ih (cut_valid valid (List.mem_append_left _ here)) h) found)
          (fun _ found => section_result_exact (fun b here _ h => ih (cut_valid valid (List.mem_append_right _ here)) h) found)
          result).trans (cut_exact valid v)

private theorem expand_append (k : Nat) (xs ys : List Token) :
    expand k (xs ++ ys) = expand k xs ++ expand k ys := by
  simp [expand,List.flatMap_append]

private theorem waves_append (k d : Nat) (xs ys : List Token) :
    (expand k)^[d] (xs ++ ys) = (expand k)^[d] xs ++ (expand k)^[d] ys := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Function.iterate_succ_apply',ih,expand_append]

private theorem waves_nonask (k d : Nat) (t : Verdict ⊕ Bool) : (expand k)^[d] [.inr t] = [.inr t] := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih]; rfl

private theorem waves_nil (k d : Nat) : (expand k)^[d] [] = [] := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih]; rfl

private theorem evaluate_section (k d : Nat) (side : Section)
    (rec : ∀ s stk, readStack ((expand k)^[d] [ask s]) stk = spec k d s :: stk)
    (stk : List Verdict) :
    readStack ((expand k)^[d] (sectionCode side)) stk = sectionResult (spec k d) side :: stk := by
  have each (bs : List Board) (acc : Verdict) :
      readStack ((expand k)^[d] (bs.flatMap (fun b => [ask b,op false]))) (acc :: stk) =
        bs.foldl (fun a b => meet a (spec k d b)) acc :: stk := by
    induction bs generalizing acc with
    | nil => simp [readStack,waves_nil]
    | cons b bs ih =>
      change readStack ((expand k)^[d] ([ask b] ++ [op false] ++
        bs.flatMap (fun b => [ask b,op false]))) (acc :: stk) = _
      rw [waves_append,waves_append]
      have marker : (expand k)^[d] [op false] = [op false] := waves_nonask ..
      rw [marker,readStack_append,readStack_append,readStack_single,rec]
      exact ih (meet acc (spec k d b))
  cases side with
  | none =>
    unfold sectionCode sectionResult value
    rw [waves_nonask]
    rfl
  | some bs =>
    change readStack ((expand k)^[d] ([value (some true)] ++ _)) stk = _
    rw [waves_append,show (expand k)^[d] [value (some true)] = _ from waves_nonask ..,
      readStack_append,readStack_single]
    exact each bs (some true)

theorem read_waves (k d : Nat) (s : Board) (stk : List Verdict) :
    readStack ((expand k)^[d] [ask s]) stk = spec k d s :: stk := by
  induction d generalizing s stk with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    rw [show expand k [ask s] = offer k s by simp [expand,step,ask]]
    cases now : leaf k s with
    | some b =>
      simp only [spec,offer,now,Option.orElse_some]
      rw [show (expand k)^[d] [value (some b)] = _ from waves_nonask ..]
      rfl
    | none =>
      cases choice : choose s with
      | none =>
        simp only [spec,offer,now,choice,Option.orElse_none,Option.elim_none]
        rw [show (expand k)^[d] [value none] = _ from waves_nonask ..]
        rfl
      | some v =>
        simp only [spec,offer,now,choice,Option.orElse_none,Option.elim_some,cutCode]
        rw [waves_append,waves_append,show (expand k)^[d] [op true] = _ from waves_nonask ..]
        rw [readStack_append,readStack_append,readStack_single,evaluate_section k d _ ih,evaluate_section k d _ ih]
        rfl

theorem run_spec (k : Nat) (s : Board) : run k s = spec k (s.2.length+1) s := by
  unfold run program
  change (readStack ((expand k)^[s.2.length+1] [ask s]) []).headD none = _
  rw [read_waves]
  rfl

theorem run_exact {k : Nat} {s : Board} (valid : Valid s) {b : Bool} (found : run k s = some b) :
    b = true ↔ BoardSat s :=
  spec_exact valid ((run_spec k s).symm.trans found)


inductive Covered (k : Nat) : Board → Prop
  | done {s : Board} {b : Bool} : leaf k s = some b → Covered k s
  | split {s : Board} {v : Nat} : choose s = some v →
      (∀ b ∈ cutBoards (cutFor s v), Covered k b) → Covered k s

private theorem section_defined {f : Board → Verdict} {o : Section}
    (known : ∀ b ∈ boards o, ∃ v,f b = some v) : ∃ answer,sectionResult f o = some answer := by
  have each (bs : List Board) (available : ∀ b ∈ bs,∃ v,f b = some v) (a : Bool) :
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

private theorem chosen_smaller {s : Board} {v : Nat} {b : Board} (pick : choose s = some v)
    (listed : b ∈ cutBoards (cutFor s v)) : b.2.length < s.2.length := by
  obtain ⟨used,half,_⟩ := choose_spec pick
  have positive : 0 < s.2.length := by
    obtain ⟨r,hr,_,_⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
    exact List.length_pos_of_mem hr
  have small := half b listed
  omega

theorem spec_total {k : Nat} {s : Board} (covered : Covered k s) {d : Nat} (enough : s.2.length < d) :
    ∃ answer, spec k d s = some answer := by
  induction covered generalizing d with
  | @done s b found =>
    cases d with
    | zero => omega
    | succ d => exact ⟨b,by simp [spec,found]⟩
  | @split s v pick kb ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases present : leaf k s with
      | some b => exact ⟨b,by simp [spec,present]⟩
      | none =>
        have children (b : Board) (used : b ∈ cutBoards (cutFor s v)) : ∃ v,spec k d b = some v := by
          have smaller := chosen_smaller pick used
          exact ih b used (by omega)
        obtain ⟨a,left⟩ := section_defined (o := (cutFor s v).1) (fun b h => children b (List.mem_append_left _ h))
        obtain ⟨b,right⟩ := section_defined (o := (cutFor s v).2) (fun b h => children b (List.mem_append_right _ h))
        refine ⟨a || b,?_⟩
        simp only [spec,present,pick,Option.orElse_none,Option.elim_some,left,right]
        cases a <;> cases b <;> rfl

theorem run_total {k : Nat} {s : Board} (covered : Covered k s) : ∃ answer, run k s = some answer := by
  rw [run_spec]
  exact spec_total covered (by omega)

#print axioms expand_mass
#print axioms program_count
#print axioms spec_exact
#print axioms read_waves
#print axioms run_exact
#print axioms run_total

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
