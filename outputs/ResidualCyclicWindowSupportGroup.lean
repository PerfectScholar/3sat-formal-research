import ResidualCyclicWindowExceptionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (proposed cycleProbe)

set_option maxRecDepth 22500
set_option maxHeartbeats 11000000

abbrev Scope := Nat × Nat × Nat
abbrev GroupJob := Scope × Formula × Formula

def scopeNames (key : Scope) : List Nat := [key.1,key.2.1,key.2.2]

def supportedBy (xs : List Nat) (row : Clause Nat) : Bool :=
  row.all (fun l => xs.contains l.1)

def onScope (key : Scope) (row : Clause Nat) : Bool := supportedBy (scopeNames key) row

def groupSplit (f : Formula) (key : Scope) : GroupJob :=
  (key,f.filter (onScope key),f.filter (fun r => !(onScope key r)))

def scopeValue (key : Scope) (bits : State) (v : Nat) : Bool :=
  if v = key.1 then bits.1 else if v = key.2.1 then bits.2.1 else bits.2.2

def pinValue (key : Scope) (bits : State) (v : Nat) : Literal Nat :=
  (v,scopeValue key bits v)

def restrictBank (l : Literal Nat) (bank : Bank) : Bank :=
  bank.map (fun entry => (entry.1,filterUnit l entry))

def acceptsPins (bank : Bank) (pins : Clause Nat) : Bool :=
  let code := (pins.foldr restrictBank bank).map Prod.snd
  states.any (follows code)

def acceptsScope (bank : Bank) (key : Scope) (bits : State) : Bool :=
  acceptsPins bank ((scopeNames key).map (pinValue key bits))

def allowedScope (key : Scope) (extra : Formula) : List State :=
  states.filter (fun bits => extra.eval (scopeValue key bits))

def inspectGroup (job : GroupJob) (order : List Nat) : Option Bool :=
  if valid job.2.2 order then
    let allowed := allowedScope job.1 job.2.1
    let bank := prepare job.2.2 order
    some (allowed.any (acceptsScope bank job.1))
  else none

def recoverGroup (job : GroupJob) : Option Bool :=
  (proposed job.2.2).findSome? (inspectGroup job)

def scopeKeys (xs : List Nat) : List Scope :=
  xs.flatMap (fun u => xs.flatMap (fun v => xs.map (fun w => (u,v,w))))

def groupProbe (f : Formula) : Option Bool :=
  (scopeKeys f.distinctVars).findSome? (fun key => recoverGroup (groupSplit f key))

private theorem restrict_prepared (l : Literal Nat) (f : Formula) (order : List Nat) :
    restrictBank l (prepare f order) = prepare ([l] :: f) order := by
  simp only [restrictBank,prepare,List.map_map]
  exact List.map_congr_left (fun q _ => congrArg (q, ·) (patch_table f q l))

private theorem restrict_outside (l : Literal Nat) (f : Formula) {order : List Nat}
    (fresh : l.1 ∉ order) : restrictBank l (prepare f order) = prepare f order := by
  simp only [restrictBank,prepare,List.map_map]
  apply List.map_congr_left
  intro q used
  have absent : (names q).contains l.1 = false :=
    Bool.eq_false_of_not_eq_true (fun on => fresh (bag_names_mem used (List.contains_iff_mem.mp on)))
  change (q,filterUnit l (q,table f q)) = (q,table f q)
  simp only [filterUnit,absent,Bool.false_eq_true,ite_false]

private def withUnits (f : Formula) (pins : Clause Nat) : Formula :=
  (pins.map (fun l => [l])) ++ f

private theorem restrict_many (pins : Clause Nat) (f : Formula) (order : List Nat) :
    pins.foldr restrictBank (prepare f order) =
      prepare (withUnits f (pins.filter (fun l => order.contains l.1))) order := by
  induction pins with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldr_cons,ih]
    by_cases on : l.1 ∈ order
    · simp only [List.filter_cons,List.contains_iff_mem.mpr on,ite_true]
      exact restrict_prepared l _ order
    · have absent : order.contains l.1 = false := Bool.eq_false_of_not_eq_true
        (fun used => on (List.contains_iff_mem.mp used))
      simp only [List.filter_cons,absent,Bool.false_eq_true,ite_false]
      exact restrict_outside l _ on

private theorem prepare_tables (f : Formula) (order : List Nat) :
    (prepare f order).map Prod.snd = compile f order := by
  simp only [prepare,compile,List.map_map]
  rfl

private theorem valid_units {f : Formula} {order : List Nat} (ready : valid f order = true)
    (pins : Clause Nat) (allPresent : ∀ l ∈ pins, l.1 ∈ order) :
    valid (withUnits f pins) order = true := by
  induction pins with
  | nil => exact ready
  | cons l tail ih =>
    exact valid_unit (ih (fun k used => allPresent k (List.mem_cons_of_mem _ used)))
      (allPresent l List.mem_cons_self)

private theorem withUnits_values (f : Formula) (pins : Clause Nat) (a : Nat → Bool) :
    (withUnits f pins).eval a = true ↔ f.eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2 := by
  induction pins with
  | nil => simp [withUnits]
  | cons l tail ih =>
    change Clause.eval a [l] && (withUnits f tail).eval a = true ↔ _
    simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,beq_iff_eq,Bool.and_eq_true,ih,
      List.forall_mem_cons,decide_eq_true_eq]
    tauto

theorem acceptsPins_exact {f : Formula} {order : List Nat} (ready : valid f order = true)
    (pins : Clause Nat) :
    acceptsPins (prepare f order) pins = true ↔
      ∃ a : Nat → Bool, f.eval a = true ∧ ∀ l ∈ pins, l.1 ∈ order → a l.1 = l.2 := by
  let live := pins.filter (fun l => order.contains l.1)
  have marks : ∀ l ∈ live, l.1 ∈ order :=
    fun _ used => List.contains_iff_mem.mp (List.mem_filter.mp used).2
  have filtered (a : Nat → Bool) : (∀ l ∈ live, a l.1 = l.2) ↔
      ∀ l ∈ pins, l.1 ∈ order → a l.1 = l.2 := by
    constructor
    · intro equal l used seen
      exact equal l (List.mem_filter.mpr ⟨used,List.contains_iff_mem.mpr seen⟩)
    · intro equal l used
      obtain ⟨inPins,present⟩ := List.mem_filter.mp used
      exact equal l inPins (List.contains_iff_mem.mp present)
  change states.any (follows ((pins.foldr restrictBank (prepare f order)).map Prod.snd)) = true ↔ _
  rw [restrict_many,prepare_tables]
  exact (exhaust_exact (valid_units ready live marks)).trans
    (exists_congr (fun a => (withUnits_values f live a).trans (and_congr_right (fun _ => filtered a))))

theorem acceptsScope_exact {f : Formula} {order : List Nat} (ready : valid f order = true)
    (key : Scope) (bits : State) :
    acceptsScope (prepare f order) key bits = true ↔
      ∃ a : Nat → Bool, f.eval a = true ∧
        ∀ v ∈ scopeNames key, v ∈ order → a v = scopeValue key bits v := by
  rw [acceptsScope,acceptsPins_exact ready]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  constructor
  · intro equal v hv seen
    exact equal (pinValue key bits v) (List.mem_map_of_mem hv) seen
  · intro equal l used seen
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact equal v hv seen

private def inputBits (key : Scope) (a : Nat → Bool) : State :=
  (a key.1,a key.2.1,a key.2.2)

private theorem inputBits_value {key : Scope} (a : Nat → Bool) {v : Nat} (used : v ∈ scopeNames key) :
    scopeValue key (inputBits key a) v = a v := by
  simp only [scopeNames,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · simp [scopeValue,inputBits]
  · simp only [scopeValue,inputBits,ite_true]
    split
    · rename_i h
      exact congrArg a h.symm
    · rfl
  · simp only [scopeValue,inputBits]
    split
    · rename_i h
      exact congrArg a h.symm
    · split
      · rename_i h
        exact congrArg a h.symm
      · rfl

private def Fits (key : Scope) (g : Formula) : Prop :=
  ∀ r ∈ g, onScope key r = true

private theorem scope_eval_congr {key : Scope} {g : Formula} (fit : Fits key g)
    {a b : Nat → Bool} (agree : ∀ v ∈ scopeNames key, a v = b v) : g.eval a = g.eval b := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp hv
  exact agree v (List.contains_iff_mem.mp (List.all_eq_true.mp (fit r hr) (v,s) hs))

theorem shared_group_exact {key : Scope} {f g : Formula} {order : List Nat}
    (ready : valid f order = true) (fit : Fits key g) :
    (allowedScope key g).any (acceptsScope (prepare f order) key) = true ↔
      CNF.Satisfiable (g ++ f) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨bits,localTest,pass⟩
    obtain ⟨_,localResult⟩ := List.mem_filter.mp localTest
    obtain ⟨a,model,labels⟩ := (acceptsScope_exact ready key bits).mp pass
    let b (v : Nat) := if v ∈ scopeNames key then scopeValue key bits v else a v
    have localYes : g.eval b = true := by
      rw [scope_eval_congr (a := b) (b := scopeValue key bits) fit (fun v hv => by simp [b,hv])]
      exact localResult
    have coreYes : f.eval b = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      rw [Clause.eval_congr (fun l hl => ?_)]
      · exact (CNF.eval_eq_true_iff ..).mp model r hr
      · by_cases seen : l.1 ∈ scopeNames key
        · simp [b,seen,labels _ seen (covered_name ready hr hl)]
        · simp [b,seen]
    exact ⟨b,by rw [CNF.eval_append]; exact Bool.and_eq_true_iff.mpr ⟨localYes,coreYes⟩⟩
  · rintro ⟨a,model⟩
    rw [CNF.eval_append] at model
    have ⟨localYes,coreYes⟩ := Bool.and_eq_true_iff.mp model
    let bits := inputBits key a
    have groupModel : g.eval (scopeValue key bits) = true := by
      rw [scope_eval_congr (a := scopeValue key bits) (b := a) fit (fun _ hv => inputBits_value a hv)]
      exact localYes
    refine ⟨bits,List.mem_filter.mpr ⟨states_complete _,groupModel⟩,
      (acceptsScope_exact ready key bits).mpr ⟨a,coreYes,?_⟩⟩
    intro v used _
    exact (inputBits_value a used).symm

private theorem inspectGroup_exact {job : GroupJob} {order : List Nat} {b : Bool} (fit : Fits job.1 job.2.1)
    (result : inspectGroup job order = some b) :
    b = true ↔ CNF.Satisfiable (job.2.1 ++ job.2.2) := by
  unfold inspectGroup at result
  split at result
  · rename_i ready
    exact (Option.some.inj result) ▸ shared_group_exact ready fit
  · cases result

theorem partition_eval (f : Formula) (take : Clause Nat → Bool) (a : Nat → Bool) :
    CNF.eval a (f.filter take ++ f.filter (fun r => !take r)) = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨left,right⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    cases h : take r with
    | true => exact (CNF.eval_eq_true_iff ..).mp left r (List.mem_filter.mpr ⟨used,h⟩)
    | false => exact (CNF.eval_eq_true_iff ..).mp right r (List.mem_filter.mpr ⟨used,by simp [h]⟩)
  · intro model
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r used =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1),
      (CNF.eval_eq_true_iff ..).mpr (fun r used =>
        (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1)⟩

theorem groupSplit_eval (f : Formula) (key : Scope) (a : Nat → Bool) :
    CNF.eval a ((groupSplit f key).2.1 ++ (groupSplit f key).2.2) = f.eval a :=
  partition_eval f (onScope key) a

theorem recover_split_exact {f : Formula} {key : Scope} {b : Bool}
    (found : recoverGroup (groupSplit f key) = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨order,_,result⟩ := first_some found
  have fit : Fits key (groupSplit f key).2.1 := fun _ used => (List.mem_filter.mp used).2
  exact (inspectGroup_exact fit result).trans (exists_congr (fun a => by rw [groupSplit_eval]))

theorem groupProbe_exact {f : Formula} {b : Bool} (found : groupProbe f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨key,_,result⟩ := first_some found
  exact recover_split_exact result

theorem recover_group_scope (job : GroupJob) :
    (∃ b, recoverGroup job = some b) ↔ ∃ b, cycleProbe job.2.2 = some b := by
  unfold recoverGroup cycleProbe
  rw [first_exists,first_exists]
  apply exists_congr
  intro order
  apply and_congr_right
  intro _
  cases guard : valid job.2.2 order <;> simp [guard,inspectGroup,inspect]

theorem groupProbe_scope (f : Formula) :
    (∃ b, groupProbe f = some b) ↔
      ∃ key ∈ scopeKeys f.distinctVars, ∃ b, cycleProbe (groupSplit f key).2.2 = some b := by
  unfold groupProbe
  rw [first_exists]
  exact exists_congr (fun key => and_congr_right (fun _ => recover_group_scope (groupSplit f key)))

theorem key_listed {xs : List Nat} {u v w : Nat} (hu : u ∈ xs) (hv : v ∈ xs) (hw : w ∈ xs) :
    (u,v,w) ∈ scopeKeys xs :=
  List.mem_flatMap.mpr ⟨u,hu,List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hw⟩⟩

#print axioms acceptsPins_exact
#print axioms acceptsScope_exact
#print axioms shared_group_exact
#print axioms partition_eval
#print axioms groupSplit_eval
#print axioms groupProbe_exact
#print axioms groupProbe_scope
#print axioms key_listed

end CanonicalResidual.SettledCutBarriers.CyclicWindow
