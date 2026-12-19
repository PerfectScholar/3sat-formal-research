import ResidualFourCubeContextNative

/-! Summarize four phases with a bounded number of additional exterior clauses. -/
namespace CanonicalResidual.FourCube.Guarded

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits MajorityClosed)
open ConsequenceClosure (signedNames signedNames_mem shortWords mem_shortWords)
open Context (Binary escape)
local notation "opposite" => Unate.flip

abbrev Query := CNF Nat × CNF Nat × Quad

def source (q : Query) : CNF Nat := q.1 ++ (q.2.1 ++ terms q.2.2)

def scope (q : Query) : List Nat := (source q).distinctVars

def alphabet (q : Query) : Clause Nat := signedNames (scope q)

def Holds (q : Query) (a : Nat → Bool) : Prop :=
  q.1.eval a = true ∧ q.2.1.eval a = true ∧ Models q.2.2 a

def oppositeRows (f : CNF Nat) : CNF Nat := f.map (List.map opposite)

def work (q : Query) : Query :=
  (BinaryAffine.summary q.1 (alphabet q),oppositeRows q.2.1,q.2.2)

def accepted (cap : Nat) (p : Query × Clause Nat) : Bool :=
  !(terms p.1.2.2).any (fun t => escape cap (p.1.1,t ++ p.2.map opposite,p.1.2.1))

def summary (cap : Nat) (q : Query) : CNF Nat :=
  let w := work q
  (shortWords (alphabet q) 2).filter (fun r => accepted cap (w,r))

private theorem sourceName {q : Query} {r : Clause Nat} (row : r ∈ source q)
    {l : Literal Nat} (used : l ∈ r) : l.1 ∈ scope q :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,row,l.2,used⟩)

private theorem baseRow {q : Query} {r : Clause Nat} (h : r ∈ q.1) : r ∈ source q :=
  List.mem_append_left _ h

private theorem guardRow {q : Query} {r : Clause Nat} (h : r ∈ q.2.1) : r ∈ source q :=
  List.mem_append_right _ (List.mem_append_left _ h)

private theorem termRow {q : Query} {r : Clause Nat} (h : r ∈ terms q.2.2) : r ∈ source q :=
  List.mem_append_right _ (List.mem_append_right _ h)

private theorem signedRow {q : Query} {r : Clause Nat} (row : r ∈ source q) : r ⊆ alphabet q :=
  fun _l used => signedNames_mem.mpr (sourceName row used)

private theorem flippedPin {q : Query} {r : Clause Nat} (row : r ∈ source q)
    {l : Literal Nat} (used : l ∈ r) : opposite l ∈ alphabet q :=
  signedNames_mem.mpr (sourceName row used)

private theorem denyScope {q : Query} {r : Clause Nat} (sub : r ⊆ alphabet q) :
    ∀ l ∈ r.map opposite, opposite l ∈ alphabet q := by
  intro l hl
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
  rw [BinaryAffine.flip_involutive]
  exact sub hm

private theorem oppositeScope (q : Query) : ∀ t ∈ oppositeRows q.2.1, t ⊆ alphabet q := by
  intro t ht l hl
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
  exact flippedPin (guardRow hr) hm

private theorem oppositeFits (a : Nat → Bool) (g : CNF Nat) :
    (∀ t ∈ oppositeRows g, ¬ Fits a t) ↔ g.eval a = true := by
  rw [CNF.eval_eq_true_iff]
  simp only [oppositeRows,List.forall_mem_map]
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro _
  rw [BinaryAffine.pins_miss]
  cases Clause.eval a r <;> decide

private theorem guardTest_exact {q : Query} (thin : Binary q.1) {cap : Nat}
    (count : q.2.1.length ≤ cap) {pins : Clause Nat}
    (placed : ∀ l ∈ pins, opposite l ∈ alphabet q) :
    escape cap ((work q).1,pins,(work q).2.1) = true ↔
      ∃ a : Nat → Bool, q.1.eval a = true ∧ Fits a pins ∧ q.2.1.eval a = true := by
  have h := Context.escape_exact thin cap (oppositeRows q.2.1)
    (by simpa [oppositeRows] using count) (oppositeScope q) pins placed
  simpa only [work,oppositeFits] using h

theorem accepted_exact {q : Query} (thin : Binary q.1) {cap : Nat}
    (count : q.2.1.length ≤ cap) {r : Clause Nat} (sub : r ⊆ alphabet q) :
    accepted cap (work q,r) = true ↔ ∀ a, Holds q a → r.eval a = true := by
  have test (t : Clause Nat) (ht : t ∈ terms q.2.2) :
      escape cap ((work q).1,t ++ r.map opposite,(work q).2.1) = true ↔
        ∃ a : Nat → Bool, Holds q a ∧ r.eval a = false ∧ Fits a t := by
    have placed : ∀ l ∈ t ++ r.map opposite, opposite l ∈ alphabet q :=
      fun l hl => (List.mem_append.mp hl).elim (flippedPin (termRow ht)) (denyScope sub l)
    rw [guardTest_exact thin count placed]
    constructor
    · rintro ⟨a,base,pins,guards⟩
      have both : Fits a t ∧ Fits a (r.map opposite) := by
        simpa only [Fits,List.forall_mem_append] using pins
      exact ⟨a,⟨base,guards,t,ht,both.1⟩,(BinaryAffine.pins_miss ..).mp both.2,both.1⟩
    · rintro ⟨a,⟨base,guards,_⟩,bad,fit⟩
      have denied := (BinaryAffine.pins_miss ..).mpr bad
      exact ⟨a,base,by simpa only [Fits,List.forall_mem_append] using And.intro fit denied,guards⟩
  let trial (t : Clause Nat) := escape cap ((work q).1,t ++ r.map opposite,(work q).2.1)
  change (!(terms q.2.2).any trial) = true ↔ _
  constructor
  · intro safe a ha
    cases answer : r.eval a
    · obtain ⟨t,ht,fit⟩ := ha.2.2
      have yes : (terms q.2.2).any trial = true :=
        List.any_eq_true.mpr ⟨t,ht,(test t ht).mpr ⟨a,ha,answer,fit⟩⟩
      rw [yes] at safe
      contradiction
    · rfl
  · intro valid
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    intro conflict
    obtain ⟨t,ht,h⟩ := List.any_eq_true.mp conflict
    obtain ⟨a,holds,wrong,_⟩ := (test t ht).mp h
    exact Bool.false_ne_true (wrong.symm.trans (valid a holds))

theorem summary_member {q : Query} (thin : Binary q.1) {cap : Nat} (count : q.2.1.length ≤ cap)
    {r : Clause Nat} : r ∈ summary cap q ↔
      r ∈ shortWords (alphabet q) 2 ∧ (∀ a, Holds q a → r.eval a = true) := by
  rw [summary,List.mem_filter]
  exact and_congr_right fun hr => accepted_exact thin count (mem_shortWords.mp hr).2

theorem summary_width (cap : Nat) (q : Query) : Binary (summary cap q) :=
  fun _ h => (mem_shortWords.mp (List.mem_filter.mp h).1).1

theorem summary_sound {q : Query} (thin : Binary q.1) {cap : Nat} (count : q.2.1.length ≤ cap)
    {a : Nat → Bool} (holds : Holds q a) : (summary cap q).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun _ h => ((summary_member thin count).mp h).2 a holds)

private theorem summary_base {q : Query} (thin : Binary q.1) {cap : Nat} (count : q.2.1.length ≤ cap)
    {a : Nat → Bool} (ha : (summary cap q).eval a = true) : q.1.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp ha r ((summary_member thin count).mpr
    ⟨mem_shortWords.mpr ⟨thin r hr,signedRow (baseRow hr)⟩,
      fun b hb => (CNF.eval_eq_true_iff ..).mp hb.1 r hr⟩)

theorem summary_is_its_table {q : Query} (thin : Binary q.1) {cap : Nat} (count : q.2.1.length ≤ cap) :
    BinaryAffine.summary (summary cap q) (alphabet q) = summary cap q := by
  change (shortWords (alphabet q) 2).filter (fun r => JointPivot.implies (summary cap q,[r])) =
    (shortWords (alphabet q) 2).filter (fun r => accepted cap (work q,r))
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  rw [JointPivot.implies_spec _ _ (summary_width cap q),accepted_exact thin count (mem_shortWords.mp hr).2]
  simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
  exact ⟨fun h a ha => h a (summary_sound thin count ha),
    fun h a ha => (CNF.eval_eq_true_iff ..).mp ha r ((summary_member thin count).mpr ⟨hr,h⟩)⟩

def witness (p : Query) : Bool :=
  escape 4 (p.1,[],terms p.2.2) ||
    p.2.1.any (fun r => !BinaryAffine.blocked p.1 (r.map opposite))

theorem witness_exact {q : Query} (thin : Binary q.1) {cap : Nat} (count : q.2.1.length ≤ cap) :
    witness (summary cap q,q.2) = true ↔ ∃ a, (summary cap q).eval a = true ∧ ¬ Holds q a := by
  have alt := Context.escape_exact (summary_width cap q) (alphabet := alphabet q) 4 (terms q.2.2) (by rfl)
    (fun _ h => signedRow (termRow h)) [] (by simp)
  rw [summary_is_its_table thin count] at alt
  have termsBad : escape 4 (summary cap q,[],terms q.2.2) = true ↔
      ∃ a, (summary cap q).eval a = true ∧ ¬ Models q.2.2 a := by
    simpa [Fits,Models,not_exists,not_and] using alt
  have rowBad (r : Clause Nat) (hr : r ∈ q.2.1) :
      (!BinaryAffine.blocked (summary cap q) (r.map opposite)) = true ↔
        ∃ a, (summary cap q).eval a = true ∧ r.eval a = false := by
    have check := ChoicePath.unblocked_iff (summary_width cap q) (denyScope (signedRow (guardRow hr)))
    rw [summary_is_its_table thin count] at check
    simpa only [Bool.not_eq_true',BinaryAffine.pins_miss] using check
  simp only [witness,Bool.or_eq_true,List.any_eq_true,termsBad]
  constructor
  · rintro (⟨a,ha,no⟩ | ⟨r,hr,test⟩)
    · exact ⟨a,ha,fun yes => no yes.2.2⟩
    · obtain ⟨a,ha,no⟩ := (rowBad r hr).mp test
      exact ⟨a,ha,fun yes => Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp yes.2.1 r hr))⟩
  · rintro ⟨a,ha,no⟩
    by_cases models : Models q.2.2 a
    · right
      have failed : ¬ ∀ r ∈ q.2.1,r.eval a = true :=
        fun all => no ⟨summary_base thin count ha,(CNF.eval_eq_true_iff ..).mpr all,models⟩
      push Not at failed
      obtain ⟨r,hr,bad⟩ := failed
      exact ⟨r,hr,(rowBad r hr).mpr ⟨a,ha,Bool.eq_false_iff.mpr bad⟩⟩
    · exact Or.inl ⟨a,ha,models⟩

def ready (cap : Nat) (q : Query) : Bool := Context.widthCheck q.1 && decide (q.2.1.length ≤ cap)

def finish (p : Query) : Option (CNF Nat) := if witness p then none else some p.1

def synth (cap : Nat) (q : Query) : Option (CNF Nat) :=
  if ready cap q then finish (summary cap q,q.2) else none

theorem ready_exact (cap : Nat) (q : Query) : ready cap q = true ↔ Binary q.1 ∧ q.2.1.length ≤ cap := by
  simp [ready,Context.widthCheck_exact]

theorem synth_exact {cap : Nat} {q : Query} {h : CNF Nat} (found : synth cap q = some h) :
    Binary h ∧ ∀ a, h.eval a = true ↔ Holds q a := by
  unfold synth at found
  split at found
  · rename_i ok
    obtain ⟨thin,count⟩ := (ready_exact ..).mp ok
    unfold finish at found
    split at found
    · contradiction
    · rename_i passed
      cases Option.some.inj found
      exact ⟨summary_width cap q,fun a => ⟨fun yes => by
        by_contra no
        exact passed ((witness_exact thin count).mpr ⟨a,yes,no⟩),summary_sound thin count⟩⟩
  · contradiction

theorem decline_witness {cap : Nat} {q : Query} (ok : ready cap q = true) :
    synth cap q = none ↔ ∃ a, (summary cap q).eval a = true ∧ ¬ Holds q a := by
  obtain ⟨thin,count⟩ := (ready_exact ..).mp ok
  rw [← witness_exact thin count]
  simp only [synth,ok,ite_true,finish]
  split <;> simp_all

end CanonicalResidual.FourCube.Guarded
