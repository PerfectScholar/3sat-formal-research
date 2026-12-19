import ResidualImplicationSyndromeLeafMessagesRaw

/-! Snapshot the exposed ports before solving any of the leaves. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Batch

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open Partition (pack)

set_option maxHeartbeats 2350000
set_option maxRecDepth 13000

abbrev Offer := Query × Status

def others (qs : List Query) (q : Query) : Names :=
  scope (qs.filter fun r => r != q)

theorem mem_others {qs : List Query} {q : Query} {v : Nat} :
    v ∈ others qs q ↔ ∃ r ∈ qs, r ≠ q ∧ v ∈ names r := by
  simp only [others,scope,List.mem_flatMap,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨r,⟨listed,distinct⟩,reads⟩
    exact ⟨r,listed,distinct,reads⟩
  · rintro ⟨r,listed,distinct,reads⟩
    exact ⟨r,⟨listed,distinct⟩,reads⟩

def port (qs : List Query) (q : Query) : Names :=
  boundary q (others qs q)

def inspect (k : Nat) (qs : List Query) (q : Query) : Status :=
  report k q (port qs q)

def survey (k : Nat) (qs : List Query) : List Offer :=
  qs.dedup.map (fun q => (q,inspect k qs q))

def summarize : Offer → Query
  | (q,none) => q
  | (_,some msg) => if msg.1 then attach ([],[]) msg.2 else ([],[[]])

def Accepted (o : Offer) (a : Nat → Bool) : Prop :=
  match o.2 with
  | none => Partition.Holds o.1 a
  | some msg => msg.1 = true ∧ Pins msg.2 a

theorem summarize_exact (o : Offer) (a : Nat → Bool) :
    Partition.Holds (summarize o) a ↔ Accepted o a := by
  rcases o with ⟨q,_ | ⟨b,ps⟩⟩
  · rfl
  · cases b
    · simp [summarize,Accepted,Partition.Holds,AffineSystem.Holds]
    · simp only [summarize,Accepted,ite_true,true_and,attach_exact]
      simp [Partition.Holds,AffineSystem.Holds]

private theorem holds_congr {q : Query} {a b : Nat → Bool}
    (same : ∀ v ∈ names q, a v = b v) (model : Partition.Holds q a) : Partition.Holds q b := by
  refine ⟨?_,?_⟩
  · intro e he
    have eq : e.vars.map a = e.vars.map b := List.map_congr_left fun v hv =>
      same v (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))
    simpa only [AffineEquation.Holds,← eq] using model.1 e he
  · have eq : q.2.eval a = q.2.eval b := CNF.eval_congr fun v hv =>
      same v (List.mem_append_right _ (CNF.mem_distinctVars.mpr hv))
    exact eq ▸ model.2

def ExactReports (qs : List Query) (reply : Query → Status) : Prop :=
  ∀ {q msg}, reply q = some msg → ∀ a,
    (msg.1 = true ∧ Pins msg.2 a) ↔ permits q (port qs q) a

theorem patchWith {qs : List Query} {reply : Query → Status} {a : Nat → Bool}
    (correct : ExactReports qs reply)
    (accepted : ∀ q ∈ qs, Accepted (q,reply q) a) :
    ∃ b, Models qs b ∧
      ∀ v, (∀ q ∈ qs, v ∈ names q → v ∈ port qs q ∨ reply q = none) → b v = a v := by
  classical
  let known (q : Query) := (reply q).isSome = true
  have mayUse (q : Query) (seen : q ∈ qs) (ready : known q) : permits q (port qs q) a := by
    obtain ⟨msg,hit⟩ := Option.isSome_iff_exists.mp ready
    have facts := accepted q seen
    change (match reply q with | none => _ | some msg => _) at facts
    rw [hit] at facts
    exact (correct hit a).mp facts
  let available (v : Nat) := ∃ q ∈ qs, known q ∧ v ∈ names q ∧ v ∉ others qs q
  let witness (q : Query) (seen : q ∈ qs) (ready : known q) := (mayUse q seen ready).choose
  let joined (v : Nat) := if h : available v then
    witness h.choose h.choose_spec.1 h.choose_spec.2.1 v else a v
  have only {v : Nat} (h : available v) {q : Query} (seen : q ∈ qs) (reads : v ∈ names q) :
      h.choose = q := by
    by_contra off
    exact h.choose_spec.2.2.2 (mem_others.mpr ⟨q,seen,Ne.symm off,reads⟩)
  have unchanged (v : Nat)
      (uses : ∀ q ∈ qs, v ∈ names q → v ∈ port qs q ∨ reply q = none) :
      joined v = a v := by
    have no : ¬ available v := by
      rintro ⟨q,hq,ready,reads,hidden⟩
      rcases uses q hq reads with exposed | missing
      · exact hidden (boundary_mem.mp exposed).2
      · simp [known,missing] at ready
    exact dite_eq_right no
  refine ⟨joined,?_,unchanged⟩
  intro q seen
  cases caseQ : reply q with
  | none =>
    have old : Partition.Holds q a := by
      have h := accepted q seen
      simpa [Accepted,caseQ] using h
    apply holds_congr (b := joined) ?_ old
    intro v reads
    have no : ¬ available v := by
      intro h
      have ready := h.choose_spec.2.1
      rw [only h seen reads] at ready
      simp [known,caseQ] at ready
    simp [joined,no]
  | some msg =>
    have ready : known q := by simp [known,caseQ]
    have works := (mayUse q seen ready).choose_spec
    apply holds_congr (b := joined) ?_ works.1
    intro v reads
    by_cases shared : v ∈ port qs q
    · have no : ¬ available v := by
        intro h
        have hidden := h.choose_spec.2.2.2
        rw [only h seen reads] at hidden
        exact hidden (boundary_mem.mp shared).2
      simpa [joined,no] using works.2 v shared
    · have h : available v := ⟨q,seen,ready,reads,
        fun other => shared (boundary_mem.mpr ⟨reads,other⟩)⟩
      have eq := only h seen reads
      unfold joined
      rw [dite_eq_left h]
      simp only [witness,eq]

theorem patch {k : Nat} {qs : List Query} {a : Nat → Bool}
    (accepted : ∀ q ∈ qs, Accepted (q,inspect k qs q) a) :
    ∃ b, Models qs b ∧
      ∀ v, (∀ q ∈ qs, v ∈ names q → v ∈ port qs q ∨ inspect k qs q = none) → b v = a v :=
  patchWith (fun hit a => report_exact hit a) accepted

theorem pack_summarize_sat (qs : List Query) (reply : Query → Status) (correct : ExactReports qs reply) :
    Satisfiable (pack (qs.dedup.map fun q => summarize (q,reply q))) ↔ Satisfiable (pack qs) := by
  have rows (a : Nat → Bool) :
      Partition.Holds (pack (qs.dedup.map fun q => summarize (q,reply q))) a ↔
        ∀ q ∈ qs, Accepted (q,reply q) a := by
    rw [Partition.pack_exact]
    simp only [List.forall_mem_map,List.mem_dedup,summarize_exact]
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,preserved,_⟩ := patchWith correct ((rows a).mp model)
    exact ⟨b,(Partition.pack_exact _ _).mpr preserved⟩
  · rintro ⟨a,model⟩
    have sat := (Partition.pack_exact _ _).mp model
    refine ⟨a,(rows a).mpr ?_⟩
    intro q used
    cases h : reply q with
    | none => simpa [Accepted,h] using sat q used
    | some msg =>
      have safe := (correct h a).mpr ⟨a,sat q used,fun _ _ => rfl⟩
      simpa only [Accepted,h] using safe

def reduced (k : Nat) (qs : List Query) : Query :=
  pack ((survey k qs).map summarize)

theorem reduced_sat (k : Nat) (qs : List Query) :
    Satisfiable (reduced k qs) ↔ Satisfiable (pack qs) := by
  rw [reduced,survey,List.map_map]
  change Satisfiable (pack (qs.dedup.map fun q => summarize (q,inspect k qs q))) ↔ Satisfiable (pack qs)
  exact pack_summarize_sat qs (inspect k qs) (fun hit a => report_exact hit a)

def finish (k : Nat) (q : Query) : Option Bool :=
  if q.2.contains [] then some false else Partition.solve k q

theorem finish_exact {k : Nat} {q : Query} {b : Bool} (hit : finish k q = some b) :
    b = true ↔ Satisfiable q := by
  by_cases empty : [] ∈ q.2
  · have eq : false = b := by simpa [finish,empty] using hit
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨a,_,m⟩
    have t := (CNF.eval_eq_true_iff ..).mp m [] empty
    contradiction
  · exact Partition.solve_exact (by simpa [finish,empty] using hit)

def solve (k : Nat) (qs : List Query) : Option Bool :=
  finish k (reduced k qs)

theorem solve_exact {k : Nat} {qs : List Query} {b : Bool} (hit : solve k qs = some b) :
    b = true ↔ Satisfiable (pack qs) :=
  (finish_exact hit).trans (reduced_sat k qs)

def solveRaw (k : Nat) (fs : List (CNF Nat)) : Option Bool :=
  solve k (fs.map extract)

theorem solveRaw_exact {k : Nat} {fs : List (CNF Nat)} {out : Bool}
    (found : solveRaw k fs = some out) : out = true ↔ CNF.Satisfiable fs.flatten := by
  rw [solve_exact found]
  apply exists_congr
  intro a
  change Partition.Holds (pack (fs.map extract)) a ↔ CNF.eval a fs.flatten = true
  rw [Partition.pack_exact]
  simp only [List.forall_mem_map,extract_exact]
  constructor
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨f,hf,listed⟩ := List.mem_flatten.mp hc
    exact (CNF.eval_eq_true_iff ..).mp (all f hf) c listed
  · intro valid f hf
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp valid c (List.mem_flatten.mpr ⟨f,hf,hc⟩)

def sameRows (f g : CNF Nat) : Bool := f.all g.contains && g.all f.contains

theorem sameRows_exact (f g : CNF Nat) :
    sameRows f g = true ↔ ∀ r : Clause Nat, r ∈ f ↔ r ∈ g := by
  simp only [sameRows,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨into,back⟩ r => ⟨into r,back r⟩,
    fun agreement => ⟨fun r h => (agreement r).mp h,fun r h => (agreement r).mpr h⟩⟩

def solveWith (k : Nat) (f : CNF Nat) (fs : List (CNF Nat)) : Option Bool :=
  if sameRows f fs.flatten then solveRaw k fs else none

theorem solveWith_exact {k : Nat} {f : CNF Nat} {fs : List (CNF Nat)} {out : Bool}
    (hit : solveWith k f fs = some out) : out = true ↔ f.Satisfiable := by
  by_cases same : sameRows f fs.flatten = true
  · have accepted : solveRaw k fs = some out := by simpa [solveWith,same] using hit
    have membership := (sameRows_exact _ _).mp same
    refine (solveRaw_exact accepted).trans (exists_congr fun a => ?_)
    simp only [CNF.eval_eq_true_iff]
    exact ⟨fun passed r listed => passed r ((membership r).mp listed),
      fun passed r listed => passed r ((membership r).mpr listed)⟩
  · simp [solveWith,same] at hit

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Batch
