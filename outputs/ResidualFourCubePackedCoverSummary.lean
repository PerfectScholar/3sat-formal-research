import ResidualFourCubeTrimmedCover

namespace CanonicalResidual.FourCube.PackedCover

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits)
open ConsequenceClosure (signedNames_mem shortWords mem_shortWords)
open Context (Binary)
open Guarded (Query alphabet)
open PinSummary.ExteriorScope (interior interiorWidth blend inner)
local notation "opposite" => Unate.flip

abbrev Input := Query × List Nat
abbrev Frames := Clause Nat × List (CNF Nat) × Quad

def budget (f : CNF Nat) : Nat := (f.length+2)^3

def remaining (p : Input) : List Nat := p.1.2.1.distinctVars.filter fun v => !p.2.contains v

def units (p : List Nat × List Nat) : CNF Nat := p.1.map fun v => [(v,p.2.contains v)]

def phase (p : Input × List Nat) : CNF Nat :=
  p.1.1.1 ++ (units (p.1.2,p.2) ++ PinSummary.ExteriorScope.Polarity.fiber
    p.1.1.2.1 (remaining p.1) p.2.contains)

def words (p : Input) : List (List Nat) := interior (budget p.1.2.1) p.2

def tables (p : Input) : Frames :=
  let names := alphabet p.1
  (names,(words p).map fun w => BinaryAffine.summary (phase (p,w)) names,p.1.2.2)

def checked (p : Frames × Clause Nat) : Bool :=
  p.1.2.1.all fun table => Guarded.accepted 0 ((table,[],p.1.2.2),p.2)

def collect (p : Frames) : CNF Nat := (shortWords p.1 2).filter fun r => checked (p,r)

def summary (p : Input) : CNF Nat := collect (tables p)

def shape (p : Input) : Bool :=
  Context.widthCheck p.1.1 && PinSummary.ExteriorScope.Polarity.binaryInside p.1.2.1 (remaining p)

def room (p : Input) : Bool := PinSummary.ExteriorScope.Polarity.enough (budget p.1.2.1) p.2

theorem room_of_small_transversal {q : Query} (wide : ∀ r ∈ q.2.1,r.length ≤ 3)
    (s : Finset Nat) (hit : ∀ r ∈ q.2.1,∃ l ∈ r,l.1 ∈ s) (small : 2^s.card ≤ q.2.1.length+2) :
    room (q,transversal q.2.1) = true := by
  have count := transversal_length_le wide s hit
  have power : 2^(transversal q.2.1).length ≤ 2^(s.card*3) :=
    Nat.pow_le_pow_right (by decide) (by simpa [Nat.mul_comm] using count)
  unfold room PinSummary.ExteriorScope.Polarity.enough
  apply decide_eq_true_eq.mpr
  exact power.trans (by simpa [budget,pow_mul] using Nat.pow_le_pow_left small 3)

theorem shape_of_transversal {q : Query} (thin : Binary q.1) (wide : ∀ r ∈ q.2.1,r.length ≤ 3)
    (nz : ∀ r ∈ q.2.1,r ≠ []) : shape (q,transversal q.2.1) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(Context.widthCheck_exact _).mpr thin,(PinSummary.ExteriorScope.Polarity.binaryInside_exact ..).mpr ?_⟩
  intro r hr
  obtain ⟨l,hl,hit⟩ := (hits_iff ..).mp (transversal_hits nz r hr)
  have less : (inner (remaining (q,transversal q.2.1)) r).length < r.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨l,hl,by simp [remaining,hit]⟩
  have h := wide r hr
  omega

theorem words_count {p : Input} (ok : room p = true) : (words p).length = 2^p.2.length := by
  have h : 2^p.2.length ≤ budget p.1.2.1 := of_decide_eq_true ok
  simp [words,PinSummary.ExteriorScope.interior_count,interiorWidth,h]

private theorem units_exact (s w : List Nat) (a : Nat → Bool) :
    (units (s,w)).eval a = true ↔ ∀ v ∈ s,a v = w.contains v := by
  simp [units,CNF.eval_eq_true_iff]

private theorem fiber_eq {p : Input} {w : List Nat} {a : Nat → Bool}
    (agree : ∀ v ∈ p.2,a v = w.contains v) :
    (PinSummary.ExteriorScope.Polarity.fiber p.1.2.1 (remaining p) w.contains).eval a =
      p.1.2.1.eval a := by
  rw [PinSummary.ExteriorScope.Polarity.fiber_eval]
  apply CNF.eval_congr
  intro v hv
  by_cases h : v ∈ p.2
  · simp [blend,remaining,h,agree v h]
  · simp [blend,remaining,h,CNF.mem_distinctVars.mpr hv]

theorem phase_exact (p : Input) (w : List Nat) (a : Nat → Bool) :
    (phase (p,w)).eval a = true ↔
      p.1.1.eval a = true ∧ (∀ v ∈ p.2,a v = w.contains v) ∧ p.1.2.1.eval a = true := by
  simp only [phase,CNF.eval_append,Bool.and_eq_true,units_exact]
  exact and_congr_right fun _ => and_congr_right fun yes => by rw [fiber_eq yes]

theorem phase_width {p : Input} (sh : shape p = true) (w : List Nat) : Binary (phase (p,w)) := by
  obtain ⟨thin,inside⟩ := Bool.and_eq_true_iff.mp sh
  intro r hr
  rcases List.mem_append.mp hr with before | after
  · exact (Context.widthCheck_exact _).mp thin r before
  · rcases List.mem_append.mp after with pin | side
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp pin
      simp
    · exact PinSummary.ExteriorScope.Polarity.fiber_binary inside w.contains r side

private theorem term_pin {q : Query} {t : Clause Nat} (ht : t ∈ terms q.2.2)
    (l : Literal Nat) (hl : l ∈ t) : opposite l ∈ alphabet q := by
  apply signedNames_mem.mpr
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨t,
    List.mem_append_right _ (List.mem_append_right _ ht),l.2,hl⟩)

private theorem table_entails {q : Query} {b : CNF Nat} (thin : Binary b)
    {r : Clause Nat} (sub : r ⊆ alphabet q) :
    Guarded.accepted 0 ((BinaryAffine.summary b (alphabet q),[],q.2.2),r) = true ↔
      ∀ a,b.eval a = true → Models q.2.2 a → r.eval a = true := by
  let test (t : Clause Nat) := Context.escape 0 (BinaryAffine.summary b (alphabet q),t++r.map opposite,[])
  have ex (t : Clause Nat) (ht : t ∈ terms q.2.2) :
      test t = true ↔ ∃ a,b.eval a = true ∧ Fits a t ∧ r.eval a = false := by
    have place : ∀ l ∈ t++r.map opposite,opposite l ∈ alphabet q := by
      intro l hl
      rcases List.mem_append.mp hl with first | last
      · exact term_pin ht l first
      · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp last
        rw [BinaryAffine.flip_involutive]
        exact sub hm
    have e := Context.escape_exact thin 0 [] (by rfl) (by simp) _ place
    change Context.escape 0 _ = true ↔ _
    rw [e]
    constructor
    · rintro ⟨a,baseGood,pins,_⟩
      have both : Fits a t ∧ Fits a (r.map opposite) := by
        simpa only [Fits,List.forall_mem_append] using pins
      exact ⟨a,baseGood,both.1,(BinaryAffine.pins_miss ..).mp both.2⟩
    · rintro ⟨a,baseGood,yes,no⟩
      have pins := And.intro yes ((BinaryAffine.pins_miss ..).mpr no)
      exact ⟨a,baseGood,by simpa only [Fits,List.forall_mem_append] using pins,by simp⟩
  change (!(terms q.2.2).any test) = true ↔ _
  constructor
  · intro yes a base models
    cases ans : r.eval a
    · obtain ⟨t,ht,has⟩ := models
      have got : (terms q.2.2).any test = true :=
        List.any_eq_true.mpr ⟨t,ht,(ex t ht).mpr ⟨a,base,has,ans⟩⟩
      rw [got] at yes
      contradiction
    · rfl
  · intro ensures
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    rintro existsYes
    obtain ⟨t,ht,yes⟩ := List.any_eq_true.mp existsYes
    obtain ⟨a,model,tFits,wrong⟩ := (ex t ht).mp yes
    exact Bool.false_ne_true (wrong.symm.trans (ensures a model ⟨t,ht,tFits⟩))

theorem checked_exact {p : Input} (sh : shape p = true) (ok : room p = true)
    {r : Clause Nat} (sub : r ⊆ alphabet p.1) :
    checked (tables p,r) = true ↔ ∀ a,Guarded.Holds p.1 a → r.eval a = true := by
  change ((words p).map _).all _ = true ↔ _
  simp only [List.all_eq_true,List.forall_mem_map]
  have count : 2^p.2.length ≤ budget p.1.2.1 := of_decide_eq_true ok
  constructor
  · rintro all a ⟨base,wide,phases⟩
    have actual : p.2.filter a ∈ words p := PinSummary.ExteriorScope.interior_exact count a
    have agree : ∀ v ∈ p.2,a v = (p.2.filter a).contains v := by
      intro v hv
      cases e : a v <;> simp [List.mem_filter,hv,e]
    exact (table_entails (phase_width sh _) sub).mp (all _ actual) a
      ((phase_exact ..).mpr ⟨base,agree,wide⟩) phases
  · intro all w _
    apply (table_entails (phase_width sh w) sub).mpr
    intro a yes phases
    obtain ⟨base,_,wide⟩ := (phase_exact ..).mp yes
    exact all a ⟨base,wide,phases⟩

theorem summary_eq_guarded {p : Input} (sh : shape p = true) (ok : room p = true)
    {cap : Nat} (adequate : p.1.2.1.length ≤ cap) :
    summary p = Guarded.summary cap p.1 := by
  have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp sh).1
  change (shortWords (alphabet p.1) 2).filter (fun r => checked (tables p,r)) =
    (shortWords (alphabet p.1) 2).filter (fun r => Guarded.accepted cap (Guarded.work p.1,r))
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  have inside := (mem_shortWords.mp hr).2
  rw [checked_exact sh ok inside,Guarded.accepted_exact thin adequate inside]

def attempt (p : Input) : Option (CNF Nat) :=
  if shape p && room p then Guarded.finish (summary p,p.1.2) else none

def synth (q : Query) : Option (CNF Nat) := attempt (q,transversal q.2.1)

theorem attempt_eq_guarded {p : Input} (sh : shape p = true) (ok : room p = true)
    {cap : Nat} (adequate : p.1.2.1.length ≤ cap) :
    attempt p = Guarded.synth cap p.1 := by
  have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp sh).1
  have ready := (Guarded.ready_exact cap p.1).mpr ⟨thin,adequate⟩
  simp [attempt,sh,ok,Guarded.synth,ready,summary_eq_guarded sh ok adequate]

theorem synth_adaptive {q : Query} {g : CNF Nat} (hit : synth q = some g) :
    Guarded.synth q.2.1.length q = some g := by
  let p : Input := (q,transversal q.2.1)
  by_cases e : (shape p && room p) = true
  · obtain ⟨sh,ok⟩ := Bool.and_eq_true_iff.mp e
    exact (attempt_eq_guarded sh ok le_rfl).symm.trans hit
  · change attempt p = some g at hit
    simp [attempt,e] at hit

theorem synth_exact {q : Query} {g : CNF Nat} (hit : synth q = some g) :
    Binary g ∧ ∀ a,g.eval a = true ↔ Guarded.Holds q a :=
  Guarded.synth_exact (synth_adaptive hit)

theorem synth_of_majority {q : Query} (sh : shape (q,transversal q.2.1) = true)
    (ok : room (q,transversal q.2.1) = true) (closed : BoundaryStates.MajorityClosed (Guarded.Holds q)) :
    ∃ g, synth q = some g := by
  cases h : synth q with
  | some g => exact ⟨g,rfl⟩
  | none =>
    have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp sh).1
    have ready := (Guarded.ready_exact q.2.1.length q).mpr ⟨thin,le_rfl⟩
    have old : Guarded.synth q.2.1.length q = none := (attempt_eq_guarded sh ok le_rfl).symm.trans h
    obtain ⟨a,yes,no⟩ := (Guarded.decline_witness ready).mp old
    exact (no ((Guarded.summary_exact_of_majority thin le_rfl closed a).mp yes)).elim

theorem decline_no_binary {q : Query} (sh : shape (q,transversal q.2.1) = true)
    (ok : room (q,transversal q.2.1) = true) (no : synth q = none) (g : CNF Nat) (thin : Binary g) :
    ¬ ∀ a,GuardedCoreProjection.Projects g (Guarded.scope q) a ↔ Guarded.Holds q a := by
  have ready := (Guarded.ready_exact q.2.1.length q).mpr
    ⟨(Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp sh).1,le_rfl⟩
  exact Guarded.decline_no_binary ready ((attempt_eq_guarded sh ok le_rfl).symm.trans no) g thin

end CanonicalResidual.FourCube.PackedCover
