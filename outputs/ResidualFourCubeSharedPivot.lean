import ResidualFourCubeGuardedContextBarrier
import ResidualCommonPivotNative

/-! Reuse two binary frames when every retained wide clause contains a common name. -/
namespace CanonicalResidual.FourCube.SharedPivot

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits)
open ConsequenceClosure (signedNames_mem shortWords mem_shortWords)
open Context (Binary)
open Guarded (Query alphabet scope)
local notation "opposite" => Unate.flip

abbrev Input := Query × Nat
abbrev Tables := Clause Nat × CNF Nat × CNF Nat × Quad

def phase (b : Bool) (p : Input) : CNF Nat :=
  p.1.1 ++ CommonPivot.branch p.1.2.1 p.2 b

def tables (p : Input) : Tables :=
  let names := alphabet p.1
  (names,BinaryAffine.summary (phase false p) names,BinaryAffine.summary (phase true p) names,p.1.2.2)

def accepts (p : Tables × Clause Nat) : Bool :=
  Guarded.accepted 0 ((p.1.2.1,[],p.1.2.2.2),p.2) &&
    Guarded.accepted 0 ((p.1.2.2.1,[],p.1.2.2.2),p.2)

def collect (p : Tables) : CNF Nat :=
  (shortWords p.1 2).filter (fun r => accepts (p,r))

def summary (p : Input) : CNF Nat := collect (tables p)

def Wide (q : Query) : Prop := ∀ r ∈ q.2.1,r.length ≤ 3

private theorem phase_width {q : Query} {v : Nat} (thin : Binary q.1) (wide : Wide q)
    (touch : CommonPivot.common q.2.1 v = true) (b : Bool) : Binary (phase b (q,v)) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (thin r) (CommonPivot.branch_binary touch wide b r)

private theorem phase_eval (q : Query) (v : Nat) (b : Bool) (a : Nat → Bool) :
    (phase b (q,v)).eval a = true ∧ Models q.2.2 a ↔ a v = b ∧ Guarded.Holds q a := by
  simp only [phase,CNF.eval_append,Bool.and_eq_true,CommonPivot.branch_eval,Guarded.Holds]
  exact ⟨fun ⟨⟨hb,hv,hg⟩,hp⟩ => ⟨hv,hb,hg,hp⟩,fun ⟨hv,hb,hg,hp⟩ => ⟨⟨hb,hv,hg⟩,hp⟩⟩

private theorem term_scope {q : Query} {t : Clause Nat} (ht : t ∈ terms q.2.2)
    (l : Literal Nat) (hl : l ∈ t) : opposite l ∈ alphabet q := by
  apply signedNames_mem.mpr
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨t,
    List.mem_append_right _ (List.mem_append_right _ ht),l.2,hl⟩)

private theorem accept_zero (table : CNF Nat) (quad : Quad) (r : Clause Nat) :
    Guarded.accepted 0 ((table,[],quad),r) = true ↔
      ∀ t ∈ terms quad, BinaryAffine.blocked table (t ++ r.map opposite) = true := by
  change (!(terms quad).any _) = true ↔ _
  constructor
  · intro ok t ht
    cases h : BinaryAffine.blocked table (t ++ r.map opposite)
    · have any : (terms quad).any (fun u => Context.escape 0 (table,u ++ r.map opposite,[])) = true :=
        List.any_eq_true.mpr ⟨t,ht,by simp [Context.escape,h]⟩
      rw [any] at ok
      contradiction
    · rfl
  · intro all
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    intro existsYes
    obtain ⟨t,ht,yes⟩ := List.any_eq_true.mp existsYes
    simp [Context.escape,all t ht] at yes

private theorem accepts_phase {q : Query} {base : CNF Nat} (thin : Binary base)
    {r : Clause Nat} (inside : r ⊆ alphabet q) :
    Guarded.accepted 0 ((BinaryAffine.summary base (alphabet q),[],q.2.2),r) = true ↔
      ∀ a, base.eval a = true ∧ Models q.2.2 a → r.eval a = true := by
  rw [accept_zero]
  have pinScope (t : Clause Nat) (ht : t ∈ terms q.2.2) :
      ∀ l ∈ t ++ r.map opposite,opposite l ∈ alphabet q := by
    intro l hl
    rcases List.mem_append.mp hl with left | right
    · exact term_scope ht l left
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp right
      rw [BinaryAffine.flip_involutive]
      exact inside hm
  constructor
  · rintro all a ⟨baseGood,t,ht,found⟩
    cases e : r.eval a
    · have pins : Fits a (t ++ r.map opposite) := by
        simpa only [Fits,List.forall_mem_append] using And.intro found ((BinaryAffine.pins_miss ..).mpr e)
      exact ((BinaryAffine.summary_blocks_iff thin (pinScope t ht)).mp (all t ht) ⟨a,baseGood,pins⟩).elim
    · rfl
  · intro entailed t ht
    apply (BinaryAffine.summary_blocks_iff thin (pinScope t ht)).mpr
    rintro ⟨a,b,pins⟩
    have both : Fits a t ∧ Fits a (r.map opposite) := by
      simpa only [Fits,List.forall_mem_append] using pins
    have no := (BinaryAffine.pins_miss ..).mp both.2
    exact Bool.false_ne_true (no.symm.trans (entailed a ⟨b,t,ht,both.1⟩))

theorem accepts_exact {q : Query} {v : Nat} (thin : Binary q.1) (wide : Wide q)
    (touch : CommonPivot.common q.2.1 v = true) {r : Clause Nat} (inside : r ⊆ alphabet q) :
    accepts (tables (q,v),r) = true ↔ ∀ a,Guarded.Holds q a → r.eval a = true := by
  change (Guarded.accepted 0 ((BinaryAffine.summary (phase false (q,v)) (alphabet q),[],q.2.2),r) &&
    Guarded.accepted 0 ((BinaryAffine.summary (phase true (q,v)) (alphabet q),[],q.2.2),r)) = true ↔ _
  rw [Bool.and_eq_true,accepts_phase (phase_width thin wide touch false) inside,
    accepts_phase (phase_width thin wide touch true) inside]
  constructor
  · rintro ⟨no,yes⟩ a holds
    cases atV : a v
    · exact no a ((phase_eval ..).mpr ⟨atV,holds⟩)
    · exact yes a ((phase_eval ..).mpr ⟨atV,holds⟩)
  · intro all
    exact ⟨fun a h => all a ((phase_eval ..).mp h).2,fun a h => all a ((phase_eval ..).mp h).2⟩

theorem summary_eq_guarded {q : Query} {v : Nat} (thin : Binary q.1) (wide : Wide q)
    (touch : CommonPivot.common q.2.1 v = true) {cap : Nat} (count : q.2.1.length ≤ cap) :
    summary (q,v) = Guarded.summary cap q := by
  change (shortWords (alphabet q) 2).filter (fun r => accepts (tables (q,v),r)) =
     (shortWords (alphabet q) 2).filter (fun r => Guarded.accepted cap (Guarded.work q,r))
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  have sub := (mem_shortWords.mp hr).2
  rw [accepts_exact thin wide touch sub,Guarded.accepted_exact thin count sub]

def attempt (p : Input) : Option (CNF Nat) := Guarded.finish (summary p,p.1.2)

def shape (q : Query) : Bool := Context.widthCheck q.1 && q.2.1.all (fun r => decide (r.length ≤ 3))

theorem shape_exact (q : Query) : shape q = true ↔ Binary q.1 ∧ Wide q := by
  simp [shape,Context.widthCheck_exact,Wide,List.all_eq_true]

def synth (q : Query) : Option (CNF Nat) :=
  if shape q then (CommonPivot.find q.2.1).bind (fun l => attempt (q,l.1)) else none

theorem synth_eq_guarded {q : Query} (sh : shape q = true) {l : Literal Nat}
    (picked : CommonPivot.find q.2.1 = some l) {cap : Nat} (count : q.2.1.length ≤ cap) :
    synth q = Guarded.synth cap q := by
  obtain ⟨thin,wide⟩ := (shape_exact q).mp sh
  have old := (Guarded.ready_exact cap q).mpr ⟨thin,count⟩
  simp [synth,sh,picked,attempt,Guarded.synth,old,
    summary_eq_guarded thin wide (CommonPivot.find_sound picked) count]

theorem synth_adaptive {q : Query} {g : CNF Nat} (hit : synth q = some g) :
    Guarded.synth q.2.1.length q = some g := by
  by_cases sh : shape q = true
  · cases picked : CommonPivot.find q.2.1 with
    | none => simp [synth,sh,picked] at hit
    | some l => exact (synth_eq_guarded sh picked le_rfl).symm.trans hit
  · simp [synth,sh] at hit

theorem synth_exact {q : Query} {g : CNF Nat} (hit : synth q = some g) :
    Binary g ∧ ∀ a, g.eval a = true ↔ Guarded.Holds q a :=
  Guarded.synth_exact (synth_adaptive hit)

theorem decline_no_binary {q : Query} (sh : shape q = true) {l : Literal Nat}
    (picked : CommonPivot.find q.2.1 = some l) (no : synth q = none)
    (g : CNF Nat) (short : Binary g) :
    ¬ ∀ a, GuardedCoreProjection.Projects g (scope q) a ↔ Guarded.Holds q a := by
  have thin := ((shape_exact q).mp sh).1
  have ready := (Guarded.ready_exact q.2.1.length q).mpr ⟨thin,le_rfl⟩
  exact Guarded.decline_no_binary ready ((synth_eq_guarded sh picked le_rfl).symm.trans no) g short

end CanonicalResidual.FourCube.SharedPivot
