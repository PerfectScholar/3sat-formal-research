import ResidualParallelProjection
import ResidualDemandedPhases

/-! A binary upper formula prunes local queries; the lower formula requires certified phases. -/
namespace CanonicalResidual.PhaseEnvelopes

open Cslib.Logic.PL Cslib.Complexity
open ParallelProjection (Presentation)

abbrev Task := TwoTerminal.Region × DemandedPhases.Phase
abbrev State := CNF Nat × CNF Nat

def core (p : Presentation) : CNF Nat := TwoTerminal.outsideRows p.1 (ParallelProjection.interiors p.2)

def tasks (p : Presentation) : List Task := p.2.flatMap fun q => TwoTerminal.bits.map fun bits => (q,bits)

theorem tasks_count (p : Presentation) : (tasks p).length = 4*p.2.length := by
  simp [tasks,List.length_flatMap,TwoTerminal.bits,List.map_const',Nat.mul_comm]

theorem task_mem {p : Presentation} {t : Task} : t ∈ tasks p ↔ t.1 ∈ p.2 := by
  constructor
  · intro h
    obtain ⟨q,hq,listed⟩ := List.mem_flatMap.mp h
    obtain ⟨bits,_,rfl⟩ := List.mem_map.mp listed
    exact hq
  · intro h
    exact List.mem_flatMap.mpr ⟨t.1,h,List.mem_map.mpr ⟨t.2,TwoTerminal.bits_complete _ _,rfl⟩⟩

def block (t : Task) : Clause Nat := TwoTerminal.forbidden t.1.1 t.2

def samePhase (t : Task) (a : Nat → Bool) : Prop := (a t.1.1.1,a t.1.1.2) = t.2

theorem block_holds (t : Task) (a : Nat → Bool) : (block t).eval a = true ↔ ¬ samePhase t a := by
  obtain ⟨⟨⟨x,y⟩,inside⟩,⟨u,v⟩⟩ := t
  cases u <;> cases v <;> cases hx : a x <;> cases hy : a y <;>
    simp [block,samePhase,TwoTerminal.forbidden,Clause.eval_cons,Literal.eval,hx,hy]

def compatible (s : State) (t : Task) : Bool := TwoSAT.solve (DemandedPhases.fix s.1 t.1.1 t.2)

def localAnswer (f : CNF Nat) (t : Task) : Option Bool :=
  DemandedPhases.finishUnits (DemandedPhases.innerPhase (f,t.1) t.2)

def advance (f : CNF Nat) (s : State) (t : Task) : State :=
  if compatible s t then
    match localAnswer f t with
    | some true => s
    | some false => (block t :: s.1,s.2)
    | none => (s.1,block t :: s.2)
  else s

def lower (s : State) : CNF Nat := s.1 ++ s.2

def Binary (f : CNF Nat) : Prop := ∀ r ∈ f, r.length ≤ 2

theorem twoSAT_correct {f : CNF Nat} (width : Binary f) : TwoSAT.solve f = true ↔ f.Satisfiable := by
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  exact and_iff_right width

private theorem restrict_binary {f : CNF Nat} (width : Binary f) (v : Nat) (b : Bool) : Binary (f.restrict v b) := by
  intro r present
  obtain ⟨c,hc,_,rfl⟩ := CNF.mem_restrict.mp present
  exact (List.length_filter_le _ _).trans (width c hc)

theorem skipped_entails_block {s : State} (width : Binary s.1) {t : Task}
    (distinct : t.1.1.1 ≠ t.1.1.2) (skipped : compatible s t = false) {a : Nat → Bool}
    (model : s.1.eval a = true) : ¬ samePhase t a := by
  intro hit
  unfold samePhase at hit
  obtain ⟨left,right⟩ := Prod.mk.inj hit
  have sat := (DemandedPhases.fix_sat_iff distinct t.2).mpr ⟨a,left,right,model⟩
  have fixed : Binary (DemandedPhases.fix s.1 t.1.1 t.2) := restrict_binary (restrict_binary width _ _) _ _
  have yes := (twoSAT_correct fixed).mpr sat
  change compatible s t = true at yes
  rw [skipped] at yes
  contradiction

private theorem cons_binary {f : CNF Nat} (width : Binary f) (t : Task) : Binary (block t :: f) := by
  intro r present
  rcases List.mem_cons.mp present with rfl | old
  · exact le_rfl
  · exact width r old

theorem advance_binary (f : CNF Nat) (s : State) (t : Task) (width : Binary s.1 ∧ Binary s.2) :
    Binary (advance f s t).1 ∧ Binary (advance f s t).2 := by
  by_cases demand : compatible s t = true
  · cases verdict : localAnswer f t with
    | none => simpa only [advance,demand,ite_true,verdict] using And.intro width.1 (cons_binary width.2 t)
    | some b =>
      cases b
      · simpa only [advance,demand,ite_true,verdict] using And.intro (cons_binary width.1 t) width.2
      · simpa only [advance,demand,ite_true,verdict] using width
  · simpa [advance,demand] using width

theorem advance_iff (f : CNF Nat) (s : State) (t : Task) (a : Nat → Bool)
    (width : Binary s.1) (distinct : t.1.1.1 ≠ t.1.1.2) :
    ((advance f s t).1.eval a = true ↔ s.1.eval a = true ∧
      (localAnswer f t = some false → ¬ samePhase t a)) ∧
    ((lower (advance f s t)).eval a = true ↔ (lower s).eval a = true ∧
      (localAnswer f t ≠ some true → ¬ samePhase t a)) := by
  by_cases demand : compatible s t = true
  · cases verdict : localAnswer f t with
    | none => simp [advance,demand,verdict,lower,CNF.eval_append,CNF.eval_cons,block_holds,and_left_comm,and_comm]
    | some b =>
      cases b <;> simp [advance,demand,verdict,lower,CNF.eval_append,CNF.eval_cons,block_holds,and_comm]
  · have skipped := Bool.eq_false_iff.mpr demand
    have implied : s.1.eval a = true → ¬ samePhase t a := skipped_entails_block width distinct skipped
    have impliedLower (ok : (lower s).eval a = true) : ¬ samePhase t a := by
      rw [lower,CNF.eval_append,Bool.and_eq_true] at ok
      exact implied ok.1
    simp only [advance,demand]
    exact ⟨⟨fun yes => ⟨yes,fun _ => implied yes⟩,And.left⟩,
      ⟨fun yes => ⟨yes,fun _ => impliedLower yes⟩,And.left⟩⟩

theorem fold_binary (f : CNF Nat) (s : State) (ts : List Task) (width : Binary s.1 ∧ Binary s.2) :
    Binary (ts.foldl (advance f) s).1 ∧ Binary (ts.foldl (advance f) s).2 := by
  induction ts generalizing s with
  | nil => exact width
  | cons t ts ih => exact ih _ (advance_binary f s t width)

theorem fold_iff (f : CNF Nat) (s : State) (ts : List Task) (a : Nat → Bool)
    (width : Binary s.1 ∧ Binary s.2) (distinct : ∀ t ∈ ts, t.1.1.1 ≠ t.1.1.2) :
    ((ts.foldl (advance f) s).1.eval a = true ↔ s.1.eval a = true ∧
      ∀ t ∈ ts, localAnswer f t = some false → ¬ samePhase t a) ∧
    ((lower (ts.foldl (advance f) s)).eval a = true ↔ (lower s).eval a = true ∧
      ∀ t ∈ ts, localAnswer f t ≠ some true → ¬ samePhase t a) := by
  induction ts generalizing s with
  | nil => simp
  | cons t tail ih =>
    have step := advance_iff f s t a width.1 (distinct t (by simp))
    have rest := ih (advance f s t) (advance_binary f s t width) (fun q present => distinct q (by simp [present]))
    simp only [List.foldl_cons,List.forall_mem_cons]
    rw [rest.1,rest.2,step.1,step.2]
    tauto

theorem fold_perm (f : CNF Nat) (s : State) {ts us : List Task} (permutation : ts.Perm us)
    (width : Binary s.1 ∧ Binary s.2) (distinct : ∀ t ∈ ts, t.1.1.1 ≠ t.1.1.2) (a : Nat → Bool) :
    (ts.foldl (advance f) s).1.eval a = (us.foldl (advance f) s).1.eval a ∧
      (lower (ts.foldl (advance f) s)).eval a = (lower (us.foldl (advance f) s)).eval a := by
  have first := fold_iff f s ts a width distinct
  have second := fold_iff f s us a width (fun t written => distinct t (permutation.mem_iff.mpr written))
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  · rw [first.1,second.1]
    simp only [permutation.mem_iff]
  · rw [first.2,second.2]
    simp only [permutation.mem_iff]

theorem repeat_eq (f : CNF Nat) (s : State) (ts : List Task)
    (width : Binary s.1 ∧ Binary s.2) (distinct : ∀ t ∈ ts, t.1.1.1 ≠ t.1.1.2) (a : Nat → Bool) :
    let once := ts.foldl (advance f) s
    let twice := ts.foldl (advance f) once
    twice.1.eval a = once.1.eval a ∧ (lower twice).eval a = (lower once).eval a := by
  let once := ts.foldl (advance f) s
  have first := fold_iff f s ts a width distinct
  have second := fold_iff f once ts a (fold_binary f s ts width) distinct
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  · rw [second.1]
    exact ⟨And.left,fun accepted => ⟨accepted,(first.1.mp accepted).2⟩⟩
  · rw [second.2]
    exact ⟨And.left,fun accepted => ⟨accepted,(first.2.mp accepted).2⟩⟩

def run (p : Presentation) : State := (tasks p).foldl (advance p.1) (core p,[])

private theorem advance_length (f : CNF Nat) (s : State) (t : Task) :
    (advance f s t).1.length + (advance f s t).2.length ≤ s.1.length + s.2.length + 1 := by
  by_cases compatiblePhase : compatible s t = true
  · cases verdict : localAnswer f t with
    | none => simp [advance,compatiblePhase,verdict]; omega
    | some b =>
      cases b <;> simp [advance,compatiblePhase,verdict]
      omega
  · simp [advance,compatiblePhase]

private theorem fold_length (f : CNF Nat) (s : State) (ts : List Task) :
    (ts.foldl (advance f) s).1.length + (ts.foldl (advance f) s).2.length ≤ s.1.length + s.2.length + ts.length := by
  induction ts generalizing s with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons,List.length_cons]
    have bound := ih (advance f s t)
    have next := advance_length f s t
    omega

theorem run_length (p : Presentation) : (run p).1.length + (run p).2.length ≤ (core p).length + 4*p.2.length := by
  simpa only [run,Prod.fst,Prod.snd,List.length_nil,Nat.add_zero,tasks_count] using
    fold_length p.1 (core p,[]) (tasks p)

theorem run_iff {p : Presentation} {k : Nat} (valid : ParallelProjection.Valid k p)
    (width : Binary (core p)) (a : Nat → Bool) :
    ((run p).1.eval a = true ↔ (core p).eval a = true ∧
      ∀ t ∈ tasks p, localAnswer p.1 t = some false → ¬ samePhase t a) ∧
    ((lower (run p)).eval a = true ↔ (core p).eval a = true ∧
      ∀ t ∈ tasks p, localAnswer p.1 t ≠ some true → ¬ samePhase t a) := by
  have h := fold_iff p.1 (core p,[]) (tasks p) a ⟨width,by simp [Binary]⟩
    (fun t ht => (valid.allowed t.1 (task_mem.mp ht)).1)
  simpa only [run,lower,Prod.fst,Prod.snd,List.append_nil] using h

theorem project_phases {p : Presentation} {k : Nat} (valid : ParallelProjection.Valid k p) (a : Nat → Bool) :
    (ParallelProjection.project k p).eval a = true ↔ (core p).eval a = true ∧
      ∀ t ∈ tasks p, samePhase t a → (DemandedPhases.innerPhase (p.1,t.1) t.2).Satisfiable := by
  rw [ParallelProjection.project_eval]
  refine and_congr_right fun _ => ?_
  constructor
  · intro all t listed hit
    unfold samePhase at hit
    obtain ⟨left,right⟩ := Prod.mk.inj hit
    have h := (TwoTerminal.summary_eval k p.1 t.1.1 t.1.2 a).mp (all _ (task_mem.mp listed))
    rw [left,right] at h
    exact (TwoTerminal.scan_false_iff_sat
      (TwoTerminal.specification_small (valid.allowed _ (task_mem.mp listed)) _ _)).mp h
  · intro all q listed
    let t : Task := (q,(a q.1.1,a q.1.2))
    have extensions := all t (task_mem.mpr listed) rfl
    apply (TwoTerminal.summary_eval k p.1 q.1 q.2 a).mpr
    exact (TwoTerminal.scan_false_iff_sat (TwoTerminal.specification_small (valid.allowed q listed) _ _)).mpr extensions

theorem sound_envelopes {p : Presentation} {k : Nat} (valid : ParallelProjection.Valid k p)
    (width : Binary (core p)) (a : Nat → Bool) :
    ((lower (run p)).eval a = true → (ParallelProjection.project k p).eval a = true) ∧
    ((ParallelProjection.project k p).eval a = true → (run p).1.eval a = true) := by
  have interface := project_phases valid a
  have facts := run_iff valid width a
  constructor
  · intro lowerModel
    obtain ⟨outer,certified⟩ := facts.2.mp lowerModel
    refine interface.mpr ⟨outer,fun t listed hit => ?_⟩
    have yes : localAnswer p.1 t = some true := by
      by_contra unknown
      exact certified t listed unknown hit
    exact (DemandedPhases.finishUnits_sound yes).mp rfl
  · intro original
    obtain ⟨outer,ext⟩ := interface.mp original
    refine facts.1.mpr ⟨outer,fun t listed rejected hit => ?_⟩
    exact Bool.noConfusion ((DemandedPhases.finishUnits_sound rejected).mpr (ext t listed hit))

theorem gap_requires_unknown {p : Presentation} {k : Nat} (valid : ParallelProjection.Valid k p)
    (width : Binary (core p)) {a : Nat → Bool} (possible : (run p).1.eval a = true)
    (noCertificate : ¬ (lower (run p)).Satisfiable) :
    ∃ t ∈ tasks p, samePhase t a ∧ localAnswer p.1 t = none := by
  by_contra absent
  apply noCertificate
  have facts := run_iff valid width a
  obtain ⟨outer,failed⟩ := facts.1.mp possible
  refine ⟨a,facts.2.mpr ⟨outer,fun t ht noTrue same => ?_⟩⟩
  cases verdict : localAnswer p.1 t with
  | none => exact absent ⟨t,ht,same,verdict⟩
  | some result =>
    cases result
    · exact failed t ht verdict same
    · exact noTrue verdict

def decideState (s : State) : Option Bool :=
  if TwoSAT.solve (lower s) then some true else
  if TwoSAT.solve s.1 then none else some false

def solve (p : Presentation) : Option Bool :=
  if ParallelProjection.openLayout p && (core p).all (fun r => decide (r.length ≤ 2)) then decideState (run p) else none

theorem solve_sound {p : Presentation} {b : Bool} (hit : solve p = some b) : b = true ↔ p.1.Satisfiable := by
  let guard := ParallelProjection.openLayout p && (core p).all (fun r => decide (r.length ≤ 2))
  have passed : (if guard then decideState (run p) else none) = some b := hit
  have ready : guard = true := by
    by_contra n
    have impossible : (none : Option Bool) = some b := by simpa only [n,ite_false] using passed
    cases impossible
  have gate : ParallelProjection.openLayout p = true ∧ Binary (core p) := by
    simpa only [guard,Binary,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using ready
  have valid := (ParallelProjection.openLayout_iff p).mp gate.1
  have widths := fold_binary p.1 (core p,[]) (tasks p) ⟨gate.2,by simp [Binary]⟩
  have lowWidth : Binary (lower (run p)) := by
    intro r present
    rcases List.mem_append.mp present with positive | remaining
    · exact widths.1 r positive
    · exact widths.2 r remaining
  have report : decideState (run p) = some b := by simpa only [ready,ite_true] using passed
  by_cases accepts : TwoSAT.solve (lower (run p)) = true
  · have bit : b = true := (Option.some.inj (by simpa only [decideState,accepts,ite_true] using report)).symm
    obtain ⟨a,low⟩ := (twoSAT_correct lowWidth).mp accepts
    obtain ⟨w,_,model⟩ := (ParallelProjection.project_exact valid a).mp ((sound_envelopes valid gate.2 a).1 low)
    exact ⟨fun _ => ⟨w,model⟩,fun _ => bit⟩
  · by_cases feasible : TwoSAT.solve (run p).1 = true
    · simp [decideState,accepts,feasible] at report
    · have bit : b = false := (Option.some.inj (by simpa [decideState,accepts,feasible] using report)).symm
      have bad : ¬ p.1.Satisfiable := by
        rintro ⟨a,model⟩
        have projected := (ParallelProjection.project_exact valid a).mpr ⟨a,fun _ _ => rfl,model⟩
        exact feasible ((twoSAT_correct widths.1).mpr ⟨a,(sound_envelopes valid gate.2 a).2 projected⟩)
      simp [bit,bad]

end CanonicalResidual.PhaseEnvelopes

#print axioms CanonicalResidual.PhaseEnvelopes.fold_iff
#print axioms CanonicalResidual.PhaseEnvelopes.fold_perm
#print axioms CanonicalResidual.PhaseEnvelopes.repeat_eq
#print axioms CanonicalResidual.PhaseEnvelopes.run_length
#print axioms CanonicalResidual.PhaseEnvelopes.sound_envelopes
#print axioms CanonicalResidual.PhaseEnvelopes.gap_requires_unknown
#print axioms CanonicalResidual.PhaseEnvelopes.solve_sound
