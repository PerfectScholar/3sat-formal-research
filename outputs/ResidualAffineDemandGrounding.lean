import ResidualAffineHallPairFeedbackNative

/-! Use each distinct demand literal once to ground a whole mixed phase. -/
namespace CanonicalResidual.AffineHallDemands.DemandGrounding

open Cslib.Logic.PL Cslib.Complexity PhaseJoin ProjectionWidth BinaryTorsoPath
open AffineClauseVolume (Satisfiable)
open PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair

set_option maxHeartbeats 1300000

abbrev Job := Mixed × (CNF Nat × Clause Nat)
abbrev Reports := List (Literal Nat × Option Bool)

def prepare (s : Mixed) : Job :=
  let f := Relaxation.binaryFrame s
  (s,consequenceTable f,GuardImplicationTable.vertices f)

def forced (j : Job) (l : Literal Nat) : Clause Nat :=
  l :: j.2.2.filter fun m => BinaryAffine.blocked j.2.1 [l,Unate.flip m]

def grounded (j : Job) (l : Literal Nat) : Mixed := ContextGround.rewrite j.1 (forced j l)

def thin (s : Mixed) : Bool := s.1.all Split.narrowRow && s.2.all AffineBinaryAbsorption.binary

def inspect (s : Mixed) : Option Bool :=
  if TwoSAT.solve (Relaxation.binaryQuery s) then
    if thin s then some true else none
  else some false

def phase (j : Job) (l : Literal Nat) : Option Bool := inspect (grounded j l)

def demandRows (s : Mixed) : CNF Nat :=
  demands s.1 ++ s.2.filter (fun r => !AffineBinaryAbsorption.binary r)

def catalogue (rows : CNF Nat) : Clause Nat := rows.flatten.dedup

def reports (j : Job) (rows : CNF Nat) : Reports := (catalogue rows).map fun l => (l,phase j l)

def verdict (rows : CNF Nat) (replies : Reports) : Option Bool :=
  if replies.any (fun r => r.2 == some true) then some true
  else if rows.any (fun r => r.all (fun l => replies.contains (l,some false))) then some false
  else none

def scan (s : Mixed) : Option Bool :=
  let rows := demandRows s
  verdict rows (reports (prepare s) rows)

theorem demand_rows_sound (s : Mixed) {a : Nat → Bool} (affine : s.1.Holds a) (ordinary : s.2.eval a = true) :
    (demandRows s).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r seen
  rcases List.mem_append.mp seen with parity | clause
  · exact (CNF.eval_eq_true_iff ..).mp (demand_sound _ affine) _ parity
  · exact (CNF.eval_eq_true_iff ..).mp ordinary _ (List.mem_filter.mp clause).1

theorem forced_sound (s : Mixed) {l : Literal Nat} {a : Nat → Bool}
    (board : s.1.Holds a) (ordinary : s.2.eval a = true) (on : a l.1 = l.2) :
    BoundaryStates.Fits a (forced (prepare s) l) := by
  have frame := Relaxation.binary_frame_keeps (s := s) (a := a) ⟨board,ordinary⟩
  have table := table_sound (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) frame
  intro m used
  rcases List.mem_cons.mp used with rfl | derived
  · exact on
  · apply Classical.byContradiction
    intro off
    have opposite : a (Unate.flip m).1 = (Unate.flip m).2 := by
      rcases m with ⟨v,b⟩
      cases b <;> cases state : a v <;> simp_all [Unate.flip]
    have fits : BoundaryStates.Fits a [l,Unate.flip m] := by
      intro k hk
      rcases List.mem_pair.mp hk with rfl | rfl
      · exact on
      · exact opposite
    have clear := PairFeedback.model_unblocked table fits
    exact Bool.false_ne_true (clear.symm.trans (List.mem_filter.mp derived).2)

theorem grounded_exact (s : Mixed) (l : Literal Nat) (a : Nat → Bool) :
    (grounded (prepare s) l).1.Holds a ∧ (grounded (prepare s) l).2.eval a = true ↔
      s.1.Holds a ∧ s.2.eval a = true ∧ a l.1 = l.2 := by
  rw [grounded,ContextGround.rewrite_exact]
  constructor
  · rintro ⟨affine,ordinary,ready⟩
    exact ⟨affine,ordinary,ready l List.mem_cons_self⟩
  · rintro ⟨affine,ordinary,on⟩
    exact ⟨affine,ordinary,forced_sound s affine ordinary on⟩

theorem thin_binary_exact (s : Mixed) (small : thin s = true) (a : Nat → Bool) :
    (Relaxation.binaryQuery s).eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true := by
  obtain ⟨rows,ordinary⟩ := Bool.and_eq_true_iff.mp small
  have wholeBoard : Relaxation.narrowBoard s = s.1 := List.filter_eq_self.mpr
    (fun e used => List.all_eq_true.mp rows e used)
  have wholeFrame : Relaxation.binaryFrame s = s.2 := List.filter_eq_self.mpr
    (fun r used => List.all_eq_true.mp ordinary r used)
  rw [Relaxation.binary_query_exact,wholeBoard,wholeFrame,and_comm]

theorem inspect_exact {s : Mixed} {b : Bool} (hit : inspect s = some b) : b = true ↔ Satisfiable s := by
  cases ans : TwoSAT.solve (Relaxation.binaryQuery s) with
  | false =>
    have off : b = false := by simpa [inspect,ans] using hit.symm
    subst b
    exact iff_of_false Bool.false_ne_true (by
      rintro ⟨a,board,ordinary⟩
      have yes := (TwoSAT.solve_eq_true_iff _).mpr
        ⟨Relaxation.binary_query_width s,⟨a,Relaxation.binary_query_keeps ⟨board,ordinary⟩⟩⟩
      exact Bool.false_ne_true (ans.symm.trans yes))
  | true =>
    cases ok : thin s
    · simp [inspect,ans,ok] at hit
    · have on : b = true := by simpa [inspect,ans,ok] using hit.symm
      subst b
      obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp ans).2
      exact iff_of_true rfl ⟨a,(thin_binary_exact s ok a).mp model⟩

theorem phase_exact {s : Mixed} {l : Literal Nat} {b : Bool}
    (hit : phase (prepare s) l = some b) :
    b = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ a l.1 = l.2 :=
  (inspect_exact hit).trans (exists_congr (grounded_exact s l))

theorem phase_of_thin (j : Job) (l : Literal Nat) (small : thin (grounded j l) = true) :
    phase j l = some (TwoSAT.solve (Relaxation.binaryQuery (grounded j l))) := by
  cases solved : TwoSAT.solve (Relaxation.binaryQuery (grounded j l)) <;> simp [phase,inspect,small,solved]

theorem catalogue_nodup (rows : CNF Nat) : (catalogue rows).Nodup := List.nodup_dedup _

theorem report_count (j : Job) (rows : CNF Nat) : (reports j rows).length ≤ rows.flatten.length := by
  rw [reports,List.length_map]
  exact (List.dedup_sublist _).length_le

theorem report_exact {s : Mixed} {rows : CNF Nat} {l : Literal Nat} {b : Bool} :
    (l,some b) ∈ reports (prepare s) rows ↔ l ∈ rows.flatten ∧ phase (prepare s) l = some b := by
  constructor
  · intro seen
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp seen
    obtain ⟨rfl,hit⟩ := Prod.mk.inj eq
    exact ⟨List.mem_dedup.mp hm,hit⟩
  · rintro ⟨seen,hit⟩
    exact List.mem_map.mpr ⟨l,List.mem_dedup.mpr seen,by rw [hit]⟩

theorem scan_exact {s : Mixed} {b : Bool} (hit : scan s = some b) : b = true ↔ Satisfiable s := by
  change verdict (demandRows s) (reports (prepare s) (demandRows s)) = some b at hit
  unfold verdict at hit
  split at hit
  · rename_i found
    obtain rfl := Option.some.inj hit
    obtain ⟨answer,listed,yes⟩ := List.any_eq_true.mp found
    have accepted : answer.2 = some true := beq_iff_eq.mp yes
    have printed : (answer.1,some true) ∈ reports (prepare s) (demandRows s) := by
      rw [← accepted]
      exact listed
    obtain ⟨a,affine,ordinary,_⟩ := (phase_exact (report_exact.mp printed).2).mp rfl
    exact iff_of_true rfl ⟨a,affine,ordinary⟩
  · split at hit
    · rename_i found
      obtain rfl := Option.some.inj hit
      obtain ⟨row,used,dead⟩ := List.any_eq_true.mp found
      exact iff_of_false Bool.false_ne_true (by
        rintro ⟨a,affine,ordinary⟩
        have trueRow := (CNF.eval_eq_true_iff ..).mp (demand_rows_sound s affine ordinary) row used
        obtain ⟨l,inRow,satisfied⟩ := (Clause.eval_eq_true_iff ..).mp trueRow
        have reported := List.contains_iff_mem.mp (List.all_eq_true.mp dead l inRow)
        exact Bool.false_ne_true ((phase_exact (report_exact.mp reported).2).mpr ⟨a,affine,ordinary,satisfied⟩))
    · contradiction

theorem scan_accepts_phase {s : Mixed} {l : Literal Nat} (listed : l ∈ (demandRows s).flatten)
    (found : phase (prepare s) l = some true) : scan s = some true := by
  change verdict (demandRows s) (reports (prepare s) (demandRows s)) = some true
  have yes : (reports (prepare s) (demandRows s)).any (fun r => r.2 == some true) = true :=
    List.any_eq_true.mpr ⟨(l,some true),report_exact.mpr ⟨listed,found⟩,by simp⟩
  simp [verdict,yes]

theorem scan_rejects_demand {s : Mixed} {r : Clause Nat} (listed : r ∈ demandRows s)
    (all : ∀ l ∈ r, phase (prepare s) l = some false) : scan s = some false := by
  have no : ¬ Satisfiable s := by
    rintro ⟨a,affine,ordinary⟩
    obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp (demand_rows_sound s affine ordinary) r listed)
    exact Bool.false_ne_true ((phase_exact (all l used)).mpr ⟨a,affine,ordinary,on⟩)
  let ds := demandRows s
  let rs := reports (prepare s) ds
  have exhausted : ds.any (fun c => c.all (fun l => rs.contains (l,some false))) = true := by
    apply List.any_eq_true.mpr
    refine ⟨r,listed,List.all_eq_true.mpr fun l used => ?_⟩
    exact List.contains_iff_mem.mpr (report_exact.mpr ⟨List.mem_flatten.mpr ⟨r,listed,used⟩,all l used⟩)
  have noAccept : rs.any (fun reply => reply.2 == some true) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have hit : scan s = some true := by change verdict ds rs = some true; simp [verdict,yes]
    exact no ((scan_exact hit).mp rfl)
  change verdict ds rs = some false
  simp only [verdict,noAccept,exhausted,Bool.false_eq_true,ite_false,ite_true]

theorem scan_total_of_narrow_demand {s : Mixed} {r : Clause Nat} (listed : r ∈ demandRows s)
    (small : ∀ l ∈ r, thin (grounded (prepare s) l) = true) : (scan s).isSome = true := by
  by_cases sat : Satisfiable s
  · obtain ⟨a,affine,ordinary⟩ := sat
    obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp (demand_rows_sound s affine ordinary) r listed)
    have answer := phase_of_thin (prepare s) l (small l used)
    have trueAnswer := (phase_exact answer).mpr ⟨a,affine,ordinary,on⟩
    rw [trueAnswer] at answer
    simp [scan_accepts_phase (List.mem_flatten.mpr ⟨r,listed,used⟩) answer]
  · have failed (l : Literal Nat) (used : l ∈ r) : phase (prepare s) l = some false := by
      have answer := phase_of_thin (prepare s) l (small l used)
      have falseAnswer := Bool.eq_false_iff.mpr (fun yes => by
        obtain ⟨a,affine,ordinary,_⟩ := (phase_exact answer).mp yes
        exact sat ⟨a,affine,ordinary⟩)
      simpa only [falseAnswer] using answer
    simp [scan_rejects_demand listed failed]

def attempt (s : Mixed) : Option Bool := (inspect s).orElse fun _ => scan s

theorem attempt_exact {s : Mixed} {b : Bool} (hit : attempt s = some b) : b = true ↔ Satisfiable s := by
  cases old : inspect s with
  | none => exact scan_exact (by simpa [attempt,old] using hit)
  | some c =>
    have eq : c = b := by simpa [attempt,old] using hit
    subst c
    exact inspect_exact old

theorem attempt_of_scan {s : Mixed} {b : Bool} (hit : scan s = some b) : attempt s = some b := by
  cases old : inspect s with
  | none => simpa [attempt,old] using hit
  | some c =>
    have agrees : c = true ↔ b = true := (inspect_exact old).trans (scan_exact hit).symm
    simp [attempt,old,Bool.eq_iff_iff.mpr agrees]

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt (Raw.decode f)).orElse fun _ => PairFeedback.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact PairFeedback.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : PairFeedback.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (PairFeedback.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.AffineHallDemands.DemandGrounding
