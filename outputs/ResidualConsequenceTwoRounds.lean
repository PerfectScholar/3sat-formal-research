import ResidualConsequenceClosureFixtures
import ResidualAffineScopeTransport

/-! Two rounds are needed when two selector bits guard four independent affine networks. -/
namespace CanonicalResidual.ConsequenceClosure

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (assumptions certifies assumptions_false fixEquation fix_holds)

private abbrev Lane := Fin 4
private def lanes : List Lane := List.finRange 4
private def shiftName (j : Lane) (v : Nat) := 10*j.val+v
private def firstBit (j : Lane) : Bool := decide (2 ≤ j.val)
private def secondBit (j : Lane) : Bool := decide (j.val % 2 = 1)
private def flag (j : Lane) := 42+j.val
private def outputName : Nat := 46
private def output : Clause Nat := [(outputName,true)]

private def controlsAt (j : Lane) : CNF Nat :=
  [[(flag j,false),(40,firstBit j)],[(flag j,false),(41,secondBit j)],
   [(40,!firstBit j),(41,!secondBit j),(flag j,true)]]

private def guardsAt (j : Lane) : CNF Nat :=
  [[(flag j,false),(outputName,true),(shiftName j 3,true)],
   [(flag j,false),(outputName,true),(shiftName j 6,false)]]

private def controls := lanes.flatMap controlsAt
private def guards := lanes.flatMap guardsAt

def fourNetworks : CNF Nat :=
  (lanes.flatMap fun j => twinInput.relabel (shiftName j)) ++ (controls ++ guards)

private def modelAt (j : Lane) (v : Nat) : Bool :=
  if v = 40 then firstBit j else if v = 41 then secondBit j
  else decide (v = outputName ∨ v = flag j)

private theorem modelAt_holds (j : Lane) : fourNetworks.eval (modelAt j) = true := by
  fin_cases j <;> decide

private theorem output_on (j : Lane) : modelAt j outputName = true := by
  fin_cases j <;> decide

private def alternate (j : Lane) := Function.update (modelAt j) outputName false

private def fixOthers (j : Lane) : List (Literal Nat) :=
  ((List.range 47).filter fun v => decide (v/10 ≠ j.val)).map fun v => (v,alternate j v)

private theorem fixed_mem (j : Lane) {v : Nat} (small : v < 47) (outside : v/10 ≠ j.val) :
    (v,alternate j v) ∈ fixOthers j :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr small,decide_eq_true outside⟩)

private theorem fixed_agrees (j : Lane) {l : Literal Nat} (h : l ∈ fixOthers j) : l.2 = alternate j l.1 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

private def mismatched (j : Lane) : CNF Nat :=
  (twinInput.relabel (shiftName j)) ++ [[(shiftName j 3,true)],[(shiftName j 6,false)]]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem restricted_network (j : Lane) :
    fourNetworks.restrictList (fixOthers j) = mismatched j := by
  fin_cases j <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem mismatch_declines (j : Lane) : Probe.scan 2 (mismatched j) = false := by
  fin_cases j <;> decide

set_option maxRecDepth 12000 in
private theorem smallLabel (v : Nat) (h : v ∈ fourNetworks.distinctVars) : v < 47 := by
  have bound : fourNetworks.distinctVars.all (fun w => decide (w < 47)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp bound v h)

private theorem pool_labels {e : AffineEquation Nat} (used : e ∈ (prepare fourNetworks).2.2) :
    e.vars.length ≤ 3 ∧ ∀ v ∈ e.vars, v < 47 := by
  obtain ⟨vs,offered,eq⟩ := List.mem_flatMap.mp used
  rcases (show e = ⟨vs,false⟩ ∨ e = ⟨vs,true⟩ by simpa [AffineScopes.alternatives] using eq) with rfl | rfl
  all_goals
    obtain ⟨width,present⟩ := mem_shortWords.mp offered
    exact ⟨width,fun v hv => smallLabel v (present hv)⟩

private theorem unused_lane (vs : List Nat) (small : vs.length ≤ 3) :
    ∃ j : Lane, ∀ v ∈ vs, v/10 ≠ j.val := by
  let occupied := (vs.map (· / 10)).toFinset
  have size : occupied.card ≤ vs.length := by
    simpa only [List.length_map] using List.toFinset_card_le (vs.map (· / 10))
  have larger : occupied.card < (Finset.range 4).card := by simp; omega
  obtain ⟨j,hj,missing⟩ := Finset.exists_mem_notMem_of_card_lt_card larger
  exact ⟨⟨j,Finset.mem_range.mp hj⟩,fun v hv eq => missing
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,eq⟩))⟩

private theorem restrictList_append (a b : CNF Nat) (ps : List (Literal Nat)) :
    (a++b).restrictList ps = a.restrictList ps ++ b.restrictList ps := by
  induction ps generalizing a b with
  | nil => rfl
  | cons p rest ih =>
    have dist : (a++b).restrict p.1 p.2 = a.restrict p.1 p.2 ++ b.restrict p.1 p.2 := by
      simp [CNF.restrict, List.filter_append, List.map_append]
    rw [CNF.restrictList_cons, dist, ih]
    rfl

private theorem empty_after (ps : List (Literal Nat)) : CNF.restrictList ([] : CNF Nat) ps = [] := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem unit_consumed {a : Nat → Bool} {ps : List (Literal Nat)} {v : Nat}
    (hit : (v,a v) ∈ ps) (consistent : ∀ l ∈ ps, l.2 = a l.1) :
    CNF.restrictList [[(v,a v)]] ps = [] := by
  induction ps with
  | nil => simp at hit
  | cons head rest ih =>
    obtain ⟨u,b⟩ := head
    have sameBit : b = a u := consistent _ List.mem_cons_self
    by_cases eq : u = v
    · subst u
      subst b
      change (CNF.restrict [[(v,a v)]] v (a v)).restrictList rest = []
      have removed : CNF.restrict [[(v,a v)]] v (a v) = [] := by simp [CNF.restrict]
      rw [removed,empty_after]
    · have unaffected : CNF.restrict [[(v,a v)]] u b = [[(v,a v)]] := by
        simp [CNF.restrict, eq, Ne.symm eq]
      rw [CNF.restrictList_cons, unaffected]
      exact ih ((List.mem_cons.mp hit).resolve_left (fun h => eq ((congrArg Prod.fst h).symm)))
        (fun l hl => consistent l (List.mem_cons_of_mem _ hl))

private theorem assumptions_consumed {r : Clause Nat} {a : Nat → Bool} {ps : List (Literal Nat)}
    (no : r.eval a = false) (present : ∀ l ∈ r, (l.1,a l.1) ∈ ps)
    (consistent : ∀ l ∈ ps, l.2 = a l.1) : (assumptions r).restrictList ps = [] := by
  induction r with
  | nil => exact empty_after _
  | cons l rest ih =>
    obtain ⟨head,tail⟩ := Bool.or_eq_false_iff.mp (by simpa only [Clause.eval_cons] using no)
    have bit : a l.1 = !l.2 := by
      cases h : a l.1 <;> cases b : l.2 <;> simp_all [Literal.eval]
    change CNF.restrictList ([[(l.1,!l.2)]] ++ assumptions rest) ps = []
    rw [restrictList_append, ← bit, unit_consumed (present l List.mem_cons_self) consistent,
      ih tail (fun q hq => present q (List.mem_cons_of_mem _ hq))]
    rfl

private theorem declined_after_projection {r : Clause Nat} (j : Lane)
    (value : r.eval (alternate j) = false)
    (support : ∀ l ∈ r, l.1 < 47 ∧ l.1/10 ≠ j.val) :
    certifies fourNetworks r = false := by
  apply Bool.eq_false_iff.mpr
  intro found
  have proof := (Probe.scan_trace 2 _ found).restrictList (fixOthers j)
  have removed := assumptions_consumed value
    (fun l hl => fixed_mem j (support l hl).1 (support l hl).2)
    (fun _ h => fixed_agrees j h)
  rw [restrictList_append, removed, restricted_network] at proof
  have yes := Probe.trace_scan 2 _ proof
  change Probe.scan 2 (mismatched j) = true at yes
  cases (mismatch_declines j).symm.trans yes

private theorem flip_charge (total rhs coefficient : Bool) :
    total = rhs + coefficient * true →
      (total = rhs + coefficient * false ↔ coefficient = false) := by
  cases total <;> cases rhs <;> cases coefficient <;> decide

private theorem opposite_eq {e : AffineEquation Nat} (j : Lane)
    (holds : e.Holds (modelAt j)) :
    (e.Holds (alternate j) ↔ XORSAT.coefficient e.vars outputName = false) := by
  have unchanged : Function.update (modelAt j) outputName true = modelAt j := by
    rw [← output_on j, Function.update_eq_self]
  have trueH : e.Holds (Function.update (modelAt j) outputName true) := by
    rw [unchanged]
    exact holds
  have yes := (fix_holds outputName true e (modelAt j)).mpr trueH
  unfold alternate
  rw [← fix_holds outputName false e (modelAt j)]
  simp only [fixEquation, AffineEquation.Holds] at yes ⊢
  exact flip_charge _ _ _ yes

private theorem certified_independent {e : AffineEquation Nat}
    (used : e ∈ inferred (prepare fourNetworks).2.2 fourNetworks) :
    XORSAT.coefficient e.vars outputName = false := by
  obtain ⟨pool,certified⟩ := List.mem_filter.mp used
  obtain ⟨width,inside⟩ := pool_labels pool
  obtain ⟨lane,avoid⟩ := unused_lane e.vars width
  have holds := AffineScopes.checked_holds (modelAt_holds lane) certified
  by_contra nonzero
  have no : ¬ (AffineScopes.clauses e.vars e.rhs).eval (alternate lane) = true :=
    fun model => nonzero ((opposite_eq lane holds).mp ((AffineScopes.clauses_eval ..).mp model))
  have wrong : ∃ r ∈ AffineScopes.clauses e.vars e.rhs, r.eval (alternate lane) = false := by
    by_contra missing
    apply no
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases eq : r.eval (alternate lane)
    · exact (missing ⟨r,hr,eq⟩).elim
    · rfl
  obtain ⟨r,used,failed⟩ := wrong
  have names := AffineScopes.scopes_of_clause used
  have failure := declined_after_projection lane failed (fun l hl => by
    have live : l.1 ∈ e.vars := names ▸ List.mem_map_of_mem hl
    exact ⟨inside l.1 live,avoid l.1 live⟩)
  have accepted := (AffineScopes.checked_iff.mp certified).2 r used
  simp [failure] at accepted

private theorem output_probe_fails : certifies fourNetworks output = false := by
  apply declined_after_projection 0 (by decide)
  intro l h
  have eq : l = (outputName,true) := List.mem_singleton.mp h
  subst l
  decide

private theorem output_affine_fails :
    affineImplies (inferred (prepare fourNetworks).2.2 fourNetworks) output = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have model : (inferred (prepare fourNetworks).2.2 fourNetworks).Holds (alternate 0) := by
    intro e he
    exact (opposite_eq 0 (inferred_holds (modelAt_holds 0) e he)).mpr (certified_independent he)
  have impossible := affineImplies_sound yes model
  have no : output.eval (alternate 0) = false := by decide
  simp [no] at impossible

theorem output_absent_first : output ∉ atRound (prepare fourNetworks) 1 := by
  rw [atRound_succ]
  intro used
  have test := (List.mem_filter.mp used).2
  change keepRow (fourNetworks ++ []) []
    (inferred (prepare fourNetworks).2.2 (fourNetworks ++ [])) output = true at test
  simp [keepRow, output_probe_fails, output_affine_fails] at test

private def ends (j : Lane) : Clause Nat := terminalClause.relabel (shiftName j)

private def laneEquations (j : Lane) : XORSAT.System :=
  twinChains.map (fun e => ⟨e.vars.map (shiftName j),e.rhs⟩)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem ends_learned (j : Lane) : ends j ∈ atRound (prepare fourNetworks) 1 := by
  have known : (laneEquations j).all (fun e => decide (e.vars.length ≤ 3) &&
      e.vars.all (fun v => decide (v ∈ fourNetworks.distinctVars)) &&
      AffineScopes.checked fourNetworks e) = true := by fin_cases j <;> decide
  have implied : affineImplies (laneEquations j) (ends j) = true := by fin_cases j <;> decide
  have offered : (ends j).all (fun l => decide (l.1 ∈ fourNetworks.distinctVars)) = true := by
    fin_cases j <;> decide
  rw [atRound_succ]
  apply step_affine (row_offered (by fin_cases j <;> decide)
    (fun l hl => of_decide_eq_true (List.all_eq_true.mp offered l hl)))
  apply affineImplies_mono (es := laneEquations j) _ implied
  intro e he
  obtain ⟨shape,pass⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp known e he)
  obtain ⟨width,live⟩ := Bool.and_eq_true_iff.mp shape
  exact List.mem_filter.mpr ⟨equation_offered (of_decide_eq_true width)
    (fun v hv => of_decide_eq_true (List.all_eq_true.mp live v hv)),by
      change AffineScopes.checked (fourNetworks ++ []) e = true
      simpa only [List.append_nil] using pass⟩

private def endRows : CNF Nat := lanes.map ends

private def selectedProof : CNF Nat := (controls ++ guards) ++ endRows

set_option maxRecDepth 20000 in
private theorem selectedProof_closes : certifies selectedProof output = true := by
  apply Probe.trace_scan 2
  apply Probe.Trace.split 40
  all_goals apply Probe.Trace.split 41
  all_goals
    apply Probe.scan_trace 0
    decide

set_option maxRecDepth 12000 in
theorem output_present_second : output ∈ atRound (prepare fourNetworks) 2 := by
  rw [atRound_succ]
  have offered : output ∈ (prepare fourNetworks).2.1 :=
    row_offered (by decide) (by
      intro l used
      have eq : l = (outputName,true) := List.mem_singleton.mp used
      subst l
      decide)
  apply step_probed offered
  apply certifies_mono (f := selectedProof) _ selectedProof_closes
  intro r used
  rcases List.mem_append.mp used with gate | parity
  · exact List.mem_append_left _ (List.mem_append_right _ gate)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp parity
    exact List.mem_append_right _ (ends_learned j)

end CanonicalResidual.ConsequenceClosure

#print axioms CanonicalResidual.ConsequenceClosure.output_absent_first
#print axioms CanonicalResidual.ConsequenceClosure.output_present_second
