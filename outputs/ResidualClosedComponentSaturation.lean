import ResidualClosedComponentSqueezePort
import ResidualTrailRestriction

/-! Repeat the cuts with an active-name rank and a uniform intermediate size bound. -/
namespace CanonicalResidual.ClosedComponentSqueeze.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows mem_outside)
open SemanticSupport.NeutralFlood (Fits pinned)
open SemanticSupport.ForcedFlood (guard_row_kind)
open SemanticSupport.ForcedFlood.Detach (learned squeeze squeeze_origin)

set_option maxHeartbeats 1450000

private theorem one_restrict_bits (f : CNF Nat) (v : Nat) (b : Bool) :
    (encCNF (f.restrict v b)).length ≤ (encCNF f).length :=
  (length_encList_map_le _ _ fun _ _ =>
    length_encList_sublist BatchBinary.encLit List.filter_sublist).trans
    (length_encList_sublist BatchBinary.encRow List.filter_sublist)

private theorem restrict_bits (f : CNF Nat) (ps : Clause Nat) :
    (encCNF (f.restrictList ps)).length ≤ (encCNF f).length := by
  induction ps generalizing f with
  | nil => exact le_rfl
  | cons l tail ih =>
    exact (ih (f.restrict l.1 l.2)).trans (one_restrict_bits f l.1 l.2)

private theorem trim_keeps_empty {cap : Nat} {f : CNF Nat} (has : [] ∈ f) : [] ∈ trim cap f := by
  cases test : rejects cap (f,small cap f)
  · exact (show [] ∈ TwoTerminal.outsideRows f (small cap f).flatten from
      mem_outside.mpr ⟨has,by simp⟩) |> fun h => by simpa [trim,trimWith,test] using h
  · simp [trim,trimWith,test]

private theorem restrict_keeps_empty {f : CNF Nat} (has : [] ∈ f) (ps : Clause Nat) :
    [] ∈ f.restrictList ps := by
  induction ps generalizing f with
  | nil => exact has
  | cons l tail ih =>
    exact ih (CNF.mem_restrict.mpr ⟨[],has,by simp,by simp⟩)

private theorem squeeze_keeps_empty {cap : Nat} {f : CNF Nat} (has : [] ∈ f) : [] ∈ squeeze cap f := by
  rw [squeeze,CNF.unitPropagate_eq_restrictList]
  exact restrict_keeps_empty (List.mem_append_left _ has) _

private theorem trim_bits {cap : Nat} {f : CNF Nat} (clean : [] ∉ trim cap f) :
    (encCNF (trim cap f)).length ≤ (encCNF f).length := by
  cases test : rejects cap (f,small cap f)
  · rw [trim,trimWith,ite_eq_right (by simp [test])]
    exact length_encList_sublist BatchBinary.encRow
      (show (TwoTerminal.outsideRows f (small cap f).flatten).Sublist f from List.filter_sublist)
  · exact (clean (by simp [trim,trimWith,test])).elim

private theorem squeeze_bits {cap : Nat} {f : CNF Nat} (clean : [] ∉ squeeze cap f) :
    (encCNF (squeeze cap f)).length ≤ (encCNF f).length := by
  let ps := (f ++ learned cap f).unitTrail
  have split : squeeze cap f = f.restrictList ps ++ (learned cap f).restrictList ps := by
    rw [squeeze,CNF.unitPropagate_eq_restrictList,TrailRestriction.list_distribute]
  have gone : (learned cap f).restrictList ps = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    have united : r ∈ squeeze cap f := split.symm ▸ List.mem_append_right _ used
    have notZero : r ≠ [] := fun eq => clean (eq ▸ united)
    obtain ⟨old,ho,formed⟩ := HornPair.restrictList_view used
    have sub : r.Sublist old := formed ▸ List.filter_sublist
    rcases guard_row_kind ho with rfl | ⟨_,_,rfl⟩
    · exact notZero (List.sublist_nil.mp sub)
    · have le : r.length ≤ 1 := by simpa using sub.length_le
      have pos := List.length_pos_of_ne_nil notZero
      exact CNF.length_ne_one_of_mem_unitPropagate united (by omega)
  rw [split,gone,List.append_nil]
  exact restrict_bits _ _

theorem normalization_bits {cap : Nat} {f : CNF Nat} (clean : [] ∉ normalize cap f) :
    (encCNF (normalize cap f)).length ≤ (encCNF f).length := by
  have mid : [] ∉ squeeze cap (trim cap f) := fun h => clean (trim_keeps_empty h)
  have first : [] ∉ trim cap f := fun h => mid (squeeze_keeps_empty h)
  exact (trim_bits clean).trans ((squeeze_bits mid).trans (trim_bits first))

private theorem strict_vars_subset {g f : CNF Nat} (sub : g.vars ⊆ f.vars)
    {v : Nat} (old : v ∈ f.vars) (absent : v ∉ g.vars) : g.numVars < f.numVars := by
  have contained : g.distinctVars.toFinset ⊆ f.distinctVars.toFinset := fun _ h =>
    List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr (sub (CNF.mem_distinctVars.mp (List.mem_toFinset.mp h))))
  have diff : g.distinctVars.toFinset ≠ f.distinctVars.toFinset :=
    fun eq => absent (CNF.mem_distinctVars.mp (List.mem_toFinset.mp (eq.symm ▸
      List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr old))))
  have count := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨contained,diff⟩)
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using count

theorem normalize_live {cap : Nat} {f : CNF Nat} : (normalize cap f).vars ⊆ (trim cap f).vars := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  have nonempty := List.ne_nil_of_mem hl
  obtain ⟨p,hp,sub⟩ := squeeze_origin (trim_origin hr nonempty).1 nonempty
  exact CNF.mem_vars.mpr ⟨p,hp,b,sub.subset hl⟩

theorem normalize_live_source {cap : Nat} {f : CNF Nat} : (normalize cap f).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (normalize_live used)
  exact CNF.mem_vars.mpr ⟨r,(trim_origin hr (List.ne_nil_of_mem hl)).1,b,hl⟩

attribute [local irreducible] normalize

abbrev State := CNF Nat × Bool

def finish (p : CNF Nat × CNF Nat) : State :=
  if Probe.emptyRow p.2 then ([[]],true)
  else if p.2.numVars < p.1.numVars then (p.2,false) else (p.1,true)

def advance (cap : Nat) (s : State) : State :=
  if s.2 then s else finish (s.1,normalize cap s.1)

def result (cap : Nat) (f : CNF Nat) : CNF Nat := ((advance cap)^[f.numVars+1] (f,false)).1

def Settled (cap : Nat) (f : CNF Nat) : Prop :=
  [] ∈ f ∨ f.numVars ≤ (normalize cap f).numVars

private theorem outcome (cap : Nat) (s : State) (stable : s.2 = true → Settled cap s.1) :
    ((advance cap s).1.Satisfiable ↔ s.1.Satisfiable) ∧
    (if (advance cap s).2 then Settled cap (advance cap s).1
     else (advance cap s).1.numVars < s.1.numVars) := by
  by_cases done : s.2 = true
  · simp only [advance,done,ite_true,iff_self,true_and]
    exact stable done
  · rw [advance,ite_eq_right done]
    by_cases bad : Probe.emptyRow (normalize cap s.1) = true
    · rw [finish,ite_eq_left bad]
      have no : ¬ s.1.Satisfiable := by
        intro sat
        obtain ⟨a,yes⟩ := (normalize_sat cap s.1).mpr sat
        have clash := (CNF.eval_eq_true_iff ..).mp yes [] ((Probe.emptyRow_iff _).mp bad)
        simp [Clause.eval_nil] at clash
      have none : ¬ CNF.Satisfiable ([[]] : CNF Nat) := by simp [CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]
      exact ⟨⟨fun sat => (none sat).elim,fun sat => (no sat).elim⟩,Or.inl (by simp)⟩
    · rw [finish,ite_eq_right bad]
      by_cases smaller : (normalize cap s.1).numVars < s.1.numVars
      · rw [ite_eq_left smaller]
        change ((normalize cap s.1).Satisfiable ↔ s.1.Satisfiable) ∧
          (normalize cap s.1).numVars < s.1.numVars
        exact ⟨normalize_sat cap s.1,smaller⟩
      · rw [ite_eq_right smaller]
        change (s.1.Satisfiable ↔ s.1.Satisfiable) ∧ Settled cap s.1
        exact ⟨Iff.rfl,Or.inr (Nat.le_of_not_gt smaller)⟩

private theorem done_steps (cap : Nat) (s : State) (done : s.2 = true) (k : Nat) :
    (advance cap)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [advance,done]

private theorem round_complete (cap : Nat) (k : Nat) (s : State)
    (enough : s.1.numVars < k) (stable : s.2 = true → Settled cap s.1) :
    (((advance cap)^[k] s).1.Satisfiable ↔ s.1.Satisfiable) ∧ Settled cap ((advance cap)^[k] s).1 := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    let next := advance cap s
    have stage := outcome cap s stable
    cases h : next.2 with
    | false =>
      have statement : if next.2 then Settled cap next.1 else next.1.numVars < s.1.numVars := stage.2
      have drop : next.1.numVars < s.1.numVars := by simpa only [h,Bool.false_eq_true,ite_false] using statement
      have eval := ih next (by omega) (by simp [h])
      exact ⟨eval.1.trans stage.1,eval.2⟩
    | true =>
      rw [done_steps cap next h]
      have final := stage.2
      change (if next.2 then _ else _) at final
      rw [h] at final
      exact ⟨stage.1,final⟩

theorem result_exact (cap : Nat) (f : CNF Nat) :
    ((result cap f).Satisfiable ↔ f.Satisfiable) ∧ Settled cap (result cap f) :=
  round_complete cap _ (f,false) (Nat.lt_succ_self _) (by simp)

theorem settled_no_closed {cap : Nat} {f : CNF Nat} (final : Settled cap f) (clean : [] ∉ f)
    {area : Names} (fits : area.length ≤ cap) (closed : ∀ r ∈ localRows f area,∀ l ∈ r,l.1 ∈ area) :
    ∀ v ∈ area,v ∉ f.vars := by
  intro v within live
  have gone := fun used => trim_removes_closed fits closed v within (normalize_live used)
  exact (Nat.not_lt_of_ge (final.resolve_left clean)) (strict_vars_subset normalize_live_source live gone)

theorem settled_no_forced_port {cap : Nat} {f : CNF Nat} (final : Settled cap f) (clean : [] ∉ f)
    {port : Nat} {area : Names} {bit : Bool} (fit : Fits cap f port area)
    (active : area ⊆ f.distinctVars) (seen : port ∈ f.vars)
    (yes : (pinned f port area bit).Satisfiable) : (pinned f port area (!bit)).Satisfiable := by
  by_contra no
  have gone := (normalize_removes_forced_pocket fit active yes no).1
  exact (Nat.not_lt_of_ge (final.resolve_left clean)) (strict_vars_subset normalize_live_source seen gone)

private abbrev C := encCNF
private abbrev S := encPair C encBool

private theorem advance_bound (cap : Nat) (s : State) (bound : Nat)
    (atStart : (C s.1).length ≤ bound) (contradictionFits : (C [[]]).length ≤ bound) :
    (C (advance cap s).1).length ≤ bound := by
  by_cases done : s.2 = true
  · simpa only [advance,ite_eq_left done] using atStart
  · rw [advance,ite_eq_right done]
    by_cases hit : Probe.emptyRow (normalize cap s.1) = true
    · simpa only [finish,ite_eq_left hit] using contradictionFits
    · rw [finish,ite_eq_right hit]
      by_cases smaller : (normalize cap s.1).numVars < s.1.numVars
      · rw [ite_eq_left smaller]
        change (C (normalize cap s.1)).length ≤ bound
        exact (normalization_bits (fun h => hit ((Probe.emptyRow_iff _).mpr h))).trans atStart
      · rw [ite_eq_right smaller]
        exact atStart

private def room (f : CNF Nat) : Nat := 2 * ((C f).length + (C [[]]).length) + 2

private theorem room_poly : PolyBounded (fun f : CNF Nat => (C f).length) room :=
  ((PolyBounded.const 2).mul (PolyBounded.self.add (.const (C [[]]).length))).add (.const 2)

private theorem iteration_storage (cap : Nat) (f : CNF Nat) (k : Nat) :
    (S ((advance cap)^[k] (f,false))).length ≤ room f := by
  let bound := (C f).length + (C [[]]).length
  have memory (j : Nat) : (C ((advance cap)^[j] (f,false)).1).length ≤ bound := by
    induction j with
    | zero => exact Nat.le_add_right _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact advance_bound cap _ bound ih (Nat.le_add_left _ _)
  rw [S,length_encPair]
  simp only [room,encBool_apply,List.length_singleton]
  have acc := memory k
  change _ ≤ 2 * bound + 2
  omega

private theorem var_count_poly : ComputableInPolyTime (CNF.numVars (V := Nat)) C encUnary := by
  have size := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  exact size.of_enc_eq (fun _ => congrArg encUnary (CNF.length_distinctVars _).symm)

private theorem finish_poly : ComputableInPolyTime finish (encPair C C) S := by
  let original := fst C C
  let reduced := snd C C
  have bad := Probe.emptyRow_poly.comp reduced
  have less := unary_lt' (var_count_poly.comp reduced) (var_count_poly.comp original)
  have machine := bad.ite (const (encOut := S) ([[]],true))
    (less.ite (reduced.prod (const false)) (original.prod (const true)))
  exact machine.of_enc_eq (fun f => by
    by_cases smaller : f.2.numVars < f.1.numVars <;> by_cases bad : Probe.emptyRow f.2 = true <;>
      simp [finish,Function.comp_apply,smaller,bad])

attribute [local irreducible] finish in
theorem advance_poly (cap : Nat) : ComputableInPolyTime (advance cap) S S := by
  have input := (fst C encBool).prod ((normalize_poly cap).comp (fst C encBool))
  exact ((snd C encBool).ite id' (finish_poly.comp input)).of_enc_eq (fun f => by rw [advance]; rfl)

attribute [local irreducible] advance in
theorem result_poly (cap : Nat) : ComputableInPolyTime (result cap) C C := by
  have fuel := unary_add' var_count_poly (const 1)
  have initial : ComputableInPolyTime (fun f : CNF Nat => (f,false)) C S := id'.prod (const false)
  have loops := (iterate_spec fuel initial (advance_poly cap)
    (fun f k s => s = (advance cap)^[k] (f,false)) (fun _ => rfl)
    (fun _ _ _ _ eq => by rw [eq,Function.iterate_succ_apply'])
    (size := room) room_poly (fun f k s _ eq => eq.symm ▸ iteration_storage cap f k)).1
  exact ((fst C encBool).comp loops).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ClosedComponentSqueeze.Saturation
