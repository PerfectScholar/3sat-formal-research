import ResidualConditionalHornPairedLadder

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored

open Cslib.Logic.PL
open PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 19500
set_option maxHeartbeats 3500000

def JobConsequence (p : Config) (r : Row) : Prop :=
  ∃ j ∈ p.2.1,∀ a,Extends j.1 j.2 a → r.eval a = true

theorem advance_job_consequences {p : Config} {s : State} (well : WellFormed p)
    (known : ∀ r ∈ s.1,JobConsequence p r) :
    ∀ r ∈ (advance p s).1,JobConsequence p r := by
  simp only [advance]
  split
  · exact known
  next _ =>
    split
    · exact known
    · exact known
    next bits _ =>
      unfold applyReports
      split
      · exact known
      next _ =>
        intro r used
        rcases List.mem_append.mp used with old | new
        · exact known r old
        obtain ⟨j,present,hit⟩ := List.mem_map.mp (fresh_report new)
        have shape := well.2 j present
        exact ⟨j,present,(inspect_denial shape.1 shape.2.1 hit).2.1⟩

theorem iteration_job_consequences {p : Config} (well : WellFormed p) (n : Nat) :
    ∀ r ∈ ((tick p)^[n] (start,false)).1.1,JobConsequence p r := by
  induction n with
  | zero => intro r used; exact (List.not_mem_nil used).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold tick
    split
    · exact ih
    · exact advance_job_consequences well ih

namespace PairedLadder

def dropSelected {n : Nat} (x : Fin n → Bool) (i : Fin n) : Nat → Bool :=
  Function.update (selected x) (port i.val (x i)) false

private theorem dropped_port {n : Nat} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    dropSelected x i (port i.val b) = false := by
  by_cases same : b = x i
  · subst b
    exact Function.update_self ..
  · have away : port i.val b ≠ port i.val (x i) :=
      fun eq => same (port_injective eq).2
    rw [dropSelected,Function.update_of_ne away,selected_port]
    exact decide_eq_false (Ne.symm same)

theorem drop_selected_extends {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    Extends (source n) (ports n) (dropSelected x i) :=
  (projection_exact n _).mpr ⟨i.val,i.isLt,dropped_port x i false,dropped_port x i true⟩

theorem source_queries_total (n : Nat) (pins : List Lit) :
    (decideRegion ((source n).restrictList pins)).isSome = true := by
  have sameLit : PolarityChange.lit (fun _ => false) = id := by
    funext l
    obtain ⟨v,b⟩ := l
    rfl
  have sameRow : PolarityChange.row (fun _ => false) = id := by
    funext r
    rw [PolarityChange.row,sameLit,List.map_id]
    rfl
  have direct : Orientation.Renamable (source n) := by
    refine ⟨fun _ => false,?_⟩
    rw [PolarityChange.formula,sameRow,List.map_id]
    exact (source_horn_width n).1
  exact all_port_queries_decide (source_horn_width n).2 (.inl direct) pins

theorem selected_survives_pair_checks {n : Nat} (wide : 2 < n) (x : Fin n → Bool) :
    PairsExtend (source n) (ports n) (selected x) := by
  intro names sub short
  let pick (i : Fin n) := port i.val (x i)
  have injective : Function.Injective pick := fun i j equal =>
    Fin.ext (port_injective equal).1
  have missing : ∃ i, pick i ∉ names := by
    by_contra! covered
    have distinct := (List.nodup_finRange n).map injective
    have below : (List.finRange n).map pick ⊆ names := by
      intro v used
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
      exact covered j
    have enough := distinct.length_le_of_subset below
    simp only [List.length_map,List.length_finRange] at enough
    omega
  obtain ⟨i,absent⟩ := missing
  obtain ⟨a,model,agrees⟩ := drop_selected_extends x i
  refine ⟨a,model,fun v hv => (agrees v (sub hv)).trans ?_⟩
  have away : v ≠ port i.val (x i) := by
    intro same
    exact absent (by change port i.val (x i) ∈ names; rwa [← same])
  exact Function.update_of_ne away _ _

def Local (n : Nat) (r : Row) : Prop :=
  ∀ a,Extends (source n) (ports n) a → r.eval a = true

theorem must_mention_selected {n : Nat} {r : Row} (sound : Local n r)
    (x : Fin n → Bool) (bad : r.eval (selected x) = false) (i : Fin n) :
    (port i.val (x i),false) ∈ r := by
  have restored := sound _ (drop_selected_extends x i)
  obtain ⟨lit,used,on⟩ := (Clause.eval_eq_true_iff ..).mp restored
  have place : lit.1 = port i.val (x i) := by
    by_contra away
    have off := (Clause.eval_eq_false_iff ..).mp bad lit used
    rw [dropSelected,Function.update_of_ne away] at on
    rw [on] at off
    cases h : lit.2 <;> simp [h] at off
  have sign : lit.2 = false := by
    change Function.update (selected x) (port i.val (x i)) false lit.1 = lit.2 at on
    rw [place,Function.update_self] at on
    exact on.symm
  have literal : lit = (port i.val (x i),false) := Prod.ext place sign
  exact literal ▸ used

theorem one_candidate_per_clause {n : Nat} {r : Row} (sound : Local n r)
    {x y : Fin n → Bool} (badX : r.eval (selected x) = false)
    (badY : r.eval (selected y) = false) : x = y := by
  funext i
  have killed := must_mention_selected sound x badX i
  have value := (Clause.eval_eq_false_iff ..).mp badY (port i.val (x i),false) killed
  change selected y (port i.val (x i)) = true at value
  rw [selected_port] at value
  exact (of_decide_eq_true value).symm

theorem denial_refutation_lower {n : Nat} {learned : Rows} (sound : ∀ r ∈ learned,Local n r)
    (no : ¬(exterior n ++ learned).Satisfiable) : 2^n ≤ learned.length := by
  classical
  have pick (x : Fin n → Bool) : ∃ i : Fin learned.length,
      (learned.get i).eval (selected x) = false := by
    by_contra missing
    apply no ⟨selected x,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨selected_exterior x,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp used
    cases hit : (learned.get i).eval (selected x)
    · exact (missing ⟨i,hit⟩).elim
    · rfl
  choose index rejects using pick
  have inj : Function.Injective index := by
    intro x y same
    exact one_candidate_per_clause (sound _ (List.get_mem learned (index x)))
      (rejects x) (same.symm ▸ rejects y)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective index inj

def packet (n : Nat) : Config := (exterior n,[(source n,ports n)],ports n)

theorem packet_well_formed (n : Nat) : WellFormed (packet n) := by
  refine ⟨fun r h => (exterior_width n r h).trans (by decide),?_⟩
  intro j present
  obtain rfl := List.mem_singleton.mp present
  exact ⟨(source_horn_width n).2,ports_nodup n,fun _ h => h⟩

theorem packet_unsatisfiable (n : Nat) (a : Nat → Bool) : ¬ Models (packet n) a := by
  intro model
  obtain ⟨i,hi,blanks⟩ := (projection_exact n a).mp (model.2 _ List.mem_cons_self)
  exact (exterior_eval a n).mp model.1 i hi (blanks.1.trans blanks.2.symm)

theorem packet_budget (n : Nat) : budget (packet n) = 4*n+2 := by
  simp only [budget,packet,exterior_count,ports_count,List.length_singleton]
  omega

private theorem local_from_packet {n : Nat} {r : Row} (known : JobConsequence (packet n) r) :
    Local n r := by
  obtain ⟨j,present,sound⟩ := known
  obtain rfl := List.mem_singleton.mp present
  exact sound

theorem board_survives {n steps : Nat} (few : steps < 2^n) :
    ((packet n).1 ++ ((tick (packet n))^[steps] (start,false)).1.1).Satisfiable := by
  by_contra missing
  have well := packet_well_formed n
  have limit := (iteration_bounds (packet n) steps).1
  have enough := denial_refutation_lower
    (fun r used => local_from_packet (iteration_job_consequences well steps r used)) missing
  change _ ≤ steps * 1 at limit
  omega

theorem unresolved_before_cover {n steps : Nat} (few : steps ≤ 2^n) :
    ((tick (packet n))^[steps] (start,false)).1.2 = none := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    have earlier := ih (by omega)
    have live := board_survives (n := n) (steps := steps) (by omega)
    let s := ((tick (packet n))^[steps] (start,false))
    have surviving : ((packet n).1 ++ s.1.1).Satisfiable := live
    have cannotRefute : propose (packet n) s.1 ≠ some none := by
      rintro bad
      obtain ⟨a,ha⟩ := surviving
      exact candidate_unsat (pack_width _) bad ⟨_,pack_extends ha⟩
    rw [Function.iterate_succ_apply']
    change (tick (packet n) s).1.2 = none
    unfold tick
    split
    · exact earlier
    next _ =>
      have status : s.1.2 = none := earlier
      have sound : Correct (packet n) s.1 := by
        have keep (k : Nat) : Correct (packet n) ((tick (packet n))^[k] (start,false)).1 := by
          induction k with
          | zero => exact ⟨fun _ _ => rfl,fun _ bad => by cases bad⟩
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            unfold tick
            split
            · exact ih
            · exact advance_correct (packet_well_formed n) ih
        exact keep steps
      have cannotAccept : (advance (packet n) s.1).2 ≠ some true := by
        intro yes
        obtain ⟨a,accepted⟩ := ((advance_correct (packet_well_formed n) sound).2 true yes).mp rfl
        exact packet_unsatisfiable n a accepted
      change (advance (packet n) s.1).2 = none
      unfold advance at ⊢
      simp only [status,Option.isSome_none,Bool.false_eq_true,ite_false]
      split
      · exact status
      · exact (cannotRefute (by assumption)).elim
      next bits hit =>
        by_cases accepted : (advance (packet n) s.1).2 = some true
        · exact (cannotAccept accepted).elim
        · have program : advance (packet n) s.1 =
              applyReports (packet n).2.2 s.1.1 ((packet n).2.1.map (inspect (available (packet n) bits))) := by
            simp [advance,status,hit]
          rw [program] at accepted
          unfold applyReports
          split
          next yes => exact (accepted (by simp [applyReports,yes])).elim
          · rfl

theorem close_exhausts_budget {n : Nat} (short : 4*n+2 ≤ 2^n) :
    (close (packet n)).2 = none := by
  exact unresolved_before_cover (by rw [packet_budget]; exact short)

theorem five_pairs_exhaust_budget : (close (packet 5)).2 = none :=
  close_exhausts_budget (by decide)

#print axioms advance_job_consequences
#print axioms iteration_job_consequences
#print axioms drop_selected_extends
#print axioms source_queries_total
#print axioms selected_survives_pair_checks
#print axioms must_mention_selected
#print axioms one_candidate_per_clause
#print axioms denial_refutation_lower
#print axioms packet_unsatisfiable
#print axioms packet_budget
#print axioms unresolved_before_cover
#print axioms close_exhausts_budget
#print axioms five_pairs_exhaust_budget

end PairedLadder
end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored
