import ResidualAffineDenialOrbitLinearUnitBarrier

/-! Unit refutations can be read from the stable affine board using only
the local consequence of the table that supplies each unit. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin pin_exact)
open DistinctSupports (support support_mem)
open PeriodQuotient (Good)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf (holds_cons)

set_option maxHeartbeats 800000

private theorem pin_holds (l : Literal Nat) (a : Assignment) :
    (pin l).Holds a ↔ a l.1 = l.2 :=
  (pin_exact l a).trans (Literal.eval_eq_true_iff a l)

private theorem pins_holds (ps : Clause Nat) (a : Assignment) :
    AffineSystem.Holds (ps.map pin) a ↔ ∀ l ∈ ps, a l.1 = l.2 := by
  simp only [AffineSystem.Holds,List.forall_mem_map,pin_holds]

private theorem close_keeps_origin (p : Feedback.Input) (a : Assignment)
    (fit : (PairClosure.close p).2.Holds a) : (Feedback.origin p).1.Holds a := by
  have keep (s : PairClosure.State) (h : (PairClosure.tick (PairClosure.program p) s).2.Holds a) :
      s.2.Holds a := by
    unfold PairClosure.tick at h
    split at h
    · exact h
    · cases got : PairClosure.firstFresh (PairClosure.program p) s.2 with
      | none => simpa only [got,Option.elim_none] using h
      | some e =>
        have next : AffineSystem.Holds (e::s.2) a := by simpa only [got,Option.elim_some] using h
        exact ((holds_cons ..).mp next).2
  have go (n : Nat) :
      (((PairClosure.tick (PairClosure.program p))^[n]) (PairClosure.start p)).2.Holds a →
        (Feedback.origin p).1.Holds a := by
    induction n with
    | zero =>
      exact (Feedback.canonical_exact (XORSAT.nodup_labels _) (Feedback.names_board p) a).mp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun h => ih (keep _ h)
  exact go (PairClosure.fuel p) fit

private def RowSources (p : Feedback.Input) (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∃ t ∈ p.2, ∀ a, (PairClosure.close p).2.Holds a →
    signature t.1 a ∉ t.2 → r.eval a = true

private theorem sources_restrict {p : Feedback.Input} {f : CNF Nat}
    (sources : RowSources p f) {l : Literal Nat}
    (forced : ∀ a, (PairClosure.close p).2.Holds a → a l.1 = l.2) :
    RowSources p (f.restrict l.1 l.2) := by
  intro r hr
  obtain ⟨prior,used,_,rfl⟩ := CNF.mem_restrict.mp hr
  obtain ⟨t,ht,transfers⟩ := sources prior used
  refine ⟨t,ht,fun a fit clear => ?_⟩
  obtain ⟨m,hm,ok⟩ := (Clause.eval_eq_true_iff ..).mp (transfers a fit clear)
  have remains : m ≠ (l.1,!l.2) := by
    intro eq
    rw [eq] at ok
    simp [forced a fit] at ok
  exact (Clause.eval_eq_true_iff ..).mpr ⟨m,List.mem_filter.mpr ⟨hm,decide_eq_true remains⟩,ok⟩

private theorem stable_unit {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t) {f : CNF Nat}
    (sources : RowSources p f) {l : Literal Nat} (unit : [l] ∈ f)
    (name : l.1 ∈ (PairClosure.program p).1) :
    ∀ a, (PairClosure.close p).2.Holds a → a l.1 = l.2 := by
  obtain ⟨t,ht,transfer⟩ := sources _ unit
  have localUnit : ∀ w, PairHull.Models ((PairClosure.close p).2,(t,t)) w → w l.1 = l.2 := by
    intro w model
    have truth := transfer w model.1 model.2.1
    obtain ⟨m,hm,bit⟩ := (Clause.eval_eq_true_iff ..).mp truth
    simpa [(List.mem_singleton.mp hm)] using bit
  have covers : AffineOracleHull.Covers
      (PairHull.Models ((PairClosure.close p).2,(t,t))) (PairClosure.program p).1 [pin l] := by
    intro a trace e he
    obtain ⟨w,model,agree⟩ := trace
    obtain rfl := List.mem_singleton.mp he
    exact (pin_holds ..).mpr ((agree l.1 name).symm.trans (localUnit w model))
  intro a fit
  exact (pin_holds ..).mp (PairClosure.close_entails_pair ht ht ⟨good t ht,good t ht⟩ covers fit _ List.mem_cons_self)

private theorem stable_trace {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t) {k : Nat} {f : CNF Nat}
    (trace : Probe.Trace k f) : k = 0 → RowSources p f →
    (∀ v ∈ f.vars, v ∈ (PairClosure.program p).1) → ¬ XORSAT.Satisfiable (PairClosure.close p).2 := by
  induction trace with
  | empty empty =>
    intro _ sources _ live
    obtain ⟨t,ht,transfer⟩ := sources [] empty
    have covers : AffineOracleHull.Covers
        (PairHull.Models ((PairClosure.close p).2,(t,t))) (PairClosure.program p).1 [⟨[],true⟩] := by
      intro a seen
      obtain ⟨w,model,_⟩ := seen
      simpa using transfer w model.1 model.2.1
    obtain ⟨a,fit⟩ := live
    have bad := PairClosure.close_entails_pair ht ht ⟨good t ht,good t ht⟩ covers fit _ List.mem_cons_self
    simp [AffineEquation.Holds] at bad
  | unit l member _ ih =>
    intro zero sources scope
    have forced := stable_unit good sources member (scope _ (CNF.mem_vars.mpr ⟨[l],member,l.2,by simp⟩))
    exact ih zero (sources_restrict sources forced) (fun v hv =>
      scope v (List.mem_toFinset.mp ((Finset.mem_erase.mp (CNF.vars_restrict_subset (List.mem_toFinset.mpr hv))).2)))
  | split v _ _ _ _ => omega

private theorem partial_closed_dead {p : Feedback.Input} (bad : ¬ XORSAT.Satisfiable (Feedback.origin p).1) :
    Partial.run p = some false := by
  have no : XORSAT.solve (Feedback.start p).2.1 = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff _).mp yes
    exact bad ⟨a,(Feedback.canonical_exact (XORSAT.nodup_labels _) (Feedback.names_board p) a).mp fit⟩
  have frozen (s : Feedback.State) (same : s.2 = (Feedback.start p).2) :
      (Partial.tick (Feedback.names p) s).2 = (Feedback.start p).2 := by
    obtain ⟨b,S⟩ := s
    change S = (Feedback.start p).2 at same
    subst S
    cases b <;> simp [Partial.tick,Partial.step,no]
  have go (n : Nat) : (((Partial.tick (Feedback.names p))^[n]) (Feedback.start p)).2 = (Feedback.start p).2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact frozen _ ih
  simp [Partial.run,Feedback.verdict,Partial.close,go,no]

private theorem forces_test {p : Feedback.Input} {f : CNF Nat} (good : ∀ t ∈ p.2, Good t)
    (sources : RowSources p f) (scope : ∀ v ∈ f.vars, v ∈ (PairClosure.program p).1)
    (fail : Probe.scan 0 f = true) : PairClosure.refutes p = true := by
  have impossible := stable_trace good (Probe.scan_trace 0 f fail) rfl sources scope
  have dead : ¬ XORSAT.Satisfiable (Feedback.origin (PairClosure.reduced p)).1 := by
    change ¬ XORSAT.Satisfiable (CollectiveCover.conditioned (Feedback.bare (PairClosure.close p).2))
    rw [PairHull.bare_conditioned]
    exact impossible
  change (Partial.run (PairClosure.reduced p) == some false) = true
  rw [partial_closed_dead dead]
  rfl


private theorem clause_can_fail {f : CNF Nat} (shape : HornPair.LinearThree f) {r : Clause Nat} (used : r ∈ f) :
    ∃ a, r.eval a = false := by
  let ps := r.map (fun l => (l.1,!l.2))
  have nd : (r.map Prod.fst).Nodup := by
    apply Twin.BinaryConsequences.nodup_of_full_card
    rw [List.length_map]
    exact (shape.1 r used).2.trans (shape.1 r used).1.symm
  have keys : (ps.map Prod.fst).Nodup := by simpa [ps,List.map_map,Function.comp_def] using nd
  let a := CNF.applyAssignList ps (fun _ => false)
  refine ⟨a,Bool.eq_false_iff.mpr (fun ok => ?_)⟩
  obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp ok
  have other : a l.1 = !l.2 := CNF.applyAssignList_eq_of_nodup keys _ (List.mem_map_of_mem hl)
  simp [bit] at other

private theorem source_has_name {p : Feedback.Input} {r : Clause Nat} {t : Table}
    (ht : t ∈ p.2) (transfer : ∀ a, signature t.1 a ∉ t.2 ↔ r.eval a = true)
    {a : Assignment} (off : r.eval a = false) {l : Literal Nat} (used : l ∈ r) :
    l.1 ∈ (PairClosure.program p).1 := by
  classical
  by_contra absent
  let b := Function.update a l.1 l.2
  have on : r.eval b = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simp [b]⟩
  have same : signature t.1 b = signature t.1 a := by
    unfold signature
    apply List.map_congr_left
    intro e he
    have reads : e.vars.map b = e.vars.map a := by
      apply List.map_congr_left
      intro v hv
      have neq : v ≠ l.1 := fun eq => absent (eq ▸ List.mem_toFinset.mp (Feedback.names_chart ht e he v hv))
      exact Function.update_of_ne neq _ _
    simp only [reading,reads]
  have kill : signature t.1 a ∈ t.2 := by
    by_contra h
    exact Bool.false_ne_true (off.symm.trans ((transfer a).mp h))
  exact (transfer b).mpr on (same.symm ▸ kill)

def rawPinnedInput (f : CNF Nat) (ps : Clause Nat) : Feedback.Input :=
  (Feedback.bare (ps.map pin),OrderedOverlap.compileBanks (rawQuery f))

private theorem raw_cut_sources (f : CNF Nat) (shape : HornPair.LinearThree f) (ps : Clause Nat) :
    RowSources (rawPinnedInput f ps) (f.restrictList ps) := by
  let p := rawPinnedInput f ps
  have start : RowSources p f := by
    intro r hr
    obtain ⟨a,fails⟩ := clause_can_fail shape hr
    obtain ⟨t,ht,transfer⟩ := raw_clause_has_bank shape hr ⟨a,fails⟩
    exact ⟨t,ht,fun a _ hit => (transfer a).mp hit⟩
  have forced : ∀ a, (PairClosure.close p).2.Holds a → ∀ l ∈ ps,a l.1 = l.2 := by
    intro a fit
    have h := close_keeps_origin p a fit
    change (CollectiveCover.conditioned (Feedback.bare (ps.map pin))).Holds a at h
    rw [PairHull.bare_conditioned] at h
    exact (pins_holds ..).mp h
  have loop (ts : Clause Nat) (inside : ts ⊆ ps) (g : CNF Nat) (now : RowSources p g) :
      RowSources p (g.restrictList ts) := by
    induction ts generalizing g with
    | nil => exact now
    | cons l ls ih =>
      exact ih (fun _ hl => inside (List.mem_cons_of_mem _ hl)) _
        (sources_restrict now (fun a fit => forced a fit _ (inside List.mem_cons_self)))
  exact loop ps (fun _ => id) f start

theorem unit_conflict_refutes_raw {f : CNF Nat} (shape : HornPair.LinearThree f) {ps : Clause Nat}
    (fail : Probe.scan 0 (f.restrictList ps) = true) : PairClosure.refutes (rawPinnedInput f ps) = true := by
  refine forces_test (raw_bank_good f) (raw_cut_sources f shape ps) (fun v hv => ?_) fail
  have original := (Finset.mem_sdiff.mp (f.vars_restrictList_subset ps (List.mem_toFinset.mpr hv))).1
  obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp original)
  obtain ⟨a,off⟩ := clause_can_fail shape hr
  obtain ⟨t,ht,transfer⟩ := raw_clause_has_bank shape hr ⟨a,off⟩
  exact source_has_name (p := rawPinnedInput f ps) ht transfer off hit

theorem raw_affine_equals_unit {f : CNF Nat} (shape : HornPair.LinearThree f) {ps : Clause Nat}
    (distinct : (ps.map Prod.fst).Nodup) :
    PairClosure.refutes (rawPinnedInput f ps) = Probe.scan 0 (f.restrictList ps) := by
  cases answer : Probe.scan 0 (f.restrictList ps)
  · exact raw_no_affine_conflict_of_unit_open shape distinct answer
  · exact unit_conflict_refutes_raw shape answer

#print axioms unit_conflict_refutes_raw
#print axioms raw_affine_equals_unit

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison
