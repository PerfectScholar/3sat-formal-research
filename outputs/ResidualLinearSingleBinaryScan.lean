import ResidualEmptyAffineBinaryFeedback
import ResidualLinearTwoPinBinaryFrame
import ResidualSilentPivot

/-! In linear exact-three CNF, a single scan under two falsifying pins cannot learn a non-tautology. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.SingleScan

open Cslib.Logic.PL Cslib.Complexity
open GuardImplicationTable (build)
open GuardedPrivateEnvelope (assume assume_width pins_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame (kept check_at_most_two)
open DistinctSupports (support support_mem)
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 850000
set_option maxRecDepth 3400

attribute [local irreducible] TwoSAT.solve build ProjectedPins.Shared.check

private def pins (c : Clause Nat) : Clause Nat := c.map (fun l => (l.1,!l.2))

private def drop (c r : Clause Nat) : Clause Nat := r.filter (fun l => decide (l ∉ c))

private theorem linear_names_nodup {f : CNF Nat} (linear : HornPair.LinearThree f)
    {r : Clause Nat} (used : r ∈ f) : (r.map Prod.fst).Nodup := by
  apply Twin.BinaryConsequences.nodup_of_full_card
  rw [List.length_map, (linear.1 r used).1]
  exact (linear.1 r used).2

private theorem assumption_exact {g : CNF Nat} (taut : ∀ a : Nat → Bool, g.eval a = true)
    (c : Clause Nat) (a : Nat → Bool) : (assume g c).eval a = true ↔ c.eval a = false := by
  simp only [assume,CNF.eval_append,Bool.and_eq_true_iff,taut a,eq_self,and_true]
  constructor
  · intro base
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨l,used,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have unit := (CNF.eval_eq_true_iff ..).mp base [(l.1,!l.2)]
      (List.mem_map.mpr ⟨l,used,rfl⟩)
    have wrong : a l.1 = !l.2 := by simpa [Clause.eval_cons,Literal.eval_eq_true_iff] using unit
    have conflict := value.symm.trans wrong
    cases h : l.2 <;> simp [h] at conflict
  · exact AffineCertificate.assumptions_false

private theorem bit_of_false {c : Clause Nat} {a : Nat → Bool} (no : c.eval a = false)
    {l : Literal Nat} (used : l ∈ c) : a l.1 = !l.2 := by
  apply Bool.eq_not_of_ne
  intro eq
  have yes := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,eq⟩
  rw [no] at yes
  contradiction

private theorem trim_eq_drop {c : Clause Nat} {g : CNF Nat} {m : Nat → Bool}
    (thin : Thin g) (taut : ∀ a : Nat → Bool, g.eval a = true) (off : c.eval m = false)
    (r : Clause Nat) : trim (build (assume g c)) r = (drop c r).dedup := by
  unfold trim drop
  apply congrArg List.dedup
  apply List.filter_congr
  intro l _
  apply Bool.eq_iff_iff.mpr
  rw [pins_exact (assume_width thin c) [l]]
  simp only [List.mem_singleton,forall_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨a,base,value⟩ conflict
    have no := (assumption_exact taut c a).mp base
    have yes := (Clause.eval_eq_true_iff ..).mpr ⟨l,conflict,value⟩
    rw [no] at yes
    contradiction
  · intro missing
    by_cases known : ∃ k ∈ c,k.1 = l.1
    · obtain ⟨k,hk,name⟩ := known
      have bit : k.2 ≠ l.2 := fun same => missing ((Prod.ext name same) ▸ hk)
      have fits : m l.1 = l.2 := by
        rw [← name,bit_of_false off hk]
        cases hb : k.2 <;> cases hc : l.2 <;> simp_all
      exact ⟨m,(assumption_exact taut c m).mpr off,fits⟩
    · let a := Function.update m l.1 l.2
      have stays : c.eval a = c.eval m := Clause.eval_congr fun k hk => by
        have apart : k.1 ≠ l.1 := fun eq => known ⟨k,hk,eq⟩
        exact Function.update_of_ne apart ..
      exact ⟨a,(assumption_exact taut c a).mpr (stays.trans off),by simp [a]⟩

private theorem drop_mem_cofactor {f : CNF Nat} {r c : Clause Nat} (used : r ∈ f)
    (avoid : ∀ l ∈ c,(l.1,!l.2) ∉ r) : drop c r ∈ f.restrictList (pins c) := by
  induction c generalizing f r with
  | nil => simpa [drop,pins] using used
  | cons l c ih =>
    let s := r.filter (fun k => decide (k ≠ l))
    have absent := avoid l (by simp)
    have inSingle : s ∈ f.restrict l.1 (!l.2) := CNF.mem_restrict.mpr
      ⟨r,used,absent,by simp [s]⟩
    have inRest := ih inSingle (fun k hk found =>
      avoid k (List.mem_cons_of_mem _ hk) (List.mem_filter.mp found).1)
    have same : drop (l :: c) r = drop c s := by
      simp only [drop,s,List.filter_filter]
      apply List.filter_congr
      intro k _
      by_cases self : k = l <;> by_cases later : k ∈ c <;> simp [self,later]
    simpa only [pins,List.map_cons,CNF.restrictList_cons,same] using inRest

private theorem pin_assignment_agrees {m w : Nat → Bool} {ps : Clause Nat}
    (set : ∀ l ∈ ps, m l.1 = l.2) {l : Literal Nat} (used : l ∈ ps) :
    CNF.applyAssignList ps w l.1 = l.2 := by
  induction ps with
  | nil => simp at used
  | cons p ps ih =>
    rw [CNF.applyAssignList_cons]
    by_cases eq : l.1 = p.1
    · rw [eq,Function.update_self]
      exact ((congrArg m eq).trans (set p (by simp))).symm.trans (set l used)
    · rw [Function.update_of_ne eq]
      exact ih (fun q hq => set q (List.mem_cons_of_mem _ hq))
        ((List.mem_cons.mp used).resolve_left (fun same => eq (congrArg Prod.fst same)))

private theorem unchanged_by_pins {ps : Clause Nat} (w : Nat → Bool) {v : Nat}
    (apart : v ∉ (ps.map Prod.fst).toFinset) : CNF.applyAssignList ps w v = w v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [CNF.applyAssignList_cons,Function.update_of_ne (by
      intro same
      exact apart (by simp [same]))]
    exact ih (fun seen => apart (by simp [seen]))

theorem prepared_sat {f g : CNF Nat} (linear : HornPair.LinearThree f)
    (thin : Thin g) (taut : ∀ a : Nat → Bool, g.eval a = true) {c : Clause Nat} (few : c.length ≤ 2)
    {m : Nat → Bool} (off : c.eval m = false) : (prepared f g c).Satisfiable := by
  let ps := pins c
  have small : ps.length ≤ 2 := by simpa [ps,pins] using few
  obtain ⟨w,cofactor⟩ := (LinearTwoPinMinimum.BinaryFrame.check_exact f ps).mp (check_at_most_two linear small)
  let a := CNF.applyAssignList ps w
  have bit (l : Literal Nat) (hl : l ∈ c) : a l.1 = !l.2 :=
    pin_assignment_agrees (ps := ps) (m := m) (fun q hq => by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      exact bit_of_false off hk) (l := (l.1,!l.2)) (List.mem_map_of_mem hl)
  have no : c.eval a = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨l,hl,fits⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have conflict := fits.symm.trans (bit l hl)
    cases h : l.2 <;> simp [h] at conflict
  have base := (assumption_exact taut c a).mpr no
  refine ⟨a,?_⟩
  rw [prepared,CNF.eval_append,Bool.and_eq_true_iff]
  refine ⟨base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro q present
  obtain ⟨retainedRow,smallRow⟩ := List.mem_filter.mp present
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp retainedRow
  by_cases satisfied : ∃ l ∈ c,(l.1,!l.2) ∈ r
  · obtain ⟨l,hl,hit⟩ := satisfied
    exact (trim_sound (assume_width thin c) r base).trans
      ((Clause.eval_eq_true_iff ..).mpr ⟨(l.1,!l.2),hit,bit l hl⟩)
  · have unique := (List.Nodup.of_map Prod.fst (linear_names_nodup linear hr)).filter
      (fun l : Literal Nat => decide (l ∉ c))
    have same : trim (build (assume g c)) r = drop c r :=
      (trim_eq_drop thin taut off r).trans (List.dedup_eq_self.mpr unique)
    rw [same] at smallRow ⊢
    have inCofactor : drop c r ∈ f.restrictList ps :=
      drop_mem_cofactor hr (fun l hl seen => satisfied ⟨l,hl,seen⟩)
    have keptRow : drop c r ∈ kept f ps := List.mem_filter.mpr ⟨inCofactor,smallRow⟩
    have still := (CNF.eval_eq_true_iff ..).mp cofactor _ keptRow
    apply Eq.trans _ still
    apply Clause.eval_congr
    intro l seen
    have hasName : l.1 ∈ (f.restrictList ps).vars :=
      CNF.mem_vars.mpr ⟨drop c r,inCofactor,l.2,by simpa using seen⟩
    have unpinned := (Finset.mem_sdiff.mp (CNF.vars_restrictList_subset f ps (List.mem_toFinset.mpr hasName))).2
    exact unchanged_by_pins w unpinned

theorem rejects_eq_tautology {f g : CNF Nat} (linear : HornPair.LinearThree f)
    (thin : Thin g) (taut : ∀ a : Nat → Bool, g.eval a = true) {c : Clause Nat}
    (width : c.length ≤ 2) : rejects f g c = tautology c := by
  apply Bool.eq_iff_iff.mpr
  rw [SilentPivot.tautology_iff_eval]
  constructor
  · intro reject m
    apply Bool.eq_true_of_not_eq_false
    intro off
    have yes := (TwoSAT.solve_eq_true_iff _).mpr
      ⟨prepared_width thin c,prepared_sat linear thin taut width off⟩
    simp [rejects,yes] at reject
  · intro all
    unfold rejects
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    rw [prepared,CNF.eval_append,Bool.and_eq_true_iff] at model
    have no := (assumption_exact taut c a).mp model.1
    exact Bool.false_ne_true (no.symm.trans (all a))

def tautFrame (f : CNF Nat) : CNF Nat := (pool f).filter tautology

theorem tautFrame_eval (f : CNF Nat) (a : Nat → Bool) : (tautFrame f).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r hr => (SilentPivot.tautology_iff_eval r).mp (List.mem_filter.mp hr).2 a)

theorem step_eq {f g : CNF Nat} (linear : HornPair.LinearThree f)
    (thin : Thin g) (taut : ∀ a : Nat → Bool, g.eval a = true) : step (work f) g = tautFrame f := by
  change (pool f).filter (fun r => g.contains r || rejects f g r) = (pool f).filter tautology
  apply List.filter_congr
  intro r admissible
  rw [rejects_eq_tautology linear thin taut ((BinaryCoreSummary.catalog_spec _ _).mp admissible).1]
  cases h : g.contains r
  · rfl
  · have yes : tautology r = true := (SilentPivot.tautology_iff_eval _).mpr
      (fun a => (CNF.eval_eq_true_iff ..).mp (taut a) r (List.contains_iff_mem.mp h))
    simp [yes]

theorem rounds_succ_eq {f : CNF Nat} (linear : HornPair.LinearThree f) (n : Nat) :
    rounds f (n+1) = tautFrame f := by
  induction n with
  | zero => exact step_eq linear (by simp [Thin]) (fun _ => rfl)
  | succ n ih =>
    have next : rounds f (n+1+1) = step (work f) (rounds f (n+1)) := by
      simp only [rounds,Function.iterate_succ_apply']
    rw [next]
    exact step_eq linear (rounds_width f _) (fun a => ih ▸ tautFrame_eval f a)

theorem close_eq {f : CNF Nat} (linear : HornPair.LinearThree f) : close f = tautFrame f := by
  have positive : 0 < (pool f).length := by simp [pool,BinaryCoreSummary.catalog]
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  unfold close
  rw [eq,rounds_succ_eq linear]

/-- No row incident to this source clause has a name tested by the candidate. -/
def OffScan (f : CNF Nat) (c r : Clause Nat) : Prop :=
  ∀ s ∈ f, ∀ l ∈ s, l.1 ∈ support r → Disjoint (support s) (support c)

private theorem has_falsifier {r : Clause Nat} (unique : (r.map Prod.fst).Nodup) :
    ∃ a : Nat → Bool, r.eval a = false := by
  by_contra! all
  have taut := (SilentPivot.tautology_iff_eval r).mpr (fun a => Bool.eq_true_of_not_eq_false (all a))
  obtain ⟨l,h,on⟩ := List.any_eq_true.mp taut
  have opposite := List.contains_iff_mem.mp on
  have eq := List.inj_on_of_nodup_map unique h opposite rfl
  rcases l with ⟨v,b⟩
  cases b <;> simp [PropagationRepair.opposite] at eq

theorem certifies_false_of_offScan {f g : CNF Nat} (linear : HornPair.LinearThree f)
    (thin : Thin g) (taut : ∀ a : Nat → Bool, g.eval a = true) {c r : Clause Nat}
    (used : r ∈ f) (away : OffScan f c r) : certifies f g c = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨sat,check⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨w,on⟩ := ((TwoSAT.solve_eq_true_iff _).mp sat).2
  have parts := Bool.and_eq_true_iff.mp (by simpa only [prepared,CNF.eval_append] using on :
    ((assume g c).eval w && (retained (build (assume g c)) f).eval w) = true)
  have falseAtW := (assumption_exact taut c w).mp parts.1
  obtain ⟨b,off⟩ := has_falsifier (linear_names_nodup linear used)
  let a : Nat → Bool := fun v => if v ∈ support r then b v else w v
  have falseAtA : c.eval a = false := by
    apply Eq.trans _ falseAtW
    apply Clause.eval_congr
    intro l hl
    by_cases seen : l.1 ∈ support r
    · obtain ⟨k,hk,name⟩ := support_mem.mp seen
      have dis := away r used k hk (support_mem.mpr ⟨k,hk,rfl⟩)
      exact (Finset.disjoint_left.mp dis seen (support_mem.mpr ⟨l,hl,rfl⟩)).elim
    · simp [a,seen]
  have retainedAtA : (retained (build (assume g c)) f).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q hq
    obtain ⟨maps,short⟩ := List.mem_filter.mp hq
    obtain ⟨s,hs,same⟩ := List.mem_map.mp maps
    have keep := (CNF.eval_eq_true_iff ..).mp parts.2 q hq
    apply Eq.trans _ keep
    apply Clause.eval_congr
    intro l hl
    by_cases seen : l.1 ∈ support r
    · have originally : l ∈ s := (trim_member.mp (same.symm ▸ hl)).1
      have dis := away s hs l originally seen
      have dropSelf : drop c s = s := List.filter_eq_self.mpr (fun k hk => decide_eq_true
        (fun hc => Finset.disjoint_left.mp dis (support_mem.mpr ⟨k,hk,rfl⟩) (support_mem.mpr ⟨k,hc,rfl⟩)))
      have unchanged := trim_eq_drop thin taut falseAtW s
      rw [dropSelf,List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst (linear_names_nodup linear hs))] at unchanged
      have bound := of_decide_eq_true short
      rw [← same,unchanged,(linear.1 s hs).1] at bound
      omega
    · simp [a,seen]
  have patched : (prepared f g c).eval a = true := by
    rw [prepared,CNF.eval_append,Bool.and_eq_true_iff]
    exact ⟨(assumption_exact taut c a).mpr falseAtA,retainedAtA⟩
  have forced := (BinaryExactClosurePackets.check_exact (prepared_width thin c)).mp check a patched
  have bad := (CNF.eval_eq_true_iff ..).mp forced r used
  have same : r.eval a = r.eval b := Clause.eval_congr fun l hl => by
    simp [a,support_mem.mpr ⟨l,hl,rfl⟩]
  rw [same,off] at bad
  contradiction

theorem run_eq_none {f : CNF Nat} (linear : HornPair.LinearThree f)
    (escape : ∀ c ∈ pool f, ∃ r ∈ f, OffScan f c r) : SharedBinaryProbeClosure.run f = none := by
  have taut (a : Nat → Bool) : (close f).eval a = true := by rw [close_eq linear,tautFrame_eval]
  have live := (TwoSAT.solve_eq_true_iff (close f)).mpr
    ⟨rounds_width f _,⟨fun _ => false,taut _⟩⟩
  have no : (pool f).any (certifies f (close f)) = false := by
    apply List.any_eq_false.mpr
    intro c used
    obtain ⟨r,hr,away⟩ := escape c used
    exact Bool.eq_false_iff.mp (certifies_false_of_offScan linear (rounds_width f _) taut hr away)
  simp only [SharedBinaryProbeClosure.run,live,Bool.not_true,Bool.false_eq_true,ite_false,no]

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.SingleScan
