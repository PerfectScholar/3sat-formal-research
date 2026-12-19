import ResidualAffineDenialOrbitAffineComplementPartialSweep
import ResidualAffineDenialOrbitKeyCoverQuery

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query SAT)
open AffineClauseVolume (Covered)
open AffineRelativeBasis (holds_append)
open PeriodQuotient (Good render)

set_option maxRecDepth 19000
set_option maxHeartbeats 4600000

abbrev Work := Equations × List Table

def witnesses (p : Work) (t : Table) : List Table := p.2.filter (· != t)

abbrev CoverTest := Fiber × List Table → Bool

def Sound (verify : CoverTest) : Prop :=
  ∀ p : Fiber × List Table, p.1.2.length = p.1.1.2.length →
    (∀ u ∈ p.2, Good u) → verify p = true →
    ∀ a : Assignment, (conditioned p.1).Holds a → ∃ u ∈ p.2, signature u.1 a ∈ u.2

def checkUsing (useAffine : Bool) (p : Fiber × List Table) : Bool :=
  (useAffine && AffineComplement.refutes p) || certified p

def feedbackCheck (p : Fiber × List Table) : Bool :=
  AffineComplement.Feedback.refutes p || checkUsing true p

theorem checkUsing_sound (useAffine : Bool) : Sound (checkUsing useAffine) := by
  intro p size shape tested a base
  rcases Bool.or_eq_true_iff.mp tested with learned | counted
  · exact AffineComplement.refutes_sound size shape (Bool.and_eq_true_iff.mp learned).2 base
  · exact (certified_properties size ⟨a,base⟩ shape).1 counted a base

theorem feedbackCheck_sound : Sound feedbackCheck := by
  intro p size shape tested a base
  rcases Bool.or_eq_true_iff.mp tested with learned | prior
  · exact AffineComplement.Feedback.refutes_sound shape learned base
  · exact checkUsing_sound true p size shape prior a base

def partialCheck (p : Fiber × List Table) : Bool :=
  AffineComplement.Partial.refutes p || feedbackCheck p

theorem partialCheck_sound : Sound partialCheck := by
  intro p size shape tested a base
  rcases Bool.or_eq_true_iff.mp tested with learned | prior
  · exact AffineComplement.Partial.refutes_sound shape learned base
  · exact feedbackCheck_sound p size shape prior a base

def testWith (verify : CoverTest) (p : Work) (t : Table) (w : Word) : Bool :=
  verify (((p.1,t.1),w),witnesses p t)

def retainWith (verify : CoverTest) (p : Work) (t : Table) : Table :=
  (t.1,t.2.filter fun w => !testWith verify p t w)

def replace (ts : List Table) (old updated : Table) : List Table :=
  ts.map fun t => if t == old then updated else t

def offerWith (verify : CoverTest) (p : Work) (t : Table) : Option (List Table) :=
  let u := retainWith verify p t
  if u.2.length < t.2.length then some (replace p.2 t u) else none

def searchWith (verify : CoverTest) (p : Work) : Option (List Table) := p.2.findSome? (offerWith verify p)

def shrinkWith (verify : CoverTest) (q : Query) : Query :=
  (q.1,match searchWith verify (q.1,OrderedOverlap.compileBanks q) with
    | some ts => ts.flatMap render
    | none => (KeyCover.shrink q).2)

private theorem picked {verify : CoverTest} {p : Work} {ts : List Table} (hit : searchWith verify p = some ts) :
    ∃ t ∈ p.2, replace p.2 t (retainWith verify p t) = ts ∧ (retainWith verify p t).2.length < t.2.length := by
  obtain ⟨older,t,newer,eq,yes,_⟩ := List.findSome?_eq_some_iff.mp hit
  refine ⟨t,eq.symm ▸ List.mem_append_right older List.mem_cons_self,?_⟩
  unfold offerWith at yes
  dsimp only [] at yes
  split at yes
  · rename_i decrease
    exact ⟨Option.some.inj yes,decrease⟩
  · contradiction

private theorem replace_shape {verify : CoverTest} {p : Work} {t b : Table} (used : b ∈ replace p.2 t (retainWith verify p t)) :
    ∃ u ∈ p.2, b.1 = u.1 ∧ b.2.Sublist u.2 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp used
  refine ⟨u,hu,?_⟩
  by_cases eq : u = t
  · subst u
    simp [retainWith]
  · simp [eq]

private theorem hits_retained {verify : CoverTest} (sound : Sound verify) {q : Query} {t : Table} (ht : t ∈ OrderedOverlap.compileBanks q)
    {a : Assignment} (fit : q.1.Holds a) (inside : signature t.1 a ∈ t.2)
    (hit : testWith verify (q.1,OrderedOverlap.compileBanks q) t (signature t.1 a) = true) :
    ∃ u ∈ witnesses (q.1,OrderedOverlap.compileBanks q) t, signature u.1 a ∈ u.2 := by
  let p : Work := (q.1,OrderedOverlap.compileBanks q)
  let f : Fiber := ((q.1,t.1),signature t.1 a)
  have size := (OrderedOverlap.bank_shape ⟨a,fit⟩ ht).2 _ inside |>.1
  have base : (conditioned f).Holds a := (holds_append ..).mpr ⟨fit,(TwoKernels.pinned_exact size _).mpr rfl⟩
  have shape (u : Table) (hu : u ∈ witnesses p t) : Good u :=
    PeriodQuotient.table_words (List.mem_filter.mp hu).1
  exact sound (f,witnesses p t) size shape hit a base

private theorem change_models {verify : CoverTest} (sound : Sound verify) {q : Query} {t : Table} (ht : t ∈ OrderedOverlap.compileBanks q)
    {a : Assignment} (fit : q.1.Holds a) :
    (∃ b ∈ replace (OrderedOverlap.compileBanks q) t (retainWith verify (q.1,OrderedOverlap.compileBanks q) t),
      signature b.1 a ∈ b.2) ↔ ∃ u ∈ OrderedOverlap.compileBanks q, signature u.1 a ∈ u.2 := by
  let ts := OrderedOverlap.compileBanks q
  let p : Work := (q.1,ts)
  let update (u : Table) := if u == t then retainWith verify p t else u
  change (∃ b ∈ ts.map update, signature b.1 a ∈ b.2) ↔ _
  constructor
  · rintro ⟨b,hb,hit⟩
    obtain ⟨u,hu,axis,words⟩ := replace_shape (p := p) (t := t) hb
    exact ⟨u,hu,words.subset (axis ▸ hit)⟩
  · rintro ⟨u,hu,hit⟩
    by_cases eq : u = t
    · subst u
      cases cover : testWith verify p t (signature t.1 a)
      · refine ⟨update t,List.mem_map_of_mem ht,?_⟩
        simp [update,retainWith,hit,cover]
      · obtain ⟨v,hv,also⟩ := hits_retained sound ht fit hit cover
        have other : v ≠ t := by
          have hkeep := (List.mem_filter.mp hv).2
          exact fun eq => by simp [eq] at hkeep
        refine ⟨update v,List.mem_map_of_mem (List.mem_filter.mp hv).1,?_⟩
        simpa [update,other] using also
    · exact ⟨update u,List.mem_map_of_mem hu,by simpa [update,eq] using hit⟩

theorem shrinkWith_models {verify : CoverTest} (sound : Sound verify) (q : Query) (a : Assignment) (fit : q.1.Holds a) :
    (∃ d ∈ (shrinkWith verify q).2,d.Holds a) ↔ ∃ d ∈ q.2,d.Holds a := by
  cases hit : searchWith verify (q.1,OrderedOverlap.compileBanks q) with
  | none => simpa only [shrinkWith,hit] using KeyCover.shrink_models q a fit
  | some ts =>
    obtain ⟨t,ht,rfl,_⟩ := picked hit
    rw [← OrderedOverlap.banks_models fit,← change_models sound ht fit]
    simp only [shrinkWith,hit,List.mem_flatMap]
    have good (b : Table) (hb : b ∈ replace (OrderedOverlap.compileBanks q) t
        (retainWith verify (q.1,OrderedOverlap.compileBanks q) t)) : Good b := by
      obtain ⟨u,hu,chart,words⟩ := replace_shape (p := (q.1,OrderedOverlap.compileBanks q)) hb
      have old := PeriodQuotient.table_words hu
      exact ⟨words.nodup old.1,fun w hw => chart.symm ▸ old.2 w (words.subset hw)⟩
    constructor
    · rintro ⟨d,⟨u,hu,hd⟩,bad⟩
      exact ⟨u,hu,(PeriodQuotient.render_exact (good u hu) a).mp ⟨d,hd,bad⟩⟩
    · rintro ⟨u,hu,bad⟩
      obtain ⟨d,hd,fit⟩ := (PeriodQuotient.render_exact (good u hu) a).mpr bad
      exact ⟨d,⟨u,hu,hd⟩,fit⟩

theorem shrinkWith_sat {verify : CoverTest} (sound : Sound verify) (q : Query) : SAT (shrinkWith verify q) ↔ SAT q := by
  apply exists_congr
  intro a
  change (q.1.Holds a ∧ ∀ d ∈ (shrinkWith verify q).2, ¬ d.Holds a) ↔
    (q.1.Holds a ∧ ∀ d ∈ q.2, ¬ d.Holds a)
  apply and_congr_right
  intro fit
  simpa only [not_exists,not_and] using not_congr (shrinkWith_models sound q a fit)

private theorem shrink_source {verify : CoverTest} {q : Query} {ts : List Table}
    (hit : searchWith verify (q.1,OrderedOverlap.compileBanks q) = some ts) :
    ∀ d ∈ (shrinkWith verify q).2, ∃ u ∈ OrderedOverlap.compileBanks q, ∃ w : Word,
      w ∈ u.2 ∧ d = TwoKernels.pinned u.1 w := by
  simp only [shrinkWith,hit,List.mem_flatMap]
  obtain ⟨t,ht,rfl,_⟩ := picked hit
  rintro d ⟨b,hb,hd⟩
  obtain ⟨u,hu,chart,words⟩ := replace_shape (p := (q.1,OrderedOverlap.compileBanks q)) hb
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
  exact ⟨u,hu,w,words.subset hw,by rw [chart]⟩

theorem shrinkWith_scope {verify : CoverTest} {s : Finset Nat} {q : Query} (scope : ∀ d ∈ q.2, Covered s d) :
    ∀ d ∈ (shrinkWith verify q).2, Covered s d := by
  cases hit : searchWith verify (q.1,OrderedOverlap.compileBanks q) with
  | none => simpa only [shrinkWith,hit] using KeyCover.shrink_scope scope
  | some ts =>
    intro d hd
    obtain ⟨u,hu,w,_,rfl⟩ := shrink_source hit d hd
    exact PeriodQuotient.pin_scope (OrderedOverlap.compiled_scope scope hu) w

theorem shrinkWith_width {verify : CoverTest} {q : Query} {n : Nat} (bound : ∀ d ∈ q.2,d.length ≤ n) :
    ∀ d ∈ (shrinkWith verify q).2, d.length ≤ n := by
  cases hit : searchWith verify (q.1,OrderedOverlap.compileBanks q) with
  | none => simpa only [shrinkWith,hit] using KeyCover.shrink_width bound
  | some ts =>
    intro d hd
    obtain ⟨u,hu,w,hw,rfl⟩ := shrink_source hit d hd
    rw [TwoKernels.pinned_length ((PeriodQuotient.table_words hu).2 w hw)]
    exact PeriodQuotient.compiled_width hu bound

theorem shrink_after_cut {verify : CoverTest} {q : Query} {ts : List Table}
    (hit : searchWith verify (q.1,OrderedOverlap.compileBanks q) = some ts) :
    (shrinkWith verify q).2.length < q.2.length := by
  let p : Work := (q.1,OrderedOverlap.compileBanks q)
  obtain ⟨t,ht,rfl,strict⟩ := picked hit
  let update (u : Table) := if u == t then retainWith verify p t else u
  have small : (p.2.map fun u => (update u).2.length).sum < KeyCover.bankSize p.2 := by
    apply KeyCover.sum_map_lt
    · intro u _
      by_cases eq : u = t
      · simpa [update,eq] using strict.le
      · simp [update,eq]
    · exact ⟨t,ht,by simpa [update] using strict⟩
  have bound := small.trans_le (PeriodQuotient.total_cells_le q)
  simpa [shrinkWith,hit,replace,p,update,List.length_flatMap,render,List.map_map,Function.comp_def] using bound

theorem fixed_no_certified {verify : CoverTest} {q : Query}
    (fixed : ¬ (shrinkWith verify q).2.length < q.2.length)
    {t : Table} (ht : t ∈ OrderedOverlap.compileBanks q) {w : Word} (hw : w ∈ t.2) :
    testWith verify (q.1,OrderedOverlap.compileBanks q) t w = false := by
  let p : Work := (q.1,OrderedOverlap.compileBanks q)
  cases found : searchWith verify p with
  | some ts => exact (fixed (shrink_after_cut found)).elim
  | none =>
    by_contra yes
    have on : testWith verify p t w = true := Bool.eq_true_of_not_eq_false yes
    have less : (retainWith verify p t).2.length < t.2.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨w,hw,by simp [on]⟩
    have result : (searchWith verify p).isSome = true := by
      unfold searchWith
      rw [List.isSome_findSome?]
      exact List.any_eq_true.mpr ⟨t,ht,by simp [offerWith,less]⟩
    simp [found] at result

abbrev testUsing (useAffine : Bool) := testWith (checkUsing useAffine)
abbrev retainUsing (useAffine : Bool) := retainWith (checkUsing useAffine)
abbrev offerUsing (useAffine : Bool) := offerWith (checkUsing useAffine)
abbrev searchUsing (useAffine : Bool) := searchWith (checkUsing useAffine)
abbrev shrinkUsing (useAffine : Bool) := shrinkWith (checkUsing useAffine)

abbrev test := testWith partialCheck
abbrev retained := retainWith partialCheck
abbrev offer := offerWith partialCheck
abbrev search := searchWith partialCheck
abbrev shrink := shrinkWith partialCheck

theorem shrink_models (q : Query) (a : Assignment) (fit : q.1.Holds a) :
    (∃ d ∈ (shrink q).2,d.Holds a) ↔ ∃ d ∈ q.2,d.Holds a :=
  shrinkWith_models partialCheck_sound q a fit

theorem shrinkUsing_sat (useAffine : Bool) (q : Query) : SAT (shrinkUsing useAffine q) ↔ SAT q :=
  shrinkWith_sat (checkUsing_sound useAffine) q

theorem shrink_sat (q : Query) : SAT (shrink q) ↔ SAT q := shrinkWith_sat partialCheck_sound q

theorem shrinkUsing_scope {useAffine : Bool} {s : Finset Nat} {q : Query} (scope : ∀ d ∈ q.2,Covered s d) :
    ∀ d ∈ (shrinkUsing useAffine q).2,Covered s d := shrinkWith_scope scope

theorem shrink_scope {s : Finset Nat} {q : Query} (scope : ∀ d ∈ q.2,Covered s d) :
    ∀ d ∈ (shrink q).2,Covered s d := shrinkWith_scope scope

theorem shrinkUsing_width {useAffine : Bool} {q : Query} {n : Nat} (bound : ∀ d ∈ q.2,d.length ≤ n) :
    ∀ d ∈ (shrinkUsing useAffine q).2,d.length ≤ n := shrinkWith_width bound

theorem shrink_width {q : Query} {n : Nat} (bound : ∀ d ∈ q.2,d.length ≤ n) :
    ∀ d ∈ (shrink q).2,d.length ≤ n := shrinkWith_width bound

#print axioms feedbackCheck_sound
#print axioms partialCheck_sound
#print axioms shrinkWith_models
#print axioms shrinkWith_scope
#print axioms shrinkWith_width
#print axioms fixed_no_certified
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover
