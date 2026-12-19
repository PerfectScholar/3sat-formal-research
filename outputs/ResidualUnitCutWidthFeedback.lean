import ResidualQuarticUnitResolution
import ResidualInputResolutionQueries

/-! Width bounds for reuse of clauses learned from arbitrary cuts of a bounded size. -/
namespace CanonicalResidual.UnitCutWidth

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.LiteralSelector.NAEMotif (neg)
open CanonicalResidual.BoundedInputResolution (normalizeRows)

set_option maxHeartbeats 420000

def feedbackWidth (k : Nat) : Nat := max 3 (max (k + 2) (2 * k - 1))

private theorem width_input_bound (k : Nat) : max 3 k ≤ feedbackWidth k := by
  unfold feedbackWidth
  omega

private theorem width_cut_bound {k : Nat} {pins : Clause Nat} (few : pins.length ≤ k) :
    pins.length + max 2 ((max 3 k) - 1) ≤ feedbackWidth k := by
  unfold feedbackWidth
  have total := (le_max_right (k + 2) (2 * k - 1)).trans (le_max_right 3 _)
  have small := (le_max_left (k + 2) (2 * k - 1)).trans (le_max_right 3 _)
  by_cases below : k ≤ 3
  · rw [max_eq_left below]
    exact (Nat.add_le_add_right few 2).trans small
  · have large : 3 ≤ k := by omega
    rw [max_eq_right large,max_eq_right (show 2 ≤ k - 1 by omega)]
    omega

theorem feedbackWidth_of_large {k : Nat} (large : 3 ≤ k) : feedbackWidth k = 2 * k - 1 := by
  unfold feedbackWidth
  rw [max_eq_right (show k + 2 ≤ 2 * k - 1 by omega),max_eq_right (show 3 ≤ 2 * k - 1 by omega)]

/-- Each step uses one successfully refuted pin list. The choice can depend on earlier steps. -/
inductive Scheduled (k : Nat) (f : CNF Nat) : CNF Nat → Prop
  | initial : Scheduled k f f
  | learn {g pins} : Scheduled k f g → pins.length ≤ k → cutReject g pins = true →
      Scheduled k f ((pins.map neg) :: g)

theorem Scheduled.eval {k : Nat} {f g : CNF Nat} (path : Scheduled k f g) (a : Nat → Bool) :
    g.eval a = f.eval a := by
  induction path with
  | initial => rfl
  | @learn g pins _ _ accepted ih =>
    rw [Bool.eq_iff_iff,CNF.eval_cons,Bool.and_eq_true,← ih]
    exact ⟨And.right,fun h => ⟨cutReject_entails accepted h,h⟩⟩

theorem Scheduled.invariant {k : Nat} {f g : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3)
    (path : Scheduled k f g) :
    (∀ r ∈ g,r.length ≤ max 3 k) ∧ (∀ r ∈ g,Covered (feedbackWidth k) f r) := by
  induction path with
  | initial =>
    have small (r : Clause Nat) (hr : r ∈ f) : r.length ≤ max 3 k := (wide r hr).trans (le_max_left 3 k)
    exact ⟨small,fun r hr => ⟨r,.input hr ((List.toFinset_card_le r).trans
      ((small r hr).trans (width_input_bound k))),List.Subset.refl _⟩⟩
  | @learn g pins _ few accepted ih =>
    obtain ⟨small,covered⟩ := ih
    have new := cut_covered small covered (width_cut_bound few) accepted
    constructor
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | old
      · rw [List.length_map]
        exact few.trans (le_max_right 3 k)
      · exact small r old
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | old
      · exact new
      · exact covered r old

theorem covered_empty {f : CNF Nat} {w : Nat} (closed : Covered w f []) : f.RefutableInWidth w := by
  obtain ⟨c,proof,sub⟩ := closed
  have nil : c = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ hl => List.not_mem_nil (sub hl)
  exact Bounded.isProof (nil ▸ proof)

attribute [local irreducible] cutReject in
theorem Scheduled.refutes {k : Nat} {f g : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3)
    (path : Scheduled k f g) (hit : cutReject g [] = true) :
    f.RefutableInWidth (feedbackWidth k) := by
  obtain ⟨small,covered⟩ := path.invariant wide
  have cap : ([] : Clause Nat).length + max 2 ((max 3 k) - 1) ≤ feedbackWidth k :=
    width_cut_bound (show ([] : Clause Nat).length ≤ k from Nat.zero_le k)
  exact covered_empty (cut_covered small covered cap hit)

theorem Scheduled.refutes_binary {k : Nat} {f g : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3)
    (path : Scheduled k f g) (hit : ¬ (HornHull.binaryPart g).Satisfiable) :
    f.RefutableInWidth (feedbackWidth k) := by
  have covered := (path.invariant wide).2
  apply covered_empty
  apply binary_refutation_covered (g := HornHull.binaryPart g) (guard := []) _ (Obstruction.binary_width g) _ hit
  · exact (show 2 ≤ 3 by decide).trans (le_max_left _ _)
  · intro r hr
    exact covered r (List.mem_filter.mp hr).1

private theorem restrict_singleton {g : CNF Nat} {c pins : Clause Nat} {p : Literal Nat}
    (used : c ∈ g) (unique : c.Nodup) (live : p ∈ c)
    (body : ∀ l ∈ c, l ≠ p → neg l ∈ pins)
    (untouched : ∀ q ∈ pins,q.1 ≠ p.1) (blocked : ∀ q ∈ pins,q ∉ c) :
    [p] ∈ g.restrictList pins := by
  induction pins generalizing g c with
  | nil =>
    cases c with
    | nil => exact (List.not_mem_nil live).elim
    | cons x xs =>
      have first : x = p := by
        by_contra away
        exact List.not_mem_nil (body x List.mem_cons_self away)
      subst x
      have tail : xs = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl
        by_cases same : l = p
        · exact (List.nodup_cons.mp unique).1 (same ▸ hl)
        · exact List.not_mem_nil (body l (List.mem_cons_of_mem _ hl) same)
      simpa only [tail,CNF.restrictList_nil] using used
  | cons q qs ih =>
    let rest := c.filter (· ≠ (q.1,!q.2))
    have stays : rest ∈ g.restrict q.1 q.2 :=
      CNF.mem_restrict.mpr ⟨c,used,blocked q List.mem_cons_self,rfl⟩
    have notPivot : p ≠ (q.1,!q.2) := fun e =>
      untouched q List.mem_cons_self (congrArg (fun l : Literal Nat => l.1) e).symm
    have pivotStays : p ∈ rest := List.mem_filter.mpr ⟨live,decide_eq_true notPivot⟩
    apply ih stays (List.Nodup.filter _ unique) pivotStays
    · intro l hl away
      obtain ⟨before,kept⟩ := List.mem_filter.mp hl
      rcases List.mem_cons.mp (body l before away) with first | later
      · have gone : l = neg q := by rw [← first,neg_twice]
        exact (of_decide_eq_true kept gone).elim
      · exact later
    · exact fun l hl => untouched l (List.mem_cons_of_mem _ hl)
    · exact fun l hl inRest => blocked l (List.mem_cons_of_mem _ hl) (List.mem_filter.mp inRest).1

private theorem singleton_under_denial {g : CNF Nat} {c r : Clause Nat} {p : Literal Nat}
    (used : c ∈ g) (unique : c.Nodup) (pivot : p ∈ c)
    (body : ∀ l ∈ c, l ≠ p → l ∈ r)
    (clean : ∀ l ∈ r,l.1 ≠ p.1) (consistent : ∀ l ∈ r,neg l ∉ r) :
    [p] ∈ g.restrictList (r.map neg) := by
  apply restrict_singleton used unique pivot
  · exact fun l hl away => List.mem_map_of_mem (body l hl away)
  · intro q hq
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    exact clean l hl
  · intro q hq hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    apply consistent l hl
    apply body _ hc
    intro e
    have named : (neg l).1 = p.1 := congrArg (fun t : Literal Nat => t.1) e
    exact clean l hl named

private theorem cutReject_of_trace {g : CNF Nat} {pins : Clause Nat}
    (trace : Probe.Trace 0 (g.restrictList pins)) : cutReject g pins = true := by
  have propagated : [] ∈ (g.restrictList pins).unitPropagate :=
    (Probe.emptyRow_iff _).mp (Probe.trace_scan 0 _ trace)
  have visible : [] ∈ cutBoard g pins := List.mem_filter.mpr ⟨propagated,rfl⟩
  exact (cutReject_iff _ _).mpr (CNF.not_satisfiable_of_nil_mem visible)

theorem cut_replays_resolution {g : CNF Nat} {c d r : Clause Nat} {v : Nat}
    (hc : c ∈ g) (hd : d ∈ g) (uniqueC : c.Nodup) (uniqueD : d.Nodup)
    (pos : (v,true) ∈ c) (negated : (v,false) ∈ d)
    (sub : c.resolvent d v ⊆ r) (clean : ∀ l ∈ r,l.1 ≠ v)
    (consistent : ∀ l ∈ r,neg l ∉ r) : cutReject g (r.map neg) = true := by
  let h := g.restrictList (r.map neg)
  have left : [(v,true)] ∈ h :=
    singleton_under_denial hc uniqueC pos (fun _ hl off => sub (Clause.mem_resolvent.mpr (.inl ⟨hl,off⟩)))
      clean consistent
  have right : [(v,false)] ∈ h :=
    singleton_under_denial hd uniqueD negated (fun _ hl off => sub (Clause.mem_resolvent.mpr (.inr ⟨hl,off⟩)))
      clean consistent
  have empty : [] ∈ h.restrict v true :=
    CNF.mem_restrict.mpr ⟨_,right,by simp,by simp⟩
  exact cutReject_of_trace (Probe.Trace.unit (v,true) left (Probe.Trace.empty empty))

theorem Scheduled.replay_resolution {k : Nat} {f g : CNF Nat} {c d r : Clause Nat} {v : Nat}
    (path : Scheduled k f g) (few : r.length ≤ k)
    (hc : c ∈ g) (hd : d ∈ g) (uniqueC : c.Nodup) (uniqueD : d.Nodup)
    (pos : (v,true) ∈ c) (negated : (v,false) ∈ d)
    (sub : c.resolvent d v ⊆ r) (clean : ∀ l ∈ r,l.1 ≠ v)
    (consistent : ∀ l ∈ r,neg l ∉ r) : Scheduled k f (r :: g) := by
  have replay := path.learn (pins := r.map neg) (by simpa only [List.length_map] using few)
    (cut_replays_resolution hc hd uniqueC uniqueD pos negated sub clean consistent)
  simpa [List.map_map,Function.comp_def,neg_twice] using replay

private theorem Scheduled.includes {k : Nat} {f g : CNF Nat} (path : Scheduled k f g) : f ⊆ g := by
  induction path with
  | initial => exact List.Subset.refl _
  | learn _ _ _ ih => exact fun _ hl => List.mem_cons_of_mem _ (ih hl)

private theorem resolvent_avoids_pivot {c d : Clause Nat} {v : Nat} (pos : (v,true) ∈ c) (negated : (v,false) ∈ d)
    (properC : ∀ l ∈ c,neg l ∉ c) (properD : ∀ l ∈ d,neg l ∉ d) :
    ∀ l ∈ c.resolvent d v,l.1 ≠ v := by
  rintro ⟨name,bit⟩ hl same
  change name = v at same
  subst name
  rcases Clause.mem_resolvent.mp hl with ⟨left,off⟩ | ⟨right,off⟩
  · cases bit
    · exact properC _ pos left
    · exact off rfl
  · cases bit
    · exact off rfl
    · exact properD _ negated right

theorem schedule_of_resolution {k : Nat} {f ls : CNF Nat} (proof : f.IsProof ls)
    (width : ∀ c ∈ ls,c.width ≤ k) (proper : ∀ c ∈ ls,∀ l ∈ c,neg l ∉ c) :
    ∃ g, Scheduled k (normalizeRows f) g ∧ ∀ c ∈ ls,c.dedup ∈ g := by
  induction proof with
  | nil =>
    exact ⟨_,.initial,fun _ used => (List.not_mem_nil used).elim⟩
  | mem prev source ih =>
    obtain ⟨g,path,retained⟩ := ih
      (fun c hc => width c (List.mem_cons_of_mem _ hc)) (fun c hc => proper c (List.mem_cons_of_mem _ hc))
    refine ⟨g,path,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | old
    · exact path.includes (List.mem_map_of_mem source)
    · exact retained c old
  | @resolvent before c d v _ left right pos negated ih =>
    let result := c.resolvent d v
    let r := result.dedup
    have priorWidth (cl : Clause Nat) (hl : cl ∈ before) := width cl (List.mem_cons_of_mem _ hl)
    have priorProper (cl : Clause Nat) (hl : cl ∈ before) := proper cl (List.mem_cons_of_mem _ hl)
    obtain ⟨g,path,retained⟩ := ih priorWidth priorProper
    have cap : r.length ≤ k := by
      have count : r.length = result.width := by
        rw [Clause.width,← List.toFinset_card_of_nodup (List.nodup_dedup result)]
        simp
      rw [count]
      exact width result List.mem_cons_self
    have clean : ∀ l ∈ r,l.1 ≠ v := fun l hl =>
      resolvent_avoids_pivot pos negated (priorProper c left) (priorProper d right) l (List.mem_dedup.mp hl)
    have consistent : ∀ l ∈ r,neg l ∉ r := fun l hl oppositeIn =>
      proper result List.mem_cons_self l (List.mem_dedup.mp hl) (List.mem_dedup.mp oppositeIn)
    have sub : Clause.resolvent c.dedup d.dedup v ⊆ r := fun _ hl =>
      List.mem_dedup.mpr (Clause.resolvent_subset_resolvent (fun _ h => List.mem_dedup.mp h)
        (fun _ h => List.mem_dedup.mp h) _ hl)
    have step := path.replay_resolution cap (retained c left) (retained d right)
      (List.nodup_dedup c) (List.nodup_dedup d) (List.mem_dedup.mpr pos) (List.mem_dedup.mpr negated)
      sub clean consistent
    refine ⟨r :: g,step,?_⟩
    intro cl h
    rcases List.mem_cons.mp h with rfl | kept
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (retained cl kept)

theorem refute_by_replaying_resolution {k : Nat} {f ls : CNF Nat} (proof : f.IsProof ls)
    (width : ∀ r ∈ ls,r.width ≤ k) (proper : ∀ r ∈ ls,∀ l ∈ r,neg l ∉ r) (closed : [] ∈ ls) :
    ∃ g, Scheduled k (normalizeRows f) g ∧ cutReject g [] = true := by
  obtain ⟨g,path,retained⟩ := schedule_of_resolution proof width proper
  have ends : [] ∈ g := retained [] closed
  exact ⟨g,path,cutReject_of_trace (Probe.Trace.empty ends)⟩

end CanonicalResidual.UnitCutWidth
