import ResidualProbeLinearSeedScheduleNative
import ResidualScopeGuardStarTriangleFreeRecognition

/-! On a triangle-free linear formula, three pinned names refute only a clause already present. -/
namespace CanonicalResidual.Probe.SupportClosure.LinearSeeds.TriangleBarrier

open Cslib.Logic.PL Cslib.Complexity DistinctSupports
open HornPair (LinearThree)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

def NoTriangleAt (f : CNF Nat) (r : Clause Nat) : Prop :=
  ∀ s ∈ f, ∀ t ∈ f, r ≠ s → s ≠ t → t ≠ r →
    ∀ x ∈ support r ∩ support s, ∀ y ∈ support s ∩ support t, ∀ z ∈ support t ∩ support r,
    x = y ∨ y = z ∨ z = x

theorem noTriangle_at {f : CNF Nat} (noTriangle : NoTriangle f) {r : Clause Nat} (hr : r ∈ f) :
    NoTriangleAt f r := noTriangle r hr

private theorem common {a b : Finset Nat} (thin : (a ∩ b).card ≤ 1) {x y : Nat}
    (xa : x ∈ a) (xb : x ∈ b) (ya : y ∈ a) (yb : y ∈ b) : x = y :=
  Finset.card_le_one_iff.mp thin (Finset.mem_inter.mpr ⟨xa,xb⟩) (Finset.mem_inter.mpr ⟨ya,yb⟩)

theorem union_thin {f : CNF Nat} (linear : LinearThree f)
    {r s t : Clause Nat} (noTriangle : NoTriangleAt f r) (hr : r ∈ f) (hs : s ∈ f) (ht : t ∈ f)
    (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r) {pivot : Nat}
    (pr : pivot ∈ support r) (ps : pivot ∈ support s) :
    (support t ∩ (support r ∪ support s)).card ≤ 1 := by
  have rt := linear.2 r hr t ht tr.symm
  have ts := linear.2 s hs t ht st
  have cross {x y : Nat} (xt : x ∈ support t) (yt : y ∈ support t)
      (xr : x ∈ support r) (ys : y ∈ support s) : x = y := by
    have triangle := noTriangle s hs t ht rs st tr
      pivot (Finset.mem_inter.mpr ⟨pr,ps⟩) y (Finset.mem_inter.mpr ⟨ys,yt⟩) x (Finset.mem_inter.mpr ⟨xt,xr⟩)
    rcases triangle with py | yx | xp
    · exact common rt xr xt (py ▸ pr) yt
    · exact yx.symm
    · exact common ts (xp.symm ▸ ps) xt ys yt
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨xt,nearX⟩ := Finset.mem_inter.mp hx
  obtain ⟨yt,nearY⟩ := Finset.mem_inter.mp hy
  rcases Finset.mem_union.mp nearX with xr | xs <;> rcases Finset.mem_union.mp nearY with yr | ys
  · exact common rt xr xt yr yt
  · exact cross xt yt xr ys
  · exact (cross yt xt yr xs).symm
  · exact common ts xs xt ys yt

private theorem pin_scope {f : CNF Nat} {scope : Finset Nat} (closed : Closed f scope.toList)
    {pins : Clause Nat} (included : (pins.map Prod.fst).toFinset ⊆ scope) {g : CNF Nat}
    (frame : internal f scope.toList ⊆ g) (hit : Probe.scan 0 (f.restrictList pins) = true) :
    ¬ (g.restrictList pins).Satisfiable := by
  have planted (l : Literal Nat) (hl : l ∈ pins) : l.1 ∈ scope.toList :=
    Finset.mem_toList.mpr (included (List.mem_toFinset.mpr (List.mem_map_of_mem hl)))
  have inScope := (scan_internal_eq closed pins planted).trans hit
  exact ((Probe.scan_trace 0 _ inScope).mono (restrictList_mono frame pins)).unsat

private theorem one_internal {f : CNF Nat} (linear : LinearThree f) {r : Clause Nat}
    {s : Finset Nat} (thin : ∀ c ∈ f, c ≠ r → (support c ∩ s).card ≤ 1) : internal f s.toList ⊆ ([r] : CNF Nat) := by
  intro c hc
  have listed := (internal_iff.mp hc).1
  by_contra no
  have low := thin c listed (fun h => no (List.mem_singleton.mpr h))
  have subset := internal_scope hc
  rw [Finset.toList_toFinset] at subset
  rw [Finset.inter_eq_left.mpr subset,(linear.1 c listed).2] at low
  omega

private theorem two_internal {f : CNF Nat} (linear : LinearThree f) {r s : Clause Nat} {t : Finset Nat}
    (thin : ∀ c ∈ f,c ≠ r → c ≠ s → (support c ∩ t).card ≤ 1) : internal f t.toList ⊆ ([r,s] : CNF Nat) := by
  intro c hc
  have listed := (internal_iff.mp hc).1
  by_contra no
  have low := thin c listed (fun h => no (by simp [h])) (fun h => no (by simp [h]))
  have subset := internal_scope hc
  rw [Finset.toList_toFinset] at subset
  rw [Finset.inter_eq_left.mpr subset,(linear.1 c listed).2] at low
  omega

private theorem two_clauses_survive {r s pins : Clause Nat} {a b : Literal Nat}
    (ar : a ∈ r) (bs : b ∈ s) (distinct : a.1 ≠ b.1) (ap : a.1 ∉ pins.map Prod.fst)
    (bp : b.1 ∉ pins.map Prod.fst) : (CNF.restrictList [r,s] pins).Satisfiable := by
  let base (v : Nat) := if v = a.1 then a.2 else b.2
  refine ⟨base,?_⟩
  rw [CNF.eval_restrictList]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro row seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨a,ar,(untouched_assignment pins base ap).trans (by simp [base])⟩
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨b,bs,(untouched_assignment pins base bp).trans (by simp [base,Ne.symm distinct])⟩

private theorem no_conflict_outside_row {f : CNF Nat} (linear : LinearThree f)
    {r pins : Clause Nat} (noTriangle : NoTriangleAt f r) (hr : r ∈ f) {u v w : Nat} (ur : u ∈ support r) (vr : v ∈ support r)
    (outside : w ∉ support r) (seeds : (pins.map Prod.fst).toFinset = {u,v,w}) :
    Probe.scan 0 (f.restrictList pins) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  let R := support r
  have pickFree : ∃ x ∈ R, x ∉ ({u,v} : Finset Nat) := by
    have large : ({u,v} : Finset Nat).card < R.card := by
      change ({u,v} : Finset Nat).card < (support r).card
      rw [(linear.1 r hr).2]
      exact Nat.lt_of_le_of_lt (card_pair u v) (by decide)
    exact Finset.exists_mem_notMem_of_card_lt_card large
  obtain ⟨v₀,inside,apart⟩ := pickFree
  obtain ⟨l,hl,rfl⟩ := support_mem.mp inside
  have plantedIn {d : Finset Nat} (rd : R ⊆ d) (wd : w ∈ d) : (pins.map Prod.fst).toFinset ⊆ d := by
    rw [seeds]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact rd ur
    · exact rd vr
    · exact wd
  have lFree : l.1 ∉ pins.map Prod.fst := by
    intro h
    have seen : l.1 ∈ ({u,v,w} : Finset Nat) := seeds ▸ List.mem_toFinset.mpr h
    simp only [Finset.mem_insert,Finset.mem_singleton] at seen
    rcases seen with e | e | e
    · exact apart (by simp [e])
    · exact apart (by simp [e])
    · exact outside (e ▸ inside)
  by_cases bridge : ∃ s ∈ f,w ∈ support s ∧ (R ∩ support s).Nonempty
  · obtain ⟨s,hs,ws,pivot,hp⟩ := bridge
    obtain ⟨pr,ps⟩ := Finset.mem_inter.mp hp
    have rs : r ≠ s := fun eq => outside (eq.symm ▸ ws)
    let d := R ∪ support s
    have rSub : R ⊆ d := Finset.subset_union_left
    have sSub : support s ⊆ d := Finset.subset_union_right
    have thin (t : Clause Nat) (ht : t ∈ f) (tr : t ≠ r) (ts : t ≠ s) : (support t ∩ d).card ≤ 1 :=
      union_thin linear noTriangle hr hs ht rs ts.symm tr pr ps
    have closed : Closed f d.toList := closed_of_overlap linear (fun t ht => by
      rw [Finset.toList_toFinset]
      by_cases tr : t = r
      · exact .inl (tr.symm ▸ rSub)
      by_cases ts : t = s
      · exact .inl (ts.symm ▸ sSub)
      exact .inr (thin t ht tr ts))
    have quiet : internal f d.toList ⊆ ([r,s] : CNF Nat) := two_internal linear thin
    have many : 1 < (support s \ R).card := by
      have one := linear.2 s hs r hr rs.symm
      change (support s ∩ R).card ≤ 1 at one
      have cards := Finset.card_sdiff_add_card_inter (support s) R
      rw [(linear.1 s hs).2] at cards
      omega
    obtain ⟨v₁,fromS,notW⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({w} : Finset Nat).card < (support s \ R).card from by simpa using many)
    obtain ⟨fromS,notR⟩ := Finset.mem_sdiff.mp fromS
    obtain ⟨m,hm,rfl⟩ := support_mem.mp fromS
    have mFree : m.1 ∉ pins.map Prod.fst := by
      intro name
      have found : m.1 ∈ ({u,v,w} : Finset Nat) := seeds ▸ List.mem_toFinset.mpr name
      simp only [Finset.mem_insert,Finset.mem_singleton] at found
      rcases found with e | e | e
      · exact notR (e.symm ▸ ur)
      · exact notR (e.symm ▸ vr)
      · exact notW (Finset.mem_singleton.mpr e)
    have different : l.1 ≠ m.1 := fun eq => notR (eq ▸ inside)
    exact (pin_scope closed (plantedIn rSub (sSub ws)) quiet hit) (two_clauses_survive hl hm different lFree mFree)
  · let d := insert w R
    have rSub : R ⊆ d := Finset.subset_insert _ _
    have thin (s : Clause Nat) (hs : s ∈ f) (sr : s ≠ r) : (support s ∩ d).card ≤ 1 := by
      by_cases atS : w ∈ support s
      · have inside : support s ∩ d ⊆ ({w} : Finset Nat) := by
          intro x hx
          obtain ⟨inS,inD⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp inD with here | elsewhere
          · exact Finset.mem_singleton.mpr here
          · exact (bridge ⟨s,hs,atS,x,Finset.mem_inter.mpr ⟨elsewhere,inS⟩⟩).elim
        simpa using Finset.card_le_card inside
      · have sub : support s ∩ d ⊆ support s ∩ R := by
          intro x hx
          obtain ⟨inS,inD⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨inS,(Finset.mem_insert.mp inD).resolve_left (fun eq => atS (eq ▸ inS))⟩
        exact (Finset.card_le_card sub).trans (linear.2 s hs r hr sr)
    have closed : Closed f d.toList := closed_of_overlap linear (fun s hs => by
      rw [Finset.toList_toFinset]
      by_cases sr : s = r
      · exact .inl (sr.symm ▸ rSub)
      · exact .inr (thin s hs sr))
    have quiet : internal f d.toList ⊆ ([r] : CNF Nat) := one_internal linear thin
    exact (pin_scope closed (plantedIn rSub (Finset.mem_insert_self _ _)) quiet hit) (single_clause_survives hl lFree)

private theorem seed_row_implied {f : CNF Nat} (linear : LinearThree f) {r pins : Clause Nat} (hr : r ∈ f)
    (scope : (pins.map Prod.fst).toFinset = support r) (distinct : (pins.map Prod.fst).Nodup)
    (hit : Probe.scan 0 (f.restrictList pins) = true) : r ⊆ pins.map Std.Sat.Literal.negate := by
  let d := support r
  have closed : Closed f d.toList := closed_of_overlap linear (fun s hs => by
    rw [Finset.toList_toFinset]
    by_cases sr : s = r
    · subst s; exact .inl fun _ h => h
    · exact .inr (linear.2 s hs r hr sr))
  have thin (s : Clause Nat) (hs : s ∈ f) (sr : s ≠ r) : (support s ∩ d).card ≤ 1 := linear.2 s hs r hr sr
  have planted : (pins.map Prod.fst).toFinset ⊆ d := by
    rw [scope]
  have impossible := pin_scope closed planted (one_internal linear thin) hit
  let a := CNF.applyAssignList pins (fun _ => false)
  have respects (l : Literal Nat) (hl : l ∈ pins) : a l.1 = l.2 := CNF.applyAssignList_eq_of_nodup distinct _ hl
  have fails : r.eval a = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have eval : CNF.eval a [r] = true := (CNF.eval_eq_true_iff ..).mpr fun s hs => (List.mem_singleton.mp hs).symm ▸ h
    exact impossible ((CNF.satisfiable_restrictList_iff [r] distinct).mpr ⟨a,respects,eval⟩)
  intro l hl
  have here : l.1 ∈ (pins.map Prod.fst).toFinset := scope.symm ▸ support_mem.mpr ⟨l,hl,rfl⟩
  obtain ⟨p,hp,name⟩ := List.mem_map.mp (List.mem_toFinset.mp here)
  have off : a l.1 ≠ l.2 := fun yes => Bool.false_ne_true
    (fails.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,yes⟩))
  have polarity : l.2 = !p.2 := by
    have value := respects p hp
    rw [name] at value
    cases x : l.2 <;> cases y : p.2 <;> simp_all
  exact List.mem_map.mpr ⟨p,hp,Prod.ext name (show (!p.2) = l.2 from polarity.symm)⟩

theorem conflict_subsumed_at_quiet_anchor {f : CNF Nat} (linear : LinearThree f)
    {r pins : Clause Nat} (hr : r ∈ f) (quiet : NoTriangleAt f r) (three : pins.length = 3)
    (distinct : (pins.map Prod.fst).Nodup) (shared : 1 < (support r ∩ (pins.map Prod.fst).toFinset).card)
    (hit : Probe.scan 0 (f.restrictList pins) = true) : r ⊆ pins.map Std.Sat.Literal.negate := by
  let domain := (pins.map Prod.fst).toFinset
  have card : domain.card = 3 := by
    change (pins.map Prod.fst).toFinset.card = 3
    rw [List.toFinset_card_of_nodup distinct,List.length_map,three]
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp shared
  obtain ⟨ur,up⟩ := Finset.mem_inter.mp hu
  obtain ⟨vr,vp⟩ := Finset.mem_inter.mp hv
  obtain ⟨w,wp,other⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({u,v} : Finset Nat).card < domain.card by rw [card]; exact Nat.lt_of_le_of_lt (card_pair u v) (by decide))
  have uw : u ≠ w := fun eq => other (by simp [eq])
  have vw : v ≠ w := fun eq => other (by simp [eq])
  have all : ({u,v,w} : Finset Nat) = domain := Finset.eq_of_subset_of_card_le
    (fun x hx => by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [card,Finset.card_triple_eq_three_iff.mpr ⟨uv,uw,vw⟩])
  by_cases wr : w ∈ support r
  · have equal : domain = support r := by
      rw [← all]
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [(linear.1 r hr).2,Finset.card_triple_eq_three_iff.mpr ⟨uv,uw,vw⟩]
    exact seed_row_implied linear hr equal distinct hit
  · exact (Bool.false_ne_true ((no_conflict_outside_row linear quiet hr ur vr wr all.symm).symm.trans hit)).elim

theorem new_conflict_requires_triangle {f : CNF Nat} (linear : LinearThree f)
    {r pins : Clause Nat} (hr : r ∈ f) (three : pins.length = 3) (distinct : (pins.map Prod.fst).Nodup)
    (shared : 1 < (support r ∩ (pins.map Prod.fst).toFinset).card) (hit : Probe.scan 0 (f.restrictList pins) = true)
    (newClause : ¬ ∃ c ∈ f,c ⊆ pins.map Std.Sat.Literal.negate) :
    ∃ s ∈ f, ∃ t ∈ f, r ≠ s ∧ s ≠ t ∧ t ≠ r ∧
      ∃ x ∈ support r ∩ support s, ∃ y ∈ support s ∩ support t, ∃ z ∈ support t ∩ support r,
        x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  classical
  have blocked : ¬ NoTriangleAt f r := fun quiet =>
    newClause ⟨r,hr,conflict_subsumed_at_quiet_anchor linear hr quiet three distinct shared hit⟩
  unfold NoTriangleAt at blocked
  push Not at blocked
  exact blocked

theorem conflict_has_source_clause {f : CNF Nat} (linear : LinearThree f) (noTriangle : NoTriangle f)
    (pins : Clause Nat) (three : pins.length = 3) (distinct : (pins.map Prod.fst).Nodup)
    (hit : Probe.scan 0 (f.restrictList pins) = true) : ∃ r ∈ f,r ⊆ pins.map Std.Sat.Literal.negate := by
  obtain ⟨r,hr,shared⟩ := first_shared_pair linear pins hit
  exact ⟨r,hr,conflict_subsumed_at_quiet_anchor linear hr (noTriangle_at noTriangle hr) three distinct shared hit⟩

private theorem opposite_source_empties {f : CNF Nat} {r pins : Clause Nat} (hr : r ∈ f)
    (distinct : (pins.map Prod.fst).Nodup) (contained : r ⊆ pins.map Std.Sat.Literal.negate) :
    [] ∈ f.restrictList pins := by
  induction pins generalizing f r with
  | nil =>
    have empty : r = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by simpa using contained hl
    subst r
    exact hr
  | cons p ps ih =>
    have unique := List.nodup_cons.mp distinct
    have unsatisfied : (p.1,p.2) ∉ r := by
      intro present
      obtain ⟨l,hl,eq⟩ := List.mem_map.mp (contained present)
      rcases List.mem_cons.mp hl with head | tail
      · subst l
        have bit : (!p.2) = p.2 := congrArg Prod.snd eq
        cases h : p.2 <;> simp [h] at bit
      · have name := congrArg (fun x : Literal Nat => x.1) eq
        have same : l.1 = p.1 := name
        exact unique.1 (same ▸ List.mem_map_of_mem tail)
    let reduced := r.filter (fun l => decide (l ≠ (p.1,!p.2)))
    have remains : reduced ∈ f.restrict p.1 p.2 := CNF.mem_restrict.mpr ⟨r,hr,unsatisfied,rfl⟩
    have smaller : reduced ⊆ ps.map Std.Sat.Literal.negate := by
      intro l hl
      obtain ⟨old,off⟩ := List.mem_filter.mp hl
      obtain ⟨p',used,eq⟩ := List.mem_map.mp (contained old)
      rcases List.mem_cons.mp used with rfl | tail
      · exact ((of_decide_eq_true off) eq.symm).elim
      · exact List.mem_map.mpr ⟨p',tail,eq⟩
    exact ih remains unique.2 smaller

theorem three_pin_conflict_iff {f : CNF Nat} (linear : LinearThree f) (noTriangle : NoTriangle f)
    (pins : Clause Nat) (three : pins.length = 3) (distinct : (pins.map Prod.fst).Nodup) :
    Probe.scan 0 (f.restrictList pins) = true ↔ ∃ r ∈ f,r ⊆ pins.map Std.Sat.Literal.negate := by
  constructor
  · exact conflict_has_source_clause linear noTriangle pins three distinct
  · rintro ⟨r,hr,inside⟩
    exact Probe.trace_scan 0 _ (.empty (opposite_source_empties hr distinct inside))

private theorem assigned_names {s : Names} (size : s.length = 3) {p : Clause Nat} (used : p ∈ assignments s) :
    p.map Prod.fst = s := by
  rcases s with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩ <;> simp at size
  subst rest
  simp only [assignments,List.mem_flatMap,List.mem_map] at used
  obtain ⟨_,_,_,_,_,_,rfl⟩ := used
  rfl

theorem all_learned_are_subsumed {f : CNF Nat} (linear : LinearThree f) (noTriangle : NoTriangle f)
    {c : Clause Nat} (seen : c ∈ learn f) : ∃ r ∈ f,r ⊆ c := by
  obtain ⟨s,offered,inBatch⟩ := List.mem_flatMap.mp (List.mem_dedup.mp seen)
  obtain ⟨p,used,rfl⟩ := List.mem_map.mp inBatch
  obtain ⟨word,hit⟩ := List.mem_filter.mp used
  obtain ⟨size,distinct⟩ := schedule_shape offered
  have names := assigned_names size word
  have arity : p.length = 3 := (List.length_map ..).symm.trans ((congrArg List.length names).trans size)
  have unique : (p.map Prod.fst).Nodup := names.symm ▸ distinct
  have source : Probe.scan 0 (f.restrictList p) = true := by
    simpa only [scan_focus_eq (f,s) p (assignments_seeded size p word)] using hit
  exact conflict_has_source_clause linear noTriangle p arity unique source

theorem fresh_empty {f : CNF Nat} (linear : LinearThree f) (noTriangle : NoTriangle f) : fresh f = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro c hc used
  obtain ⟨r,hr,inside⟩ := all_learned_are_subsumed linear noTriangle hc
  have present : (f.any fun r => WidthThreeProjection.subsumes (r,c)) = true :=
    List.any_eq_true.mpr ⟨r,hr,WidthThreeProjection.subsumes_exact.mpr inside⟩
  simp [present] at used

theorem strengthens_fixed {f : CNF Nat} (linear : LinearThree f) (noTriangle : NoTriangle f) : strengthen f = f := by
  simp [strengthen,fresh_empty linear noTriangle]

end CanonicalResidual.Probe.SupportClosure.LinearSeeds.TriangleBarrier
