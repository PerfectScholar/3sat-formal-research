import ResidualColourPairForcedComponentDecision

/-! A connected set of fixed nonmembers has only one shared tint orientation. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid

open Cslib.Logic.PL
open Erase (Pattern erase)
open TwoPortProjection.Discovery (component mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

def rigid (s : Prepared) : List Nat := (remaining s).filter fun v => forced s.2 v false

def rigidGraph (s : Prepared) : Graph := induce (joint s.1) (rigid s)

def rigidPart (s : Prepared) (v : Nat) : List Nat := component (rigidGraph s,v)

def cuts (s : Prepared) : List (List Nat) := ((rigid s).map (rigidPart s)).dedup

abbrev Cut := Prepared × List Nat

def outside (q : Cut) : List Nat := (remaining q.1).filter fun v => !q.2.contains v

def outsideGraph (q : Cut) : Graph := induce (joint q.1.1) (outside q)

def patchAt (q : Cut) (v : Nat) : List Nat := q.2 ++ component (outsideGraph q,v)

def scopes (q : Cut) : List (List Nat) := q.2 :: ((outside q).map (patchAt q)).dedup

def Fixed (p : Pattern) (cut : List Nat) : Prop :=
  ∀ v ∈ cut, ∀ z : Nat → Bool, (frame p).eval z = true → z v = false

def Connected (p : Pattern) (cut : List Nat) : Prop :=
  ∃ root, ∀ v ∈ cut, Merge.Walk (induce (joint p) cut).2 root v

private theorem induced_edge {g : Graph} {xs : List Nat} {e : Edge} :
    e ∈ (induce g xs).2 ↔ e ∈ g.2 ∧ e.1 ∈ xs ∧ e.2 ∈ xs := by simp [induce]

theorem cut_fixed {p : Pattern} {cut : List Nat} (used : cut ∈ cuts (prepare p)) : Fixed p cut := by
  obtain ⟨root,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  intro v inside z fit
  have inRigid : v ∈ rigid (prepare p) := (mem_component.mp inside).1
  exact forced_exact.mp (List.mem_filter.mp inRigid).2 z fit

private theorem path_inside {g : Graph} {xs : List Nat} {root v : Nat}
    (path : Merge.Walk (induce g xs).2 root v) :
    Merge.Walk (induce g (component (induce g xs,root))).2 root v := by
  induction path with
  | refl => exact .refl
  | @tail a b before edge ih =>
    have transfer {e : Edge} (h : e ∈ (induce g xs).2)
        (leftPath : Merge.Walk (induce g xs).2 root e.1)
        (rightPath : Merge.Walk (induce g xs).2 root e.2) :
        e ∈ (induce g (component (induce g xs,root))).2 := by
      obtain ⟨source,left,right⟩ := induced_edge.mp h
      exact induced_edge.mpr ⟨source,mem_component.mpr ⟨left,leftPath⟩,mem_component.mpr ⟨right,rightPath⟩⟩
    rcases edge with edge | edge
    · exact ih.tail (.inl (transfer edge before (before.tail (.inl edge))))
    · exact ih.tail (.inr (transfer edge (before.tail (.inr edge)) before))

theorem cut_connected {s : Prepared} {cut : List Nat} (used : cut ∈ cuts s) : Connected s.1 cut := by
  obtain ⟨root,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact ⟨root,fun _ h => path_inside (mem_component.mp h).2⟩

theorem outside_iff {s : Prepared} {cut : List Nat} {v : Nat} :
    v ∈ outside (s,cut) ↔ v ∈ remaining s ∧ v ∉ cut := by simp [outside]

theorem scope_at_mem {q : Cut} {v : Nat} (live : v ∈ outside q) : patchAt q v ∈ scopes q :=
  List.mem_cons_of_mem _ (List.mem_dedup.mpr (List.mem_map_of_mem live))

theorem own_patch {q : Cut} {v : Nat} (live : v ∈ outside q) : v ∈ patchAt q v :=
  List.mem_append_right _ (mem_component.mpr ⟨live,.refl⟩)

theorem same_patch {q : Cut} {a b : Nat} (edge : (a,b) ∈ (joint q.1.1).2)
    (left : a ∈ outside q) (right : b ∈ outside q) : patchAt q a = patchAt q b := by
  have inside : (a,b) ∈ (outsideGraph q).2 := induced_edge.mpr ⟨edge,left,right⟩
  exact congrArg (q.2 ++ ·) (TerminalCut.Ports.flood_same (Relation.ReflTransGen.single (.inl inside)))

private theorem off_mem {ns : List Nat} {z : Nat → Bool} {v : Nat} :
    v ∈ localOff ns z ↔ v ∈ ns ∧ z v = false := by simp [localOff]

private theorem same_delta {a b c d : Bool} (sign : (a != b) = (c != d)) :
    (a != c) = (b != d) := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all

def orient (base tint : Nat → Bool) (root : Nat) : Nat → Bool :=
  if tint root = base root then tint else fun v => !tint v

theorem orient_keeps {p : Pattern} {ns : List Nat} {z d : Nat → Bool}
    (fit : ProjectedModel (p,ns) z d) (base : Nat → Bool) (root : Nat) :
    ProjectedModel (p,ns) z (orient base d root) := by
  refine ⟨fit.1,?_⟩
  by_cases h : d root = base root
  · simpa only [orient,ite_eq_left h] using fit.2
  · simpa only [orient,ite_eq_right h] using LearnedSign.SharedParity.parity_flip fit.2

theorem orientation_agrees {p : Pattern} {cut ns : List Nat} {a b base d : Nat → Bool} {root : Nat}
    (reach : ∀ v ∈ cut, Merge.Walk (induce (joint p) cut).2 root v)
    (pinned : Fixed p cut) (included : ∀ v ∈ cut, v ∈ ns)
    (ref : ProjectedModel (p,cut) a base) (localFit : ProjectedModel (p,ns) b d) :
    ∀ v ∈ cut, orient base d root v = base v := by
  let t := orient base d root
  have atRoot : t root = base root := by
    by_cases h : d root = base root
    · simpa only [t,orient,ite_eq_left h] using h
    · simp only [t,orient,ite_eq_right h]
      cases u : d root <;> cases v : base root <;> simp_all
  have fit := orient_keeps localFit base root
  have refEach := (Feedback.system_exact ..).mp ref.2
  have localEach := (Feedback.system_exact ..).mp fit.2
  let delta (v : Nat) := t v != base v
  have across {e : Edge} (edge : e ∈ (induce (joint p) cut).2) : delta e.1 = delta e.2 := by
    obtain ⟨stored,left,right⟩ := induced_edge.mp edge
    have aOff {v : Nat} (h : v ∈ cut) : v ∈ localOff cut a := off_mem.mpr ⟨h,pinned v h a ref.1⟩
    have bOff {v : Nat} (h : v ∈ cut) : v ∈ localOff ns b := off_mem.mpr ⟨included v h,pinned v h b fit.1⟩
    apply same_delta
    rcases List.mem_append.mp stored with odd | even
    · exact (bne_iff_ne.mpr (localEach.1 e odd (bOff left) (bOff right))).trans
        (bne_iff_ne.mpr (refEach.1 e odd (aOff left) (aOff right))).symm
    · exact (bne_eq_false_iff_eq.mpr (localEach.2 e even (bOff left) (bOff right))).trans
        (bne_eq_false_iff_eq.mpr (refEach.2 e even (aOff left) (aOff right))).symm
  intro v live
  have onPath := Merge.walk_eq delta (fun a b arc => arc.elim (across (e := (a,b)))
    (fun h => (across (e := (b,a)) h).symm)) (reach v live)
  exact bne_eq_false_iff_eq.mp (onPath.symm.trans (bne_eq_false_iff_eq.mpr atRoot))

theorem paste {p : Pattern} {cut : List Nat} (pinned : Fixed p cut) (connected : Connected p cut)
    (each : ∀ ns ∈ scopes (prepare p,cut), ProjectedFeasible (p,ns)) :
    ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  classical
  let q : Cut := (prepare p,cut)
  obtain ⟨root,reach⟩ := connected
  obtain ⟨baseZ,baseD,base⟩ := each cut List.mem_cons_self
  have choices (ns : List Nat) (h : ns ∈ scopes q) :
      ∃ m : (Nat → Bool) × (Nat → Bool), ProjectedModel (p,ns) m.1 m.2 := by
    obtain ⟨z,d,fit⟩ := each ns h
    exact ⟨(z,d),fit⟩
  let data (ns : List Nat) := if h : ns ∈ scopes q then Classical.choose (choices ns h) else (baseZ,baseD)
  let color (ns : List Nat) := orient baseD (data ns).2 root
  have valid {v : Nat} (h : v ∈ outside q) :
      ProjectedModel (p,patchAt q v) (data (patchAt q v)).1 (data (patchAt q v)).2 := by
    have used := scope_at_mem h
    simpa [data,used] using Classical.choose_spec (choices (patchAt q v) used)
  let z (v : Nat) := if v ∈ outside q then (data (patchAt q v)).1 v else baseZ v
  let d (v : Nat) := if v ∈ outside q then color (patchAt q v) v else baseD v
  have shared {v : Nat} (live : v ∈ (erase p).1) (notOut : v ∉ outside q)
      {a : Nat → Bool} (fit : (frame p).eval a = true) : baseZ v = a v := by
    by_cases inside : v ∈ cut
    · exact (pinned v inside baseZ base.1).trans (pinned v inside a fit).symm
    · have deleted : v ∉ remaining (prepare p) := fun h => notOut (outside_iff.mpr ⟨h,inside⟩)
      exact (removed_is_selected live deleted base.1).trans (removed_is_selected live deleted fit).symm
  have atCut {v : Nat} (live : v ∈ (erase p).1) (notOut : v ∉ outside q) (off : z v = false) : v ∈ cut := by
    have kept : v ∈ remaining (prepare p) := by
      by_contra removed
      have := removed_is_selected live removed base.1
      simp only [z,ite_eq_right notOut,this,Bool.true_eq_false] at off
    by_contra notCut
    exact notOut (outside_iff.mpr ⟨kept,notCut⟩)
  let Match (ns : List Nat) (a b : Nat → Bool) (v : Nat) :=
    z v = a v ∧ (z v = false → v ∈ localOff ns a ∧ d v = b v)
  have localMatch {x v : Nat} (anchor : x ∈ outside q) (live : v ∈ (erase p).1)
      (same : v ∈ outside q → patchAt q x = patchAt q v) :
      Match (patchAt q x) (data (patchAt q x)).1 (color (patchAt q x)) v := by
    by_cases here : v ∈ outside q
    · have zones := same here
      have za : z v = (data (patchAt q x)).1 v := by simp only [z,ite_eq_left here,zones]
      have da : d v = color (patchAt q x) v := by simp only [d,ite_eq_left here,zones]
      exact ⟨za,fun off => ⟨off_mem.mpr ⟨zones.symm ▸ own_patch here,za.symm.trans off⟩,da⟩⟩
    · have za : z v = (data (patchAt q x)).1 v := (ite_eq_right here).trans (shared live here (valid anchor).1)
      refine ⟨za,fun off => ?_⟩
      have inside := atCut live here off
      have agree := orientation_agrees reach pinned (fun _ h => List.mem_append_left _ h)
        base (valid anchor) v inside
      exact ⟨off_mem.mpr ⟨List.mem_append_left _ inside,za.symm.trans off⟩,
        (ite_eq_right here).trans agree.symm⟩
  have baseMatch {v : Nat} (live : v ∈ (erase p).1) (notOut : v ∉ outside q) :
      Match cut baseZ baseD v := by
    have za : z v = baseZ v := ite_eq_right notOut
    exact ⟨za,fun off => ⟨off_mem.mpr ⟨atCut live notOut off,za.symm.trans off⟩,ite_eq_right notOut⟩⟩
  have pairFit {e : Edge} (left : e.1 ∈ (erase p).1) (right : e.2 ∈ (erase p).1) (edge : e ∈ (joint p).2) :
      ∃ ns a b, ProjectedModel (p,ns) a b ∧ Match ns a b e.1 ∧ Match ns a b e.2 := by
    by_cases l : e.1 ∈ outside q
    · exact ⟨_,_,_,orient_keeps (valid l) baseD root,localMatch l left (fun _ => rfl),
        localMatch l right (same_patch edge l)⟩
    · by_cases r : e.2 ∈ outside q
      · exact ⟨_,_,_,orient_keeps (valid r) baseD root,
          localMatch r left (fun h => (same_patch edge h r).symm),localMatch r right (fun _ => rfl)⟩
      · exact ⟨_,_,_,base,baseMatch left l,baseMatch right r⟩
  refine ⟨z,d,(frame_exact p z).mpr ⟨?_,?_⟩,?_,?_⟩
  · intro e used
    obtain ⟨left,right⟩ := exterior_edge_names used
    obtain ⟨_,a,_,model,l,r⟩ := pairFit left right (List.mem_append_left _ used)
    rw [l.1,r.1]
    exact ((frame_exact p a).mp model.1).1 e used
  · intro e used
    have stored := (List.mem_filter.mp used).1
    obtain ⟨left,right⟩ := table_names stored
    obtain ⟨_,a,_,model,l,r⟩ := pairFit left right (List.mem_append_right _ stored)
    rw [l.1,r.1]
    exact ((frame_exact p a).mp model.1).2 e used
  · intro e used x y
    obtain ⟨left,right⟩ := exterior_edge_names used
    obtain ⟨_,_,_,model,l,r⟩ := pairFit left right (List.mem_append_left _ used)
    obtain ⟨a,b⟩ := l.2 x
    obtain ⟨c,k⟩ := r.2 y
    rw [b,k]
    exact ((Feedback.system_exact ..).mp model.2).1 e used a c
  · intro e used x y
    obtain ⟨left,right⟩ := table_names used
    obtain ⟨_,_,_,model,l,r⟩ := pairFit left right (List.mem_append_right _ used)
    obtain ⟨a,b⟩ := l.2 x
    obtain ⟨c,k⟩ := r.2 y
    rw [b,k]
    exact ((Feedback.system_exact ..).mp model.2).2 e used a c

theorem scopes_exact {p : Pattern} {cut : List Nat} (pinned : Fixed p cut) (connected : Connected p cut) :
    (∀ ns ∈ scopes (prepare p,cut), ProjectedFeasible (p,ns)) ↔
      ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d :=
  ⟨paste pinned connected,fun ⟨z,d,model,signs⟩ ns _ => ⟨z,d,restrict_model model signs ns⟩⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid
