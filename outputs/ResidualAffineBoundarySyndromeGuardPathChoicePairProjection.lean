import ResidualAffineBoundarySyndromeGuardPathChoiceFusionTerminal
import ResidualWideRelativeHellyEliminationNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoicePairProjection

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.WideRelativeCompletion
open CompatibilityClosure (Domain Domains Feasible)
open PairCompatibility (Board Vertex Endpoint Pair Unique Model allowed allowed_exact liveRows live_exact
  interacts endpoints prepare inspect)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins

set_option maxHeartbeats 1550000
set_option maxRecDepth 4600

abbrev Duo := Vertex × Vertex
abbrev Joint := Clause Nat × Clause Nat
abbrev Frame := List Vertex × List Joint × List Vertex
abbrev Task := Board × Duo

def outside (s : Board) (d : Duo) : List Vertex :=
  s.1.filter fun v => (v.1 != d.1.1) && (v.1 != d.2.1)

def joinsWith (s : Board) (d : Duo) (p : Clause Nat) (right : Domain) : List Joint :=
  (right.filter fun q => allowed s (d.1.1,p) (d.2.1,q)).map (p,·)

def joints (s : Board) (d : Duo) : List Joint :=
  (liveRows s d.1).flatMap fun p => joinsWith s d p (liveRows s d.2)

def boundary (s : Board) (d : Duo) (left : List Vertex) : List Vertex :=
  left.filter fun v => interacts s d.1 v || interacts s d.2 v

def read (t : Task) : Frame :=
  let ext := outside t.1 t.2
  (ext,joints t.1 t.2,boundary t.1 t.2 ext)

def family (s : Board) (near : List Vertex) : List Endpoint :=
  (endpoints near).filter fun e => allowed s e e

def supports (t : Task) (j : Joint) (e : Endpoint) : Bool :=
  allowed t.1 (t.2.1.1,j.1) e && allowed t.1 (t.2.2.1,j.2) e

def witnessed (t : Task) (f : Frame) : Bool :=
  decide (f.2.2.length ≤ 2) ||
    PairCompatibility.Helly.scan f.2.1 (family t.1 f.2.2) (supports t)

def keep (t : Task) (links : List Joint) (near : List Nat) (pq : Pair) : Bool :=
  if near.contains pq.1.1 && near.contains pq.2.1 then
    links.any fun j => supports t j pq.1 && supports t j pq.2
  else true

def project (t : Task) (f : Frame) : Board :=
  let remaining := f.1.map Prod.fst
  let near := f.2.2.map Prod.fst
  (f.1,t.1.2.filter fun pq =>
    remaining.contains pq.1.1 && remaining.contains pq.2.1 && keep t f.2.1 near pq)

def deadEnd (t : Task) : Board :=
  (t.1.1.filter fun v => v.1 == t.2.1.1,[])

def fire (t : Task) (f : Frame) : Option Board :=
  if f.2.1.isEmpty then some (deadEnd t)
  else if witnessed t f then some (project t f)
  else none

def gate (t : Task) : Option Board :=
  if t.2.1.1 == t.2.2.1 then none else fire t (read t)

theorem outside_spec {s : Board} {d : Duo} {v : Vertex} :
    v ∈ outside s d ↔ v ∈ s.1 ∧ v.1 ≠ d.1.1 ∧ v.1 ≠ d.2.1 := by
  simp [outside,List.mem_filter,Bool.and_eq_true,bne_iff_ne]

theorem joints_spec {s : Board} {d : Duo} {j : Joint} :
    j ∈ joints s d ↔ j.1 ∈ liveRows s d.1 ∧ j.2 ∈ liveRows s d.2 ∧
      allowed s (d.1.1,j.1) (d.2.1,j.2) = true := by
  rcases j with ⟨p,q⟩
  constructor
  · intro h
    obtain ⟨x,hx,linked⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp linked
    have ex : x = p := congrArg Prod.fst eq
    have ey : y = q := congrArg Prod.snd eq
    subst x
    subst y
    exact ⟨hx,(List.mem_filter.mp hy).1,(List.mem_filter.mp hy).2⟩
  · rintro ⟨hp,hq,allowed⟩
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem (List.mem_filter.mpr ⟨hq,allowed⟩)⟩

private theorem model_view {s : Board} :
    Model s ↔ ∃ pick : Nat → Clause Nat, (∀ v ∈ s.1, pick v.1 ∈ liveRows s v) ∧
      ∀ u ∈ s.1, ∀ v ∈ s.1, allowed s (u.1,pick u.1) (v.1,pick v.1) = true := by
  constructor
  · rintro ⟨pick,rows,edge⟩
    refine ⟨pick,fun v hv => live_exact.mpr ⟨rows v hv,(allowed_exact ..).mpr ⟨edge v hv v hv,edge v hv v hv⟩⟩,
      fun u hu v hv => (allowed_exact ..).mpr ⟨edge u hu v hv,edge v hv u hu⟩⟩
  · rintro ⟨pick,rows,edge⟩
    exact ⟨pick,fun v hv => (live_exact.mp (rows v hv)).1,fun u hu v hv => ((allowed_exact ..).mp (edge u hu v hv)).1⟩

private theorem wholly_supported {s : Board} {u v : Vertex} {p q : Clause Nat}
    (no : interacts s u v = false) (hp : p ∈ liveRows s u) (hq : q ∈ liveRows s v) :
    allowed s (u.1,p) (v.1,q) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro bad
  exact Bool.false_ne_true (no.symm.trans (List.any_eq_true.mpr
    ⟨p,hp,List.any_eq_true.mpr ⟨q,hq,by simp [bad]⟩⟩))

private theorem common_small {α β : Type} {ground : List α} {test : α → β → Bool}
    {picked : List β} (nonempty : ground ≠ []) (few : picked.length ≤ 2)
    (pairwise : PairCompatibility.Helly.PairwiseSupport ground test picked) :
    PairCompatibility.Helly.Common ground test picked := by
  rcases picked with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨w,hw,by simp⟩
  · obtain ⟨w,hw,yes⟩ := pairwise x (by simp) x (by simp)
    exact ⟨w,hw,fun f hf => yes f (List.mem_cons_of_mem _ hf)⟩
  · exact pairwise x (by simp) y (by simp)
  · simp at few

private theorem project_pair {t : Task} {u v : Vertex}
    (hu : u ∈ outside t.1 t.2) (hv : v ∈ outside t.1 t.2) (p q : Clause Nat) :
    ((u.1,p),(v.1,q)) ∈ (project t (read t)).2 ↔ ((u.1,p),(v.1,q)) ∈ t.1.2 ∧
      keep t (joints t.1 t.2) ((boundary t.1 t.2 (outside t.1 t.2)).map Prod.fst) ((u.1,p),(v.1,q)) = true := by
  have left : u.1 ∈ (outside t.1 t.2).map Prod.fst := List.mem_map_of_mem hu
  have right : v.1 ∈ (outside t.1 t.2).map Prod.fst := List.mem_map_of_mem hv
  simp [project,read,left,right]

theorem project_live_names {t : Task} {pq : Pair} (seen : pq ∈ (project t (read t)).2) :
    pq.1.1 ∈ (outside t.1 t.2).map Prod.fst ∧ pq.2.1 ∈ (outside t.1 t.2).map Prod.fst := by
  have check := (List.mem_filter.mp seen).2
  exact ⟨List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1,
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2⟩

def ExtendsProjected (t : Task) : Prop :=
  ∀ pick : Nat → Clause Nat,
    (∀ v ∈ outside t.1 t.2, pick v.1 ∈ liveRows t.1 v) →
    (∀ u ∈ outside t.1 t.2, ∀ v ∈ outside t.1 t.2,
      ((u.1,pick u.1),(v.1,pick v.1)) ∈ (project t (read t)).2) →
      ∃ j ∈ joints t.1 t.2, ∀ v ∈ outside t.1 t.2, supports t j (v.1,pick v.1) = true

theorem support_of_boundary {t : Task} {pick : Nat → Clause Nat} {j : Joint}
    (live : ∀ v ∈ outside t.1 t.2, pick v.1 ∈ liveRows t.1 v)
    (used : j ∈ joints t.1 t.2)
    (boundaryFit : ∀ v ∈ boundary t.1 t.2 (outside t.1 t.2), supports t j (v.1,pick v.1) = true) :
    ∀ v ∈ outside t.1 t.2, supports t j (v.1,pick v.1) = true := by
  intro v hv
  by_cases watched : v ∈ boundary t.1 t.2 (outside t.1 t.2)
  · exact boundaryFit v watched
  · have no : (interacts t.1 t.2.1 v || interacts t.1 t.2.2 v) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun yes => watched (List.mem_filter.mpr ⟨hv,yes⟩)
    obtain ⟨noA,noB⟩ := Bool.or_eq_false_iff.mp no
    have pair := joints_spec.mp used
    exact Bool.and_eq_true_iff.mpr ⟨wholly_supported noA pair.1 (live v hv),
      wholly_supported noB pair.2.1 (live v hv)⟩

private theorem projected_witness {t : Task} (nonempty : joints t.1 t.2 ≠ [])
    (pass : witnessed t (read t) = true) (pick : Nat → Clause Nat)
    (live : ∀ v ∈ outside t.1 t.2, pick v.1 ∈ liveRows t.1 v)
    (edge : ∀ u ∈ outside t.1 t.2, ∀ v ∈ outside t.1 t.2,
      ((u.1,pick u.1),(v.1,pick v.1)) ∈ (project t (read t)).2) :
    ∃ j ∈ joints t.1 t.2, ∀ v ∈ outside t.1 t.2, supports t j (v.1,pick v.1) = true := by
  let near := boundary t.1 t.2 (outside t.1 t.2)
  let chosen := near.map fun v => (v.1,pick v.1)
  have pickedLive {v : Vertex} (hv : v ∈ near) := live v (List.mem_filter.mp hv).1
  have pairs : PairCompatibility.Helly.PairwiseSupport (joints t.1 t.2) (supports t) chosen := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have huOuter := (List.mem_filter.mp hu).1
    have hvOuter := (List.mem_filter.mp hv).1
    have h := ((project_pair huOuter hvOuter _ _).mp (edge u huOuter v hvOuter)).2
    have ur : u.1 ∈ near.map Prod.fst := List.mem_map_of_mem hu
    have vr : v.1 ∈ near.map Prod.fst := List.mem_map_of_mem hv
    change keep t (joints t.1 t.2) (near.map Prod.fst) ((u.1,pick u.1),(v.1,pick v.1)) = true at h
    have ⟨j,hj,test⟩ := List.any_eq_true.mp (by simpa [keep,ur,vr] using h :
      (joints t.1 t.2).any (fun j => supports t j (u.1,pick u.1) && supports t j (v.1,pick v.1)) = true)
    refine ⟨j,hj,fun e he => ?_⟩
    rcases List.mem_pair.mp he with one | two
    · rw [one]; exact (Bool.and_eq_true_iff.mp test).1
    · rw [two]; exact (Bool.and_eq_true_iff.mp test).2
  have common : PairCompatibility.Helly.Common (joints t.1 t.2) (supports t) chosen := by
    simp only [witnessed,Bool.or_eq_true] at pass
    rcases pass with short | helly
    · apply common_small nonempty _ pairs
      simpa [chosen,near,read] using of_decide_eq_true short
    · apply PairCompatibility.Helly.common_of_scan nonempty helly chosen _ pairs
      intro e he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem (live_exact.mp (pickedLive hv)).1⟩,
        (live_exact.mp (pickedLive hv)).2⟩
  obtain ⟨j,hj,witness⟩ := common
  exact ⟨j,hj,support_of_boundary live hj (fun v hv => witness _ (List.mem_map_of_mem hv))⟩

theorem exterior_exact_of {t : Task} (extendsAll : ExtendsProjected t) {pick : Nat → Clause Nat}
    (live : ∀ v ∈ outside t.1 t.2, pick v.1 ∈ liveRows t.1 v)
    (old : ∀ u ∈ outside t.1 t.2, ∀ v ∈ outside t.1 t.2,
      allowed t.1 (u.1,pick u.1) (v.1,pick v.1) = true) :
    (∀ u ∈ outside t.1 t.2, ∀ v ∈ outside t.1 t.2,
      ((u.1,pick u.1),(v.1,pick v.1)) ∈ (project t (read t)).2) ↔
      ∃ j ∈ joints t.1 t.2, ∀ v ∈ outside t.1 t.2, supports t j (v.1,pick v.1) = true := by
  constructor
  · exact extendsAll pick live
  · rintro ⟨j,listed,extendsAll⟩ u hu v hv
    apply (project_pair hu hv _ _).mpr
    refine ⟨((allowed_exact ..).mp (old u hu v hv)).1,?_⟩
    unfold keep
    split
    · exact List.any_eq_true.mpr ⟨j,listed,Bool.and_eq_true_iff.mpr ⟨extendsAll u hu,extendsAll v hv⟩⟩
    · rfl

theorem exterior_exact {t : Task} (nonempty : joints t.1 t.2 ≠ [])
    (pass : witnessed t (read t) = true) {pick : Nat → Clause Nat}
    (live : ∀ v ∈ outside t.1 t.2, pick v.1 ∈ liveRows t.1 v)
    (old : ∀ u ∈ outside t.1 t.2, ∀ v ∈ outside t.1 t.2,
      allowed t.1 (u.1,pick u.1) (v.1,pick v.1) = true) :
    (∀ u ∈ outside t.1 t.2, ∀ v ∈ outside t.1 t.2,
      ((u.1,pick u.1),(v.1,pick v.1)) ∈ (project t (read t)).2) ↔
      ∃ j ∈ joints t.1 t.2, ∀ v ∈ outside t.1 t.2, supports t j (v.1,pick v.1) = true :=
  exterior_exact_of (projected_witness nonempty pass) live old

theorem project_exact_of {s : Board} {d : Duo} (unique : Unique s) (ha : d.1 ∈ s.1) (hb : d.2 ∈ s.1)
    (different : d.1.1 ≠ d.2.1) (extend : ExtendsProjected (s,d)) :
    Model (project (s,d) (read (s,d))) ↔ Model s := by
  constructor
  · rintro ⟨pick,rows,edges⟩
    have live (v : Vertex) (hv : v ∈ outside s d) : pick v.1 ∈ liveRows s v := by
      have self := ((project_pair hv hv _ _).mp (edges v hv v hv)).1
      exact live_exact.mpr ⟨rows v hv,(allowed_exact ..).mpr ⟨self,self⟩⟩
    obtain ⟨j,hj,work⟩ := extend pick live edges
    obtain ⟨jA,jB,between⟩ := joints_spec.mp hj
    let total (id : Nat) := if id = d.1.1 then j.1 else if id = d.2.1 then j.2 else pick id
    have location (v : Vertex) (hv : v ∈ s.1) : v = d.1 ∨ v = d.2 ∨ v ∈ outside s d := by
      by_cases a : v.1 = d.1.1
      · exact Or.inl (unique _ hv _ ha a)
      by_cases b : v.1 = d.2.1
      · exact Or.inr (Or.inl (unique _ hv _ hb b))
      exact Or.inr (Or.inr (outside_spec.mpr ⟨hv,a,b⟩))
    have atA : total d.1.1 = j.1 := by simp [total]
    have atB : total d.2.1 = j.2 := by simp [total,Ne.symm different]
    have atOut (v : Vertex) (hv : v ∈ outside s d) : total v.1 = pick v.1 := by
      have tests := outside_spec.mp hv
      simp [total,tests.2.1,tests.2.2]
    have crossA (v : Vertex) (hv : v ∈ outside s d) := (Bool.and_eq_true_iff.mp (work v hv)).1
    have crossB (v : Vertex) (hv : v ∈ outside s d) := (Bool.and_eq_true_iff.mp (work v hv)).2
    refine ⟨total,?_,?_⟩
    · intro v hv
      rcases location v hv with rfl | rfl | ext
      · simpa only [atA] using (live_exact.mp jA).1
      · simpa only [atB] using (live_exact.mp jB).1
      · rw [atOut v ext]; exact rows v ext
    · intro u hu v hv
      rcases location u hu with rfl | rfl | uExt <;> rcases location v hv with rfl | rfl | vExt
      · simpa only [atA] using ((allowed_exact ..).mp (live_exact.mp jA).2).1
      · simpa only [atA,atB] using ((allowed_exact ..).mp between).1
      · simpa only [atA,atOut v vExt] using ((allowed_exact ..).mp (crossA v vExt)).1
      · simpa only [atA,atB] using ((allowed_exact ..).mp between).2
      · simpa only [atB] using ((allowed_exact ..).mp (live_exact.mp jB).2).1
      · simpa only [atB,atOut v vExt] using ((allowed_exact ..).mp (crossB v vExt)).1
      · simpa only [atA,atOut u uExt] using ((allowed_exact ..).mp (crossA u uExt)).2
      · simpa only [atB,atOut u uExt] using ((allowed_exact ..).mp (crossB u uExt)).2
      · simpa only [atOut u uExt,atOut v vExt] using ((project_pair uExt vExt _ _).mp (edges u uExt v vExt)).1
  · intro old
    obtain ⟨pick,rows,edges⟩ := model_view.mp old
    let j := (pick d.1.1,pick d.2.1)
    have used : j ∈ joints s d := joints_spec.mpr ⟨rows _ ha,rows _ hb,edges _ ha _ hb⟩
    have live (v : Vertex) (hv : v ∈ outside s d) := rows v (outside_spec.mp hv).1
    have outsidePairs (u : Vertex) (hu : u ∈ outside s d) (v : Vertex) (hv : v ∈ outside s d) :=
      edges u (outside_spec.mp hu).1 v (outside_spec.mp hv).1
    refine ⟨pick,fun v hv => (live_exact.mp (live v hv)).1,
      (exterior_exact_of extend live outsidePairs).mpr ⟨j,used,?_⟩⟩
    intro v hv
    exact Bool.and_eq_true_iff.mpr ⟨edges _ ha _ (outside_spec.mp hv).1,edges _ hb _ (outside_spec.mp hv).1⟩

theorem project_exact {s : Board} {d : Duo} (unique : Unique s) (ha : d.1 ∈ s.1) (hb : d.2 ∈ s.1)
    (different : d.1.1 ≠ d.2.1) (nonempty : joints s d ≠ []) (pass : witnessed (s,d) (read (s,d)) = true) :
    Model (project (s,d) (read (s,d))) ↔ Model s :=
  project_exact_of unique ha hb different (projected_witness nonempty pass)

private theorem empty_joints {s : Board} {d : Duo} (ha : d.1 ∈ s.1) (hb : d.2 ∈ s.1)
    (nil : joints s d = []) : ¬ Model s := by
  intro m
  obtain ⟨pick,rows,edges⟩ := model_view.mp m
  have found : (pick d.1.1,pick d.2.1) ∈ joints s d := joints_spec.mpr
    ⟨rows _ ha,rows _ hb,edges _ ha _ hb⟩
  simp [nil] at found

private theorem dead_end {s : Board} {d : Duo} (ha : d.1 ∈ s.1) : ¬ Model (deadEnd (s,d)) := by
  rintro ⟨pick,_,edges⟩
  have seen : d.1 ∈ (deadEnd (s,d)).1 := List.mem_filter.mpr ⟨ha,by simp⟩
  exact List.not_mem_nil (edges _ seen _ seen)

theorem gate_spec {s out : Board} {d : Duo} (ha : d.1 ∈ s.1) (hb : d.2 ∈ s.1)
    (hit : gate (s,d) = some out) :
    out.1.Sublist s.1 ∧ out.2.Sublist s.2 ∧ out.1.length < s.1.length ∧
      (Unique s → Unique out ∧ (Model out ↔ Model s)) := by
  unfold gate at hit
  split at hit
  · contradiction
  · rename_i distinct
    have different : d.1.1 ≠ d.2.1 := fun h => distinct (beq_iff_eq.mpr h)
    unfold fire at hit
    split at hit
    · rename_i noJoint
      obtain rfl := Option.some.inj hit
      refine ⟨List.filter_sublist,List.nil_sublist _,?_,fun old => ⟨?_,?_⟩⟩
      · apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨d.2,hb,by simp [Ne.symm different]⟩
      · exact fun u hu v hv => old u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1
      · exact iff_of_false (dead_end ha) (empty_joints ha hb (List.isEmpty_iff.mp noJoint))
    · rename_i notEmpty
      split at hit
      · rename_i pass
        obtain rfl := Option.some.inj hit
        refine ⟨List.filter_sublist,List.filter_sublist,?_,fun old => ⟨?_,?_⟩⟩
        · apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨d.1,ha,by simp⟩
        · exact fun u hu v hv => old u (outside_spec.mp hu).1 v (outside_spec.mp hv).1
        · exact project_exact old ha hb different (fun nil => notEmpty (List.isEmpty_iff.mpr nil)) pass
      · contradiction

def scan (s : Board) : Option Board :=
  s.1.findSome? fun a => s.1.findSome? fun b => gate (s,(a,b))

def step (s : Board) : Option Board :=
  (PairCompatibility.Helly.step s).orElse fun _ => scan s

private theorem scan_spec {s out : Board} (hit : scan s = some out) :
    out.1.Sublist s.1 ∧ out.2.Sublist s.2 ∧ out.1.length < s.1.length ∧
      (Unique s → Unique out ∧ (Model out ↔ Model s)) := by
  obtain ⟨a,ha,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨b,hb,move⟩ := List.exists_of_findSome?_eq_some found
  exact gate_spec ha hb move

private theorem step_case {s out : Board} (hit : step s = some out) :
    PairCompatibility.Helly.step s = some out ∨ scan s = some out := by
  cases h : PairCompatibility.Helly.step s with
  | none => exact Or.inr (by simpa only [step,h,Option.orElse_none] using hit)
  | some found => exact Or.inl (by simpa only [step,h,Option.orElse_some] using hit)

theorem step_exact {s out : Board} (unique : Unique s) (hit : step s = some out) :
    Unique out ∧ (Model out ↔ Model s) :=
  (step_case hit).elim (PairCompatibility.Helly.step_exact unique) (fun h => (scan_spec h).2.2.2 unique)

theorem step_sublist {s out : Board} (hit : step s = some out) :
    out.1.Sublist s.1 ∧ out.2.Sublist s.2 :=
  (step_case hit).elim PairCompatibility.Helly.step_sublist (fun h => ⟨(scan_spec h).1,(scan_spec h).2.1⟩)

theorem step_decreases {s out : Board} (hit : step s = some out) : out.1.length < s.1.length :=
  (step_case hit).elim PairCompatibility.Helly.step_decreases (fun h => (scan_spec h).2.2.1)

def close := PairCompatibility.closeWith step

theorem close_exact {s : Board} (unique : Unique s) : Model (close s) ↔ Model s :=
  (PairCompatibility.closeWith_exact step_exact unique).2

theorem close_fixed (s : Board) : step (close s) = none :=
  PairCompatibility.closeWith_fixed step_decreases s

def fromBoard (s : Board) : Option Bool :=
  (inspect (close s)).orElse fun _ => PairCompatibility.Helly.fromBoard s

theorem fromBoard_exact {s : Board} {b : Bool} (unique : Unique s) (hit : fromBoard s = some b) :
    b = true ↔ Model s := by
  cases h : inspect (close s) with
  | none =>
    exact PairCompatibility.Helly.from_board_exact unique (by simpa only [fromBoard,h,Option.orElse_none] using hit)
  | some answer =>
    have eq : answer = b := by simpa only [fromBoard,h,Option.orElse_some,Option.some.injEq] using hit
    exact eq ▸ ((PairCompatibility.inspect_exact h).trans (close_exact unique))

def decideDomains (o : Oracle) (ds : Domains) : Option Bool :=
  if checkPins o [] then fromBoard (prepare o ds) else some false

theorem decide_domains_exact {o : Oracle} {ds : Domains} {b : Bool}
    (hit : decideDomains o ds = some b) : b = true ↔ Feasible o ds := by
  unfold decideDomains at hit
  split at hit
  · rename_i live
    exact (fromBoard_exact (PairCompatibility.prepare_unique o ds) hit).trans (PairCompatibility.prepare_exact live ds)
  · rename_i blocked
    have old : PairCompatibility.decideDomains o ds = some b := by
      simpa only [PairCompatibility.decideDomains,ite_eq_right blocked] using hit
    exact PairCompatibility.decide_domains_exact old

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoicePairProjection
