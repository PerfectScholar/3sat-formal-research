import ResidualAffineBoundarySyndromeGuardPathChoiceEndpointCover

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceCoherent

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open CompatibilityClosure (Domains Feasible)
open PairCompatibility (Board Vertex Endpoint Unique Model allowed allowed_exact liveRows live_exact prepare inspect)
open ChoicePairProjection (Task Duo Frame ExtendsProjected outside outside_spec joints boundary
  family supports support_of_boundary project_exact_of)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins

set_option maxHeartbeats 1550000
set_option maxRecDepth 4550

def certified (cap : Nat) (s : Board) (table : List Mask) (pool : List Endpoint) : Bool :=
  decide (table.length ≤ cap) && !hunt s cap table pool

theorem certified_exact {cap : Nat} {s : Board} {table : List Mask} {pool : List Endpoint} :
    certified cap s table pool = true ↔ table.length ≤ cap ∧ ¬ Obstruction s table pool := by
  constructor
  · intro h
    obtain ⟨short,clear⟩ := Bool.and_eq_true_iff.mp h
    have enough := of_decide_eq_true short
    refine ⟨enough,fun bad => ?_⟩
    simp [(hunt_exact enough).mpr bad] at clear
  · rintro ⟨short,no⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true short,?_⟩
    cases h : hunt s cap table pool
    · rfl
    · exact (no (hunt_sound cap h)).elim

def useFour (cap : Nat) (t : Task) : Bool :=
  decide (4 ≤ cap ∧ t.2.1.2.length ≤ 3 ∧ t.2.2.2.length ≤ 3)

def checked (cap : Nat) (t : Task) (f : Frame) (out : Board) : Bool :=
  let pool := family t.1 f.2.2
  let table := masks t pool f.2.1
  if useFour cap t then !hunt out 4 table pool else certified cap out table pool

theorem joints_count (s : Board) (d : Duo) :
    (joints s d).length ≤ d.1.2.length * d.2.2.length := by
  have first : (liveRows s d.1).length ≤ d.1.2.length := List.length_filter_le ..
  have second : (liveRows s d.2).length ≤ d.2.2.length := List.length_filter_le ..
  unfold joints
  have per (p : Clause Nat) : (ChoicePairProjection.joinsWith s d p (liveRows s d.2)).length ≤ d.2.2.length := by
    simpa only [ChoicePairProjection.joinsWith,List.length_map] using (List.length_filter_le ..).trans second
  exact (List.length_flatMap_le (fun p _ => per p)).trans (by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right d.2.2.length first)

theorem nine_masks (t : Task) (a : t.2.1.2.length ≤ 3) (b : t.2.2.2.length ≤ 3) :
    (masks t (family t.1 (ChoicePairProjection.read t).2.2) (ChoicePairProjection.read t).2.1).length ≤ 9 :=
  (masks_count ..).trans ((joints_count ..).trans (Nat.mul_le_mul a b))

theorem ternary_check_agrees {t : Task} {out : Board}
    (a : t.2.1.2.length ≤ 3) (b : t.2.2.2.length ≤ 3) :
    checked 9 t (ChoicePairProjection.read t) out =
      certified 9 out (masks t (family t.1 (ChoicePairProjection.read t).2.2) (joints t.1 t.2))
        (family t.1 (ChoicePairProjection.read t).2.2) := by
  have use : useFour 9 t = true := decide_eq_true ⟨by decide,a,b⟩
  let pool := family t.1 (ChoicePairProjection.read t).2.2
  let table := masks t pool (joints t.1 t.2)
  have exactFour : hunt out 4 table pool = true ↔ Obstruction out table pool :=
    ChoiceEndpointCover.hunt_four_exact a b
  have exactNine : hunt out 9 table pool = true ↔ Obstruction out table pool :=
    hunt_exact (nine_masks t a b)
  have same : hunt out 4 table pool = hunt out 9 table pool :=
    Bool.eq_iff_iff.mpr (exactFour.trans exactNine.symm)
  change checked 9 t (ChoicePairProjection.read t) out = certified 9 out table pool
  have small : decide (table.length ≤ 9) = true := decide_eq_true (nine_masks t a b)
  simp only [checked,use,ite_true,certified]
  change (!hunt out 4 table pool) = (decide (table.length ≤ 9) && !hunt out 9 table pool)
  rw [same,small,Bool.true_and]

theorem no_obstruction_extends {t : Task}
    (cleared : ¬ Obstruction (ChoicePairProjection.project t (ChoicePairProjection.read t))
      (masks t (family t.1 (ChoicePairProjection.read t).2.2) (joints t.1 t.2))
      (family t.1 (ChoicePairProjection.read t).2.2)) : ExtendsProjected t := by
  intro pick live edges
  let near := boundary t.1 t.2 (outside t.1 t.2)
  let selected := near.map fun v => (v.1,pick v.1)
  let pool := family t.1 near
  let table := masks t pool (joints t.1 t.2)
  let out := ChoicePairProjection.project t (ChoicePairProjection.read t)
  have subset : selected ⊆ pool := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    have yes := live v (List.mem_filter.mp hv).1
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem (live_exact.mp yes).1⟩,
      (live_exact.mp yes).2⟩
  have pairwise : coherent out selected := by
    intro e he g hg
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
    have left := (List.mem_filter.mp hu).1
    have right := (List.mem_filter.mp hv).1
    refine coexist_exact.mpr ⟨?_,(allowed_exact ..).mpr ⟨edges u left v right,edges v right u left⟩⟩
    by_cases same : u.1 = v.1
    · exact Or.inr (congrArg pick same)
    · exact Or.inl same
  have witness : ∃ j ∈ joints t.1 t.2, ∀ e ∈ selected, supports t j e = true := by
    by_contra no
    apply cleared
    refine ⟨selected,subset,pairwise,?_⟩
    intro m hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hm)
    by_contra covered
    apply no
    refine ⟨j,hj,fun e he => ?_⟩
    have inMask : e ∈ mask t pool j := by
      by_contra missing
      exact covered ⟨e,he,missing⟩
    exact (List.mem_filter.mp inMask).2
  obtain ⟨j,hj,keeps⟩ := witness
  exact ⟨j,hj,support_of_boundary live hj (fun v hv => keeps _ (List.mem_map_of_mem hv))⟩

theorem checked_extends {cap : Nat} {t : Task}
    (yes : checked cap t (ChoicePairProjection.read t)
      (ChoicePairProjection.project t (ChoicePairProjection.read t)) = true) : ExtendsProjected t := by
  apply no_obstruction_extends
  by_cases early : useFour cap t = true
  · obtain ⟨_,a,b⟩ := of_decide_eq_true early
    let f := ChoicePairProjection.read t
    let pool := family t.1 f.2.2
    let patterns := masks t pool f.2.1
    let out := ChoicePairProjection.project t f
    have search : (!hunt out 4 patterns pool) = true := by
      simpa only [checked,early,ite_true] using yes
    intro found
    have hit : hunt out 4 patterns pool = true := (ChoiceEndpointCover.hunt_four_exact a b).mpr found
    simp [hit] at search
  · let f := ChoicePairProjection.read t
    have legacy : certified cap (ChoicePairProjection.project t f)
        (masks t (family t.1 f.2.2) f.2.1) (family t.1 f.2.2) = true := by
      simpa only [checked,ite_eq_right early] using yes
    exact (certified_exact.mp legacy).2

def gate (cap : Nat) (t : Task) : Option Board :=
  if t.2.1.1 == t.2.2.1 then none else
    let f := ChoicePairProjection.read t
    let out := ChoicePairProjection.project t f
    if checked cap t f out then some out else none

theorem gate_spec {cap : Nat} {s out : Board} {d : Duo} (ha : d.1 ∈ s.1) (hb : d.2 ∈ s.1)
    (hit : gate cap (s,d) = some out) :
    out.1.Sublist s.1 ∧ out.2.Sublist s.2 ∧ out.1.length < s.1.length ∧
      (Unique s → Unique out ∧ (Model out ↔ Model s)) := by
  unfold gate at hit
  split at hit
  · contradiction
  · rename_i keys
    have mismatch : d.1.1 ≠ d.2.1 := fun same => keys (beq_iff_eq.mpr same)
    dsimp at hit
    split at hit
    · rename_i passed
      obtain rfl := Option.some.inj hit
      refine ⟨List.filter_sublist,List.filter_sublist,?_,fun old => ⟨?_,?_⟩⟩
      · apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨d.1,ha,by simp⟩
      · exact fun u hu v hv => old u (outside_spec.mp hu).1 v (outside_spec.mp hv).1
      · exact project_exact_of old ha hb mismatch (checked_extends passed)
    · contradiction

def scan (cap : Nat) (s : Board) : Option Board :=
  s.1.findSome? fun a => s.1.findSome? fun b => gate cap (s,(a,b))

def step (cap : Nat) (s : Board) : Option Board :=
  (ChoicePairProjection.step s).orElse fun _ => scan cap s

private theorem scan_spec {cap : Nat} {s out : Board} (hit : scan cap s = some out) :
    out.1.Sublist s.1 ∧ out.2.Sublist s.2 ∧ out.1.length < s.1.length ∧
      (Unique s → Unique out ∧ (Model out ↔ Model s)) := by
  obtain ⟨a,ha,first⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨b,hb,second⟩ := List.exists_of_findSome?_eq_some first
  exact gate_spec ha hb second

private theorem step_case {cap : Nat} {s out : Board} (hit : step cap s = some out) :
    ChoicePairProjection.step s = some out ∨ scan cap s = some out := by
  cases h : ChoicePairProjection.step s with
  | none => exact Or.inr (by simpa only [step,h,Option.orElse_none] using hit)
  | some found => exact Or.inl (by simpa only [step,h,Option.orElse_some] using hit)

theorem step_exact {cap : Nat} {s out : Board} (unique : Unique s) (hit : step cap s = some out) :
    Unique out ∧ (Model out ↔ Model s) :=
  (step_case hit).elim (ChoicePairProjection.step_exact unique) (fun h => (scan_spec h).2.2.2 unique)

theorem step_sublist {cap : Nat} {s out : Board} (hit : step cap s = some out) :
    out.1.Sublist s.1 ∧ out.2.Sublist s.2 :=
  (step_case hit).elim ChoicePairProjection.step_sublist (fun h => ⟨(scan_spec h).1,(scan_spec h).2.1⟩)

theorem step_decreases {cap : Nat} {s out : Board} (hit : step cap s = some out) :
    out.1.length < s.1.length :=
  (step_case hit).elim ChoicePairProjection.step_decreases (fun h => (scan_spec h).2.2.1)

def close (cap : Nat) := PairCompatibility.closeWith (step cap)

theorem close_exact {cap : Nat} {s : Board} (unique : Unique s) : Model (close cap s) ↔ Model s :=
  (PairCompatibility.closeWith_exact step_exact unique).2

theorem close_fixed (cap : Nat) (s : Board) : step cap (close cap s) = none :=
  PairCompatibility.closeWith_fixed step_decreases s

private theorem tick_width (cap n : Nat) (p : PairCompatibility.Loop) :
    ((PairCompatibility.tickWith (step cap))^[n] p).2.1.Sublist p.2.1 := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (PairCompatibility.tickWith_sublist step_sublist _).1.trans ih

theorem close_width {cap : Nat} {s : Board} {limit : Nat} (bounded : ∀ v ∈ s.1, v.2.length ≤ limit) :
    ∀ v ∈ (close cap s).1, v.2.length ≤ limit :=
  fun v hv => bounded v ((tick_width cap (s.1.length + 1) (false,s)).subset hv)

theorem prepared_width {o : Oracle} {f : CNF Nat} {limit : Nat} (bounded : ∀ r ∈ f,r.length ≤ limit) :
    ∀ v ∈ (prepare o (ChoiceFusion.singletonMenus f)).1,v.2.length ≤ limit := by
  intro v hv
  have forms : v ∈ PairCompatibility.vertices (ChoiceFusion.singletonMenus f) := hv
  obtain ⟨⟨menu,i⟩,atMenu,rfl⟩ := List.mem_map.mp forms
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx atMenu)
  simpa only [Prod.swap,List.length_map] using bounded r hr

theorem nine_masks_after_raw_reductions {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    let o := build (OneMiddle.binaryPart f)
    let g := ChoiceDominance.close o (OneMiddle.widePart f)
    let s := close 9 (prepare o (ChoiceFusion.singletonMenus g))
    ∀ a ∈ s.1,∀ b ∈ s.1,
      (masks (s,(a,b)) (family s (ChoicePairProjection.read (s,(a,b))).2.2)
        (ChoicePairProjection.read (s,(a,b))).2.1).length ≤ 9 := by
  dsimp only
  have sliced : ∀ r ∈ OneMiddle.widePart f,r.length ≤ 3 := fun r hr => width r (List.mem_filter.mp hr).1
  intro a ha b hb
  let oracle := build (OneMiddle.binaryPart f)
  have bound := close_width (cap := 9)
    (prepared_width (o := oracle) (ChoiceDominance.close_width (o := oracle) sliced))
  exact nine_masks _ (bound a ha) (bound b hb)

theorem four_during_raw_reductions {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (n : Nat) :
    let o := build (OneMiddle.binaryPart f)
    let g := ChoiceDominance.close o (OneMiddle.widePart f)
    let s := ((PairCompatibility.tickWith (step 9))^[n] (false,prepare o (ChoiceFusion.singletonMenus g))).2
    ∀ a ∈ s.1,∀ b ∈ s.1,useFour 9 (s,(a,b)) = true := by
  dsimp only
  let o := build (OneMiddle.binaryPart f)
  let g := ChoiceDominance.close o (OneMiddle.widePart f)
  let initial := prepare o (ChoiceFusion.singletonMenus g)
  have small : ∀ r ∈ g,r.length ≤ 3 := ChoiceDominance.close_width (o := o)
    (fun r hr => width r (List.mem_filter.mp hr).1)
  have bound := prepared_width (o := o) small
  have keeps := (tick_width 9 n (false,initial)).subset
  intro a ha b hb
  exact decide_eq_true ⟨by decide,bound a (keeps ha),bound b (keeps hb)⟩

def fromBoard (cap : Nat) (s : Board) : Option Bool := inspect (close cap s)

theorem from_board_exact {cap : Nat} {s : Board} {b : Bool} (unique : Unique s)
    (hit : fromBoard cap s = some b) : b = true ↔ Model s :=
  (PairCompatibility.inspect_exact hit).trans (close_exact unique)

def decideDomains (cap : Nat) (o : Oracle) (ds : Domains) : Option Bool :=
  if checkPins o [] then fromBoard cap (prepare o ds) else some false

theorem decide_domains_exact {cap : Nat} {o : Oracle} {ds : Domains} {b : Bool}
    (hit : decideDomains cap o ds = some b) : b = true ↔ Feasible o ds := by
  unfold decideDomains at hit
  split at hit
  · rename_i live
    exact (from_board_exact (PairCompatibility.prepare_unique o ds) hit).trans (PairCompatibility.prepare_exact live ds)
  · rename_i dead
    have old : PairCompatibility.decideDomains o ds = some b := by
      simpa only [PairCompatibility.decideDomains,ite_eq_right dead] using hit
    exact PairCompatibility.decide_domains_exact old

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceCoherent
