import ResidualPhaseRelativeBorderSearch

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Search

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (outsideRows)

private theorem reduced_form {f out : CNF Nat} {q : Region} (hit : Minimum.reduce f q = some out) :
    ∃ g, WidthTwo q.1 g ∧ out = outsideRows f q.2 ++ g := by
  obtain ⟨g,found,paid⟩ := Option.bind_eq_some_iff.mp hit
  unfold Minimum.cap at paid
  split at paid
  · exact ⟨g,(Minimum.minimum_sound found).2.1,(Option.some.inj paid).symm⟩
  · contradiction

theorem reduced_rows {f out : CNF Nat} {q : Region} (hit : Minimum.reduce f q = some out) :
    ∀ r ∈ out, r ∈ f ∨ r.length ≤ 2 := by
  obtain ⟨g,width,rfl⟩ := reduced_form hit
  intro r hr
  exact (List.mem_append.mp hr).imp (fun first => (TwoTerminal.mem_outside.mp first).1)
    (fun fresh => (width r fresh).1)

theorem reduced_vars {f out : CNF Nat} {q : Region} (listed : q ∈ regions f)
    (hit : Minimum.reduce f q = some out) : ∀ v ∈ out.distinctVars, v ∈ f.distinctVars ∧ v ∉ q.2 := by
  obtain ⟨g,width,rfl⟩ := reduced_form hit
  have region := region_spec listed
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  rcases List.mem_append.mp hr with old | fresh
  · obtain ⟨original,absent⟩ := TwoTerminal.mem_outside.mp old
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,original,b,hl⟩),absent (v,b) hl⟩
  · have onBorder := (width r fresh).2 (v,b) hl
    exact ⟨region.2.1 v onBorder,region.1.2.1 v onBorder⟩

theorem reduced_descent {f out : CNF Nat} {q : Region} (listed : q ∈ regions f)
    (hit : Minimum.reduce f q = some out) : out.numVars < f.numVars := by
  have region := region_spec listed
  obtain ⟨seed,interior⟩ := List.exists_mem_of_ne_nil q.2 region.2.2.2
  have sub : out.distinctVars.toFinset ⊆ f.distinctVars.toFinset := fun _ hv =>
    List.mem_toFinset.mpr ((reduced_vars listed hit _ (List.mem_toFinset.mp hv)).1)
  have live : seed ∈ f.distinctVars.toFinset := List.mem_toFinset.mpr (region.2.2.1 interior)
  have absent : seed ∉ out.distinctVars.toFinset := fun h =>
    (reduced_vars listed hit _ (List.mem_toFinset.mp h)).2 interior
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => absent (eq.symm ▸ live)⟩)
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using strict

def offers (f : CNF Nat) : List (Option (CNF Nat)) := (regions f).map (Minimum.reduce f)

theorem offers_count (f : CNF Nat) : (offers f).length ≤ f.numVars ^ 4 := by
  rw [offers,List.length_map]
  exact regions_count f

def detectThree (f : CNF Nat) : Option (CNF Nat) := ((offers f).find? Option.isSome).join

theorem detectThree_spec {f out : CNF Nat} (hit : detectThree f = some out) :
    ∃ q ∈ regions f, Minimum.reduce f q = some out := by
  unfold detectThree at hit
  cases h : (offers f).find? Option.isSome with
  | none => simp [h] at hit
  | some a =>
    have entry : a ∈ offers f := List.mem_of_find?_eq_some h
    have eq : a = some out := by simpa [h] using hit
    exact List.mem_map.mp (eq ▸ entry)

theorem detectThree_complete {f out : CNF Nat} {q : Region}
    (listed : q ∈ regions f) (hit : Minimum.reduce f q = some out) : (detectThree f).isSome = true := by
  unfold detectThree
  cases h : (offers f).find? Option.isSome with
  | none =>
    have used : some out ∈ offers f := hit ▸ List.mem_map_of_mem (f := Minimum.reduce f) listed
    exact ((List.find?_eq_none.mp h) _ used rfl).elim
  | some a => simpa only [Option.join_some] using List.find?_some (p := Option.isSome) h

theorem detectThree_none_iff (f : CNF Nat) : detectThree f = none ↔ ∀ q ∈ regions f, Minimum.reduce f q = none := by
  constructor
  · intro no q listed
    cases hit : Minimum.reduce f q with
    | none => rfl
    | some g => have yes := detectThree_complete listed hit; simp [no] at yes
  · intro no
    cases hit : detectThree f with
    | none => rfl
    | some g =>
      obtain ⟨q,listed,eq⟩ := detectThree_spec hit
      rw [no q listed] at eq
      contradiction

def detect (f : CNF Nat) : Option (CNF Nat) := (HullRegion.detect f).orElse (fun _ => detectThree f)

theorem detect_none_iff (f : CNF Nat) : detect f = none ↔
    HullRegion.detect f = none ∧ ∀ q ∈ regions f, Minimum.reduce f q = none := by
  cases h : HullRegion.detect f <;> simp [detect,h,detectThree_none_iff]

theorem detect_invariants {f out : CNF Nat} (hit : detect f = some out) :
    (out.Satisfiable ↔ f.Satisfiable) ∧ Minimum.bits out ≤ Minimum.bits f ∧
    out.distinctVars ⊆ f.distinctVars ∧ (∀ r ∈ out, r ∈ f ∨ r.length ≤ 2) ∧ out.numVars < f.numVars := by
  cases old : HullRegion.detect f with
  | some g =>
    have eq : g = out := Option.some.inj (by simpa [detect,old] using hit)
    subst out
    obtain ⟨q,_,attempt⟩ := HullRegion.detect_spec old
    exact ⟨HullRegion.attempt_sat attempt,HullRegion.attempt_bits attempt,
      fun v hv => (HullRegion.attempt_vars attempt v hv).1,HullRegion.attempt_rows attempt,
      HullRegion.attempt_descent attempt⟩
  | none =>
    have answer : detectThree f = some out := by simpa [detect,old] using hit
    obtain ⟨q,listed,reduced⟩ := detectThree_spec answer
    have exactAt := Minimum.reduce_exact (region_spec listed).1 reduced
    refine ⟨?_,(exactAt (fun _ => false)).2,fun v hv => (reduced_vars listed reduced v hv).1,
      reduced_rows reduced,reduced_descent listed reduced⟩
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨b,_,yes⟩ := (exactAt a).1.mp model
      exact ⟨b,yes⟩
    · rintro ⟨a,yes⟩
      exact ⟨a,(exactAt a).1.mpr ⟨a,fun _ _ => rfl,yes⟩⟩

def step (f : CNF Nat) : CNF Nat := (detect f).getD f

theorem step_invariants (f : CNF Nat) :
    ((step f).Satisfiable ↔ f.Satisfiable) ∧ Minimum.bits (step f) ≤ Minimum.bits f ∧
    (step f).distinctVars ⊆ f.distinctVars ∧ ((∀ r ∈ f, r.length ≤ 3) → ∀ r ∈ step f, r.length ≤ 3) := by
  cases h : detect f with
  | none =>
    simp only [step,h,Option.getD_none]
    exact ⟨trivial,le_rfl,fun _ used => used,id⟩
  | some out =>
    obtain ⟨sat,bits,vars,rows,_⟩ := detect_invariants h
    simp only [step,h,Option.getD_some]
    exact ⟨sat,bits,vars,fun wide r hr => (rows r hr).elim (wide r) (fun b => b.trans (by decide))⟩

theorem step_descends {f out : CNF Nat} (hit : detect f = some out) : (step f).numVars < f.numVars := by
  simpa only [step,hit,Option.getD_some] using (detect_invariants hit).2.2.2.2

def run (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

private theorem loop_invariants (k : Nat) (f : CNF Nat) :
    ((step^[k] f).Satisfiable ↔ f.Satisfiable) ∧ Minimum.bits (step^[k] f) ≤ Minimum.bits f ∧
    (step^[k] f).distinctVars ⊆ f.distinctVars ∧ ((∀ r ∈ f, r.length ≤ 3) → ∀ r ∈ step^[k] f, r.length ≤ 3) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,le_rfl,fun _ hr => hr,id⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨sat,bits,sub,width⟩ := ih (step f)
    obtain ⟨one,small,vars,keep⟩ := step_invariants f
    exact ⟨sat.trans one,bits.trans small,fun _ h => vars (sub h),fun w => width (keep w)⟩

theorem run_invariants (f : CNF Nat) :
    ((run f).Satisfiable ↔ f.Satisfiable) ∧ Minimum.bits (run f) ≤ Minimum.bits f ∧
    (run f).distinctVars ⊆ f.distinctVars ∧ ((∀ r ∈ f, r.length ≤ 3) → ∀ r ∈ run f, r.length ≤ 3) :=
  loop_invariants _ _

private theorem stable_iterate {f : CNF Nat} (stable : detect f = none) (k : Nat) : step^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,step,stable,Option.getD_none] using ih

private theorem fixed_of_fuel (k : Nat) (f : CNF Nat) (enough : f.numVars ≤ k) : detect (step^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases hit : detect f with
    | none => exact hit
    | some out => have smaller := step_descends hit; omega
  | succ k ih =>
    cases hit : detect f with
    | none => rw [stable_iterate hit,hit]
    | some out =>
      have smaller := step_descends hit
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem run_fixed (f : CNF Nat) : detect (run f) = none := fixed_of_fuel _ _ (by rw [CNF.length_distinctVars])

theorem run_scanned (f : CNF Nat) : HullRegion.detect (run f) = none ∧
    ∀ q ∈ regions (run f), Minimum.reduce (run f) q = none := (detect_none_iff _).mp (run_fixed f)

set_option maxHeartbeats 750000 in
theorem fixed_summary_cost (f : CNF Nat) {q : Region} (listed : q ∈ regions (run f)) {g : CNF Nat}
    (ready : Ready (phaseAnswers (run f) q)) (width : WidthTwo q.1 g)
    (rep : Represents q.1 (phaseAnswers (run f) q) g) :
    Minimum.bits (TwoTerminal.localRows (run f) q.2) < Minimum.bits g := by
  apply Nat.lt_of_not_ge
  intro affordable
  have found := (Minimum.reduce_iff (f := run f) (q := q)).mpr ⟨ready,g,width,rep,affordable⟩
  rw [(run_scanned f).2 q listed] at found
  contradiction

def solve (f : CNF Nat) : Option Bool := HullSplit.solve (run f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := (HullSplit.solve_exact hit).trans (run_invariants f).1

end CanonicalResidual.ProjectionWidth.RelativeBorder.Search
