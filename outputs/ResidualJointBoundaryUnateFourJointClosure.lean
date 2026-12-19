import ResidualJointBoundaryUnateFourPairSource

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure

open Cslib.Logic.PL Cslib.Complexity
open IncidenceSaturated.Relative.Rounds (normalize normalize_eval normalize_scope normalize_width)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff)
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
  (earlyResidual early_residual_correct early_residual_width)
open BooleanWitnessAlgebra.Conditional.Syndrome.WideGrid (opening)

set_option maxHeartbeats 1600000
set_option maxRecDepth 15500

def next (f : CNF Nat) : Option (CNF Nat) :=
  (IncidenceSaturated.Relative.reduce f).orElse (fun _ => preferBatch f)

theorem next_cases {f g : CNF Nat} (hit : next f = some g) :
    IncidenceSaturated.Relative.reduce f = some g ∨ preferBatch f = some g := by
  cases h : IncidenceSaturated.Relative.reduce f with
  | none => exact Or.inr (by simpa [next,h] using hit)
  | some r => exact Or.inl (by simpa [next,h] using hit)

theorem next_none {f : CNF Nat} :
    next f = none ↔ IncidenceSaturated.Relative.reduce f = none ∧ ∀ ps,¬ Admissible f ps := by
  cases r : IncidenceSaturated.Relative.reduce f with
  | none =>
    constructor
    · intro h
      refine ⟨rfl,?_⟩
      intro ps okay
      have yes := (prefer_detects_batch f).mpr ⟨ps,okay⟩
      have no : preferBatch f = none := by simpa [next,r] using h
      simp [no] at yes
    · rintro ⟨_,no⟩
      cases p : preferBatch f with
      | none => simp [next,r,p]
      | some g =>
        obtain ⟨ps,okay⟩ := (prefer_detects_batch f).mp (by simp [p])
        exact (no ps okay).elim
  | some g => simp [next,r]

theorem next_sat {f g : CNF Nat} (hit : next f = some g) : g.Satisfiable ↔ f.Satisfiable :=
  (next_cases hit).elim IncidenceSaturated.Relative.reduce_sat prefer_sat

theorem next_width {f g : CNF Nat} (hit : next f = some g) (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ g,r.length ≤ 3 := by
  rcases next_cases hit with old | new
  · exact IncidenceSaturated.Relative.reduce_width old width
  · exact prefer_width new width

theorem next_progress {f g : CNF Nat} (hit : next f = some g) :
    g.distinctVars.length + 1 ≤ f.distinctVars.length := by
  rcases next_cases hit with old | new
  · have bound := IncidenceSaturated.Relative.Rounds.reduce_progress old
    omega
  · simpa only [CNF.length_distinctVars,CNF.numVars] using prefer_progress new

private theorem group_pass_support {f g : CNF Nat} (hit : PrivateSplits.reduce f = some g) :
    g.vars ⊆ selectorName f :: f.vars := by
  let all := isolated (catalog f)
  change all.findSome? (attempt (f,all)) = some g at hit
  obtain ⟨_,p,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  let sub := ((around_sublist all p).trans (isolated_sublist (catalog f))).subset
  exact splice_support (fun x hx => gather_verified f _ x (sub hx)) found

theorem preferred_scope {f g : CNF Nat} (hit : preferBatch f = some g) :
    g.vars ⊆ selectorName f :: f.vars := by
  cases h : PrivateSplits.reduce f with
  | none =>
    have pair : PairScan.reduce f = some g := by simpa [preferBatch,h] using hit
    obtain ⟨_,_,_,_,_,_,known,done⟩ := reduce_spec pair
    exact splice_support known done
  | some r => exact group_pass_support (h.trans (by simpa [preferBatch,h] using hit))

theorem next_scope {f g : CNF Nat} (hit : next f = some g) :
    g.vars ⊆ selectorName f :: f.vars := by
  rcases next_cases hit with old | new
  · exact fun _ used => List.mem_cons_of_mem _ (IncidenceSaturated.Relative.Rounds.reduce_scope old used)
  · exact preferred_scope new

def step (f : CNF Nat) : CNF Nat :=
  if NAE.SharedSelectors.widthCheck f then (next f).elim f normalize else f

private theorem step_cases (f : CNF Nat) :
    step f = f ∨ ∃ g,next f = some g ∧ step f = normalize g := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · cases hit : next f with
    | none => exact Or.inl (by simp [step,narrow,hit])
    | some g => exact Or.inr ⟨g,rfl,by simp [step,narrow,hit]⟩
  · exact Or.inl (by simp [step,narrow])

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  rcases step_cases f with same | ⟨g,hit,out⟩
  · rw [same]
  · rw [out]
    have lifting : (normalize g).Satisfiable ↔ g.Satisfiable := by
      change (∃ a,(normalize g).eval a = true) ↔ ∃ a,g.eval a = true
      simp only [normalize_eval]
    exact lifting.trans (next_sat hit)

theorem step_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ step f,r.length ≤ 3 := by
  rcases step_cases f with same | ⟨g,hit,out⟩
  · rwa [same]
  · rw [out]
    exact normalize_width (next_width hit width)

theorem step_scope (f : CNF Nat) : (step f).vars ⊆ selectorName f :: f.vars := by
  rcases step_cases f with same | ⟨g,hit,out⟩
  · exact fun _ used => List.mem_cons_of_mem _ (same ▸ used)
  · rw [out]
    exact fun _ used => next_scope hit (normalize_scope g used)

private theorem normalize_count (g : CNF Nat) : (normalize g).distinctVars.length ≤ g.distinctVars.length :=
  (CNF.nodup_distinctVars _).length_le_of_subset
    (fun _ used => CNF.mem_distinctVars.mpr (normalize_scope g (CNF.mem_distinctVars.mp used)))

theorem step_descends {f g : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (hit : next f = some g) :
    (step f).distinctVars.length + 1 ≤ f.distinctVars.length := by
  have eq : step f = normalize g := by simp [step,(width_iff _).mpr width,hit]
  rw [eq]
  have down := next_progress hit
  have tidy := normalize_count g
  omega

theorem step_count (f : CNF Nat) : (step f).distinctVars.length ≤ f.distinctVars.length := by
  rcases step_cases f with same | ⟨g,hit,out⟩
  · rw [same]
  · rw [out]
    have down := next_progress hit
    have tidy := normalize_count g
    omega

theorem run_shape (f : CNF Nat) (k : Nat) :
    (step^[k] f).distinctVars.length ≤ f.distinctVars.length ∧
      ((step^[k] f) = f ∨ (step^[k] f).Nodup ∧ ∀ r ∈ step^[k] f,r.length ≤ 3) := by
  induction k with
  | zero => exact ⟨le_rfl,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(step_count _).trans ih.1,?_⟩
    let g := step^[k] f
    by_cases narrow : NAE.SharedSelectors.widthCheck g = true
    · cases h : next g with
      | none => simpa [step,g,narrow,h] using ih.2
      | some t =>
        change step g = f ∨ (step g).Nodup ∧ ∀ r ∈ step g,r.length ≤ 3
        have eq : step g = normalize t := by simp [step,narrow,h]
        rw [eq]
        exact Or.inr ⟨List.nodup_dedup _,normalize_width (next_width h ((width_iff _).mp narrow))⟩
    · simpa [step,g,narrow] using ih.2

private theorem fold_max_lt {names : List Nat} {a cap : Nat}
    (aSmall : a < cap) (each : ∀ v ∈ names,v < cap) : names.foldl max a < cap := by
  induction names generalizing a with
  | nil => exact aSmall
  | cons v vs ih =>
    exact ih (max_lt_iff.mpr ⟨aSmall,each v List.mem_cons_self⟩)
      (fun x h => each x (List.mem_cons_of_mem _ h))

theorem selector_le {f : CNF Nat} {cap : Nat} (positive : 0 < cap)
    (each : ∀ v ∈ f.vars,v < cap) : selectorName f ≤ cap := by
  exact Nat.succ_le_of_lt (fold_max_lt (names := f.flatten.map Prod.fst) positive each)

theorem step_name_bound {f : CNF Nat} {bits : Nat} (each : ∀ v ∈ f.vars,v < 2^bits) :
    ∀ v ∈ (step f).vars,v < 2^(bits+1) := by
  intro v used
  have pos : 0 < 2^bits := Nat.two_pow_pos _
  have fresh := selector_le pos each
  have base : v ≤ 2^bits := by
    rcases List.mem_cons.mp (step_scope f used) with eq | old
    · exact eq ▸ fresh
    · exact (each v old).le
  rw [Nat.pow_succ]
  omega

theorem close_fixed_with_fuel {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {k : Nat}
    (enough : f.distinctVars.length ≤ k) : next (step^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    change next f = none
    cases h : next f with
    | none => rfl
    | some g =>
      have bound := next_progress h
      omega
  | succ k ih =>
    cases found : next f with
    | none =>
      have same : step f = f := by simp [step,found]
      rwa [Function.iterate_fixed same]
    | some g =>
      rw [Function.iterate_succ_apply]
      have desc := step_descends width found
      exact ih (step_width width) (by omega)

def close (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem close_fixed {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    IncidenceSaturated.Relative.reduce (close f) = none ∧ ∀ ps,¬ Admissible (close f) ps :=
  next_none.mp (close_fixed_with_fuel width le_rfl)

theorem close_sat (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable := by
  unfold close
  generalize f.distinctVars.length = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',step_sat,ih]

theorem close_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ close f,r.length ≤ 3 := by
  rcases (run_shape f f.distinctVars.length).2 with same | narrow
  · simpa [close,same] using width
  · exact narrow.2

def sourceClose (f : CNF Nat) : CNF Nat := close (earlyResidual f)

theorem source_close_fixed (f : CNF Nat) :
    IncidenceSaturated.Relative.reduce (sourceClose f) = none ∧ ∀ ps,¬ Admissible (sourceClose f) ps :=
  close_fixed (early_residual_width f)

theorem source_close_sat (f : CNF Nat) : (sourceClose f).Satisfiable ↔ f ∈ ThreeSAT :=
  (close_sat _).trans (early_residual_correct f)

theorem source_close_width (f : CNF Nat) : ∀ r ∈ sourceClose f,r.length ≤ 3 :=
  close_width (early_residual_width f)

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure
