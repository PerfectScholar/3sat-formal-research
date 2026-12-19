import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourRaw

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
  (Color key scope scope_disjoint in_scope)

set_option maxRecDepth 19000
set_option maxHeartbeats 3000000

private theorem scope_unique (v : Nat) : (scope v).Nodup := by
  change [3*v+0,3*v+1,3*v+2].Nodup
  simp

private theorem scope_eraseDups (v : Nat) : (scope v).eraseDups = scope v := by
  change [3*v+0,3*v+1,3*v+2].eraseDups = [3*v+0,3*v+1,3*v+2]
  simp [List.eraseDups_cons]

private theorem labels_as_eraseDups (es : Equations) :
    XORSAT.labels es = (es.flatMap AffineEquation.vars).eraseDups := by
  have test : (fun a b : Nat => decide (a = b)) = (fun a b : Nat => a == b) := by
    funext a b
    exact Bool.eq_iff_iff.mpr (by simp)
  unfold XORSAT.labels List.eraseDups
  rw [test]

private theorem dropped_head_is_absent {v : Nat} {vs : List Nat} (away : v ∉ vs)
    {x : Nat} (used : x ∈ (repeatedColourEquations vs).flatMap AffineEquation.vars) : x ∉ scope v := by
  intro inside
  obtain ⟨e,he,reads⟩ := List.mem_flatMap.mp used
  obtain ⟨u,hu,rfl⟩ := mem_repeated_colour.mp he
  exact away (scope_disjoint reads inside ▸ hu)

private theorem ordered_colour_labels {vs : List Nat} (unique : vs.Nodup) :
    XORSAT.labels (repeatedColourEquations vs) = vs.flatMap scope := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨away,tailUnique⟩ := List.nodup_cons.mp unique
    let tail := (repeatedColourEquations vs).flatMap AffineEquation.vars
    have removed : (scope v).filter (fun x => !(scope v).elem x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp [List.elem_eq_contains,hx]
    have unaffected : tail.filter (fun x => !(scope v).elem x) = tail := by
      apply List.filter_eq_self.mpr
      intro x hx
      simp [List.elem_eq_contains,dropped_head_is_absent away hx]
    have cut : (scope v ++ scope v ++ scope v ++ tail).removeAll (scope v) = tail := by
      simp only [List.removeAll,List.filter_append,removed,unaffected,List.nil_append]
    rw [labels_as_eraseDups] at ih ⊢
    change (scope v ++ (scope v ++ scope v ++ scope v ++ tail)).eraseDups = scope v ++ vs.flatMap scope
    rw [List.eraseDups_append,scope_eraseDups,cut,ih tailUnique]

private theorem take_owner {v : Nat} {vs : List Nat} (unique : vs.Nodup) (hv : v ∈ vs) :
    (vs.flatMap scope).filter (XORSAT.coefficient (scope v)) = scope v := by
  have whole : (scope v).filter (XORSAT.coefficient (scope v)) = scope v := by
    exact List.filter_eq_self.mpr (fun x hx => by rw [AffineRows.coefficient_mem _ (scope_unique v)]; simpa)
  have noOther (u : Nat) (diff : u ≠ v) :
      (scope u).filter (XORSAT.coefficient (scope v)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [AffineRows.coefficient_mem _ (scope_unique v)]
    exact fun seen => diff (scope_disjoint hx (List.contains_iff_mem.mp seen))
  have none (ws : List Nat) (absent : v ∉ ws) :
      (ws.flatMap scope).filter (XORSAT.coefficient (scope v)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx haveX
    obtain ⟨u,hu,inside⟩ := List.mem_flatMap.mp hx
    rw [AffineRows.coefficient_mem _ (scope_unique v)] at haveX
    exact absent (scope_disjoint inside (List.contains_iff_mem.mp haveX) ▸ hu)
  induction vs with
  | nil => simp at hv
  | cons u us ih =>
    obtain ⟨away,tailUnique⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.filter_append]
    rcases List.mem_cons.mp hv with rfl | later
    · rw [whole,none us away,List.append_nil]
    · rw [noOther u (fun eq => away (eq.symm ▸ later)),List.nil_append,ih tailUnique later]

private theorem colour_eq_injective : Function.Injective colourEquation := by
  intro a b same
  have names : scope a = scope b := congrArg AffineEquation.vars same
  exact scope_disjoint (in_scope a 0) (names ▸ in_scope a 0)

private theorem collapse_colour_copies {vs : List Nat} (unique : vs.Nodup) :
    (repeatedColourEquations vs).dedup = vs.map colourEquation := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨away,tailUnique⟩ := List.nodup_cons.mp unique
    have apart : List.Disjoint (List.replicate 4 (colourEquation v)) (repeatedColourEquations vs) := by
      apply List.disjoint_left.mpr
      intro e first later
      have eq := (List.mem_replicate.mp first).2
      obtain ⟨u,hu,same⟩ := mem_repeated_colour.mp later
      exact away (colour_eq_injective (same.symm.trans eq) ▸ hu)
    change (List.replicate 4 (colourEquation v) ++ repeatedColourEquations vs).dedup = _
    rw [apart.dedup_append,List.replicate_dedup (by decide),ih tailUnique]
    rfl

theorem normalize_colour_copies {vs : List Nat} (unique : vs.Nodup) :
    AffineRows.normalize (XORSAT.labels (repeatedColourEquations vs)) (repeatedColourEquations vs) =
      vs.map colourEquation := by
  rw [ordered_colour_labels unique]
  unfold AffineRows.normalize AffineRows.trim
  have unchanged : (repeatedColourEquations vs).map (AffineRows.canonical (vs.flatMap scope)) =
      repeatedColourEquations vs := by
    have same : (repeatedColourEquations vs).map (AffineRows.canonical (vs.flatMap scope)) =
        (repeatedColourEquations vs).map id := by
      apply List.map_congr_left
      intro e he
      obtain ⟨v,hv,rfl⟩ := mem_repeated_colour.mp he
      simp [AffineRows.canonical,colourEquation,take_owner unique hv]
    simpa using same
  have all : ((repeatedColourEquations vs).filter AffineRows.nontrivial) = repeatedColourEquations vs := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨v,_,rfl⟩ := mem_repeated_colour.mp he
    rfl
  rw [unchanged,all,collapse_colour_copies unique]

theorem raw_colour_source_exact {g : ColourGraph} (incident : Incident g) :
    paritySource (rawColourQuery g) = colourQuery g := by
  unfold paritySource AffineAbsorption.reduce AffineAbsorption.project
  rw [raw_colour_projects_no_names incident,raw_colour_prepared]
  change (AffineRows.normalize (XORSAT.labels (repeatedColourEquations g.1.dedup))
    (repeatedColourEquations g.1.dedup),(colourQuery g).2) = colourQuery g
  rw [normalize_colour_copies (List.nodup_dedup _)]
  rfl

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
