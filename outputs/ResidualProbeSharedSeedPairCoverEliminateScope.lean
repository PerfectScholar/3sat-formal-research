import ResidualProbeSharedSeedPairCoverEliminateNative

/-! Reproduce the numeric elimination trace using only the ordered lists of variable names. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Scope

open Cslib.Logic.PL Cslib.Complexity Function

abbrev Scopes := List (List Nat)

def erase (ts : Network) : Scopes := ts.map Prod.fst

def names (ss : Scopes) : List Nat := (ss.flatten).dedup

def touching (ss : Scopes) (v : Nat) : Scopes := ss.filter (fun r => r.contains v)

def outside (ss : Scopes) (v : Nat) : Scopes := ss.filter (fun r => !r.contains v)

def boundary (ss : Scopes) (v : Nat) : List Nat := (names (touching ss v)).filter (· != v)

def select (width : Nat) (ss : Scopes) : Option Nat :=
  (names ss).find? fun v => decide ((boundary ss v).length ≤ width)

def advance (width : Nat) (ss : Scopes) : Scopes :=
  (select width ss).elim ss fun v => boundary ss v :: outside ss v

def settle (width : Nat) (ss : Scopes) : Scopes := (advance width)^[(names ss).length] ss

def ready (width : Nat) (ss : Scopes) : Bool := (names (settle width ss)).isEmpty

theorem names_erase (ts : Network) : names (erase ts) = CoverEliminate.names ts := by
  simp [names,erase,CoverEliminate.names,List.flatMap_def]

theorem touching_erase (ts : Network) (v : Nat) :
    touching (erase ts) v = erase (CoverEliminate.bucket ts v) := by
  simp [touching,erase,CoverEliminate.bucket,List.filter_map,Function.comp_def]

theorem outside_erase (ts : Network) (v : Nat) :
    outside (erase ts) v = erase (CoverEliminate.outside ts v) := by
  simp [outside,erase,CoverEliminate.outside,List.filter_map,Function.comp_def]

theorem boundary_erase (ts : Network) (v : Nat) :
    boundary (erase ts) v = CoverEliminate.boundary ts v := by
  simp only [boundary,CoverEliminate.boundary,touching_erase,names_erase]

theorem select_erase (width : Nat) (ts : Network) :
    select width (erase ts) = CoverEliminate.select width ts := by
  simp only [select,CoverEliminate.select,names_erase,boundary_erase]

theorem advance_erase (limit width : Nat) (ts : Network) :
    advance width (erase ts) = erase (CoverEliminate.advance limit width ts) := by
  simp only [advance,CoverEliminate.advance,select_erase]
  cases h : CoverEliminate.select width ts with
  | none => rfl
  | some v => rw [Option.elim_some,Option.elim_some,boundary_erase,outside_erase]; rfl

theorem iterate_erase (limit width rounds : Nat) (ts : Network) :
    (advance width)^[rounds] (erase ts) = erase ((CoverEliminate.advance limit width)^[rounds] ts) := by
  induction rounds with
  | zero => rfl
  | succ rounds prior => rw [iterate_succ_apply',iterate_succ_apply',prior,advance_erase]

theorem settle_erase (limit width : Nat) (ts : Network) :
    settle width (erase ts) = erase (CoverEliminate.settle limit width ts) := by
  rw [settle,names_erase,iterate_erase,CoverEliminate.settle]

theorem ready_exact (limit width : Nat) (ts : Network) :
    ready width (erase ts) = (CoverEliminate.decideWithin width limit ts).isSome := by
  rw [ready,settle_erase limit,names_erase]
  unfold CoverEliminate.decideWithin
  cases h : (CoverEliminate.names (CoverEliminate.settle limit width ts)).isEmpty <;> simp [h]

theorem ready_none (limit width : Nat) (ts : Network) :
    ready width (erase ts) = false ↔ CoverEliminate.decideWithin width limit ts = none := by
  rw [ready_exact limit]
  cases CoverEliminate.decideWithin width limit ts <;> simp

theorem ready_some (limit width : Nat) (ts : Network) :
    ready width (erase ts) = true ↔ ∃ b, CoverEliminate.decideWithin width limit ts = some b := by
  rw [ready_exact limit]
  cases CoverEliminate.decideWithin width limit ts <;> simp

theorem ready_forget_prices (limit₁ limit₂ width : Nat) {ts us : Network}
    (same : erase ts = erase us) :
    (CoverEliminate.decideWithin width limit₁ ts).isSome =
      (CoverEliminate.decideWithin width limit₂ us).isSome := by
  rw [← ready_exact limit₁,← ready_exact limit₂,same]

theorem mem_names {ss : Scopes} {v : Nat} :
    v ∈ names ss ↔ ∃ scope ∈ ss, v ∈ scope := by
  simp [names,List.mem_flatten]

theorem boundary_inside (ss : Scopes) (v : Nat) : boundary ss v ⊆ names ss := by
  intro x hx
  obtain ⟨scope,there,inside⟩ := mem_names.mp (List.mem_filter.mp hx).1
  exact mem_names.mpr ⟨scope,(List.mem_filter.mp there).1,inside⟩

theorem boundary_nodup (ss : Scopes) (v : Nat) : (boundary ss v).Nodup :=
  (List.nodup_dedup _).filter _

theorem advance_inside (width : Nat) (ss : Scopes) : names (advance width ss) ⊆ names ss := by
  cases h : select width ss with
  | none => simp [advance,h]
  | some v =>
    intro x hx
    obtain ⟨r,there,used⟩ := mem_names.mp hx
    rw [advance,h,Option.elim_some] at there
    rcases List.mem_cons.mp there with rfl | other
    · exact boundary_inside _ _ used
    · exact mem_names.mpr ⟨r,(List.mem_filter.mp other).1,used⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Scope
