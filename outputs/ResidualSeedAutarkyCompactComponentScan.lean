import ResidualSeedAutarkyCompactComponents

namespace CanonicalResidual.SeedAutarky.Compact.Components

open Cslib.Logic.PL Cslib.Complexity
open AutarkyWidth (Autarky rail)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts parts_cover)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

abbrev Panel := List Nat × Oracle

def ready (f : CNF Nat) : List (CNF Nat) := (parts (frame f)).filter ClauseMinimum.narrow

def buildPanel (g : CNF Nat) : Panel := (g.distinctVars,GuardImplicationTable.build g)

def panels (f : CNF Nat) : List Panel := (ready f).map buildPanel

def hosts {α : Type} (v : Nat) (p : List Nat × α) : Bool := p.1.contains (rail (v,true))

/-- Locate the unique component containing the positive rail before issuing either query. -/
def owner {α : Type} (ps : List (List Nat × α)) (v : Nat) : Option (List Nat × α) := ps.find? (hosts v)

def testName (ps : List Panel) (v : Nat) : Bool :=
  (owner ps v).elim false (fun p => possible p.2 v)

def collect (f : CNF Nat) (ps : List Panel) : List Nat := f.distinctVars.filter (testName ps)

def found (f : CNF Nat) : List Nat := collect f (panels f)

private theorem panel_hosts {g : CNF Nat} {v : Nat} :
    hosts v (buildPanel g) = true ↔ rail (v,true) ∈ g.vars := by
  simp [hosts,buildPanel,CNF.mem_distinctVars]

private theorem owner_parts {f : CNF Nat} {v : Nat} {p : Panel} (hit : owner (panels f) v = some p) :
    ∃ g ∈ parts (frame f), ClauseMinimum.narrow g = true ∧ rail (v,true) ∈ g.vars ∧
      buildPanel g = p := by
  obtain ⟨g,inside,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨part,small⟩ := List.mem_filter.mp inside
  exact ⟨g,part,small,panel_hosts.mp (List.find?_some hit),rfl⟩

theorem owner_of_binary {f g : CNF Nat} (hg : g ∈ parts (frame f))
    (small : ClauseMinimum.narrow g = true) {v : Nat} (live : rail (v,true) ∈ g.vars) :
    owner (panels f) v = some (buildPanel g) := by
  cases hit : owner (panels f) v with
  | none =>
    have entry : buildPanel g ∈ panels f := List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨hg,small⟩,rfl⟩
    exact ((List.find?_eq_none.mp hit _ entry) (panel_hosts.mpr live)).elim
  | some p =>
    obtain ⟨h,hh,_,has,rfl⟩ := owner_parts hit
    rw [part_eq_of_shared hh hg has live]

theorem found_iff {f : CNF Nat} {v : Nat} :
    v ∈ found f ↔ v ∈ f.vars ∧ ∃ g ∈ parts (frame f), ClauseMinimum.narrow g = true ∧
      rail (v,true) ∈ g.vars ∧ possible (GuardImplicationTable.build g) v = true := by
  rw [found,collect,List.mem_filter,CNF.mem_distinctVars]
  constructor
  · rintro ⟨seen,yes⟩
    cases hit : owner (panels f) v with
    | none => simp [testName,hit] at yes
    | some p =>
      obtain ⟨g,hg,small,owned,rfl⟩ := owner_parts hit
      exact ⟨seen,g,hg,small,owned,by simpa only [testName,hit,Option.elim_some,buildPanel] using yes⟩
  · rintro ⟨seen,g,hg,small,owned,yes⟩
    exact ⟨seen,by simpa only [testName,owner_of_binary hg small owned,Option.elim_some,buildPanel] using yes⟩

theorem found_of_autarky {f g : CNF Nat} (hg : g ∈ parts (frame f))
    (small : ClauseMinimum.narrow g = true) {d : Finset Nat} {a : Nat → Bool}
    (live : d ⊆ f.vars.toFinset) (safe : Autarky f d a) {v : Nat}
    (member : v ∈ d) (owned : rail (v,true) ∈ g.vars) : v ∈ found f :=
  found_iff.mpr ⟨List.mem_toFinset.mp (live member),g,hg,small,owned,possible_of_autarky hg small safe member⟩

theorem found_certificate {f : CNF Nat} {v : Nat} (hit : v ∈ found f) :
    ∃ (d : Finset Nat) (a : Nat → Bool),
      v ∈ d ∧ d ⊆ (found f).toFinset ∧ Autarky f d a := by
  apply local_certificate (accepts := fun g => ClauseMinimum.narrow g = true) _ hit
  intro w
  rw [found_iff]
  constructor
  · rintro ⟨live,g,hg,small,owned,yes⟩
    exact ⟨live,g,hg,small,owned,(possible_local_model small w).mp yes⟩
  · rintro ⟨live,g,hg,small,owned,yes⟩
    exact ⟨live,g,hg,small,owned,(possible_local_model small w).mpr yes⟩

theorem found_matches_scan {f : CNF Nat} {names : List Nat} (hit : scan f = some names) {v : Nat} :
    v ∈ found f ↔ v ∈ names := by
  have narrower : ClauseMinimum.narrow (frame f) = true := by
    by_contra notReady
    simp [scan,notReady] at hit
  constructor
  · intro hv
    obtain ⟨d,a,member,inside,safe⟩ := found_certificate hv
    refine (scan_names_exact hit v).mpr ⟨d,a,member,?_ ,safe⟩
    intro u hu
    have seen := (found_iff.mp (List.mem_toFinset.mp (inside hu))).1
    exact List.mem_toFinset.mpr seen
  · intro hv
    obtain ⟨d,a,member,inside,safe⟩ := (scan_names_exact hit v).mp hv
    obtain ⟨g,hg,owned⟩ := exists_owner (List.mem_toFinset.mp (inside member))
    have small : ClauseMinimum.narrow g = true := (ClauseMinimum.narrow_exact g).mpr (fun r hr =>
      (ClauseMinimum.narrow_exact _).mp narrower r ((parts_cover _).mem_iff.mp
        (List.mem_flatten.mpr ⟨g,hg,hr⟩)))
    exact found_of_autarky hg small inside safe member owned

def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (found f) (SeedAutarky.step f)

theorem step_sublist (f : CNF Nat) : (step f).Sublist f :=
  (UniformAutarky.erase_sublist _ _).trans (SeedAutarky.step_sublist f)

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable :=
  erase_seed_sat (fun _ hv => found_certificate hv)

theorem step_refines_global (f : CNF Nat) : step f ⊆ Compact.step f := by
  intro r hr
  obtain ⟨seed,avoided⟩ := UniformAutarky.mem_erase.mp hr
  cases hit : scan f with
  | none => simpa only [Compact.step,hit,Option.elim_none] using seed
  | some names =>
    unfold Compact.step
    rw [hit,Option.elim_some]
    exact UniformAutarky.mem_erase.mpr ⟨(SeedAutarky.step_sublist f).subset seed,fun l hl hn =>
      avoided l hl (List.mem_toFinset.mpr ((found_matches_scan hit).mpr (List.mem_toFinset.mp hn)))⟩

theorem ready_rows_le (f : CNF Nat) : ((ready f).map List.length).sum ≤ (frame f).length := by
  have rows (gs : List (CNF Nat)) : gs.flatten.length = (gs.map List.length).sum := by
    induction gs with
    | nil => rfl
    | cons g gs ih => simp only [List.flatten_cons,List.length_append,List.map_cons,List.sum_cons,ih]
  have sub : (ready f).Sublist (parts (frame f)) := List.filter_sublist
  exact (List.Sublist.sum_le_sum (sub.map List.length) (fun _ _ => Nat.zero_le _)).trans
    ((rows _).symm.trans (parts_cover _).length_eq).le

#print axioms owner_of_binary
#print axioms found_of_autarky
#print axioms found_certificate
#print axioms found_matches_scan
#print axioms step_sublist
#print axioms step_sat
#print axioms step_refines_global
#print axioms ready_rows_le

end CanonicalResidual.SeedAutarky.Compact.Components
