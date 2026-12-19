import ResidualSeedAutarkyCompact
import ResidualSeedAutarkyBinaryExposure
import ResidualSeedDomainClauseClosureNative

namespace CanonicalResidual.SeedAutarky.Compact

open Cslib.Logic.PL Cslib.Complexity
open AutarkyWidth (Autarky rail)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 2000000

abbrev Oracle := GuardImplicationTable.Oracle

def frame (f : CNF Nat) : CNF Nat := ClauseMinimum.normalize (compile f)

def possible (o : Oracle) (v : Nat) : Bool :=
  ClauseMinimum.live o (selected (v,true)) || ClauseMinimum.live o (selected (v,false))

def collect (f : CNF Nat) (o : Oracle) : List Nat := f.distinctVars.filter (possible o)

def scan (f : CNF Nat) : Option (List Nat) :=
  let g := frame f
  if ClauseMinimum.narrow g then some (collect f (GuardImplicationTable.build g)) else none

theorem frame_model (f : CNF Nat) (c : Nat → Bool) : (frame f).eval c = (compile f).eval c :=
  ClauseMinimum.normalize_model _ _

theorem live_model {g : CNF Nat} (width : ∀ r ∈ g, r.length ≤ 2) (p : Lit) :
    ClauseMinimum.live (GuardImplicationTable.build g) (selected p) = true ↔
      ∃ c : Nat → Bool, g.eval c = true ∧ c (rail p) = true := by
  rw [ClauseMinimum.live,ImplicationCover.check_model width]
  simp [selected]

theorem scan_names_exact {f : CNF Nat} {names : List Nat} (hit : scan f = some names) (v : Nat) :
    v ∈ names ↔ ∃ (d : Finset Nat) (a : Nat → Bool),
      v ∈ d ∧ d ⊆ f.vars.toFinset ∧ Autarky f d a := by
  change (if ClauseMinimum.narrow (frame f) then
    some (collect f (GuardImplicationTable.build (frame f))) else none) = some names at hit
  split at hit
  next narrow =>
    have width := (ClauseMinimum.narrow_exact (frame f)).mp narrow
    cases hit
    rw [collect,List.mem_filter,CNF.mem_distinctVars,possible,Bool.or_eq_true,
      live_model width,live_model width]
    constructor
    · rintro ⟨seen,win⟩
      obtain ⟨b,c,hc,picked⟩ : ∃ (b : Bool) (c : Nat → Bool),
          (frame f).eval c = true ∧ c (rail (v,b)) = true := by
        rcases win with ⟨c,hc,h⟩ | ⟨c,hc,h⟩
        · exact ⟨true,c,hc,h⟩
        · exact ⟨false,c,hc,h⟩
      have code : (compile f).eval c = true := (frame_model f c).symm.trans hc
      exact ⟨decoded f c,value c,(decoded_mark code seen picked).1,decoded_live f c,decode_autarky code⟩
    · rintro ⟨d,a,hv,live,safe⟩
      obtain ⟨c,hc,marks⟩ := encode_autarky safe
      have model : (frame f).eval c = true := (frame_model f c).trans hc
      refine ⟨List.mem_toFinset.mp (live hv),?_⟩
      have okay := (marks (v,a v)).mpr ⟨hv,rfl⟩
      cases sign : a v with
      | false => exact Or.inr ⟨c,model,by simpa only [sign] using okay⟩
      | true => exact Or.inl ⟨c,model,by simpa only [sign] using okay⟩
  · contradiction

theorem scan_covers_seed {f : CNF Nat} {names : List Nat} (hit : scan f = some names) :
    SeedAutarky.domain f ⊆ names := by
  intro v hv
  exact (scan_names_exact hit v).mpr (SeedAutarky.domain_has_certificate hv)

def step (f : CNF Nat) : CNF Nat :=
  (scan f).elim (SeedAutarky.step f) (fun names => UniformAutarky.erase names f)

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := by
  cases hit : scan f with
  | none => simpa only [step,hit,Option.elim_none] using SeedAutarky.step_sublist f
  | some names => simpa only [step,hit,Option.elim_some] using UniformAutarky.erase_sublist names f

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases hit : scan f with
  | none => simpa only [step,hit,Option.elim_none] using SeedAutarky.step_sat f
  | some names =>
    have covered (v : Nat) (hv : v ∈ names) : ∃ p : ReciprocalAutarky.Certificate,
        v ∈ p.1 ∧ p.1 ⊆ names ∧ Autarky f p.1.toFinset p.2 := by
      obtain ⟨d,a,used,live,safe⟩ := (scan_names_exact hit v).mp hv
      refine ⟨(d.toList,a),Finset.mem_toList.mpr used,?_,by simpa using safe⟩
      intro u hu
      exact (scan_names_exact hit u).mpr ⟨d,a,Finset.mem_toList.mp hu,live,safe⟩
    have exactErase := ReciprocalAutarky.erase_covered_exact covered
    rw [step,hit,Option.elim_some]
    exact ⟨fun ⟨a,yes⟩ => let ⟨b,model,_⟩ := (exactErase a).mp yes; ⟨b,model⟩,
      fun ⟨a,model⟩ => ⟨a,(exactErase a).mpr ⟨a,model,fun _ _ => rfl⟩⟩⟩

theorem step_refines_seed (f : CNF Nat) : step f ⊆ SeedAutarky.step f := by
  intro r hr
  cases hit : scan f with
  | none => simpa only [step,hit,Option.elim_none] using hr
  | some names =>
    have kept : r ∈ UniformAutarky.erase names f := by simpa only [step,hit,Option.elim_some] using hr
    obtain ⟨orig,disjoint⟩ := UniformAutarky.mem_erase.mp kept
    exact UniformAutarky.mem_erase.mpr ⟨orig,fun l hl found =>
      disjoint l hl (List.mem_toFinset.mpr (scan_covers_seed hit (List.mem_toFinset.mp found)))⟩

#print axioms scan_names_exact
#print axioms scan_covers_seed
#print axioms step_sublist
#print axioms step_sat
#print axioms step_refines_seed

end CanonicalResidual.SeedAutarky.Compact
