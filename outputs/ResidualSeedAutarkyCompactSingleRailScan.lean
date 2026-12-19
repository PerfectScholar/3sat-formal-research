import ResidualSeedAutarkyCompactSingleRail
import ResidualSeedAutarkyCompactRailAliasReady

namespace CanonicalResidual.SeedAutarky.Compact.SingleRail

open Cslib.Logic.PL
open AutarkyWidth (rail Autarky model_autarky)
open RailAlias (Prepared admits ready)

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

def prepare (f : CNF Nat) : Prepared :=
  let g := frame f
  (g,moves g)

def found (f : CNF Nat) : List Nat := RailAlias.fromPrepared f (prepare f)

def quotientStep (f : CNF Nat) : CNF Nat := UniformAutarky.erase (found f) (SeedAutarky.step f)

def step (f : CNF Nat) : CNF Nat :=
  let picked := found f
  let residual := UniformAutarky.erase picked (SeedAutarky.step f)
  if residual.isEmpty then residual else UniformAutarky.erase picked (RailAlias.step f)

attribute [local irreducible] moves frame RailAlias.reduced RailAlias.fromPrepared

theorem found_certificate {f : CNF Nat} {v : Nat} (seen : v ∈ found f) :
    ∃ (d : Finset Nat) (a : Nat → Bool), v ∈ d ∧ d ⊆ (found f).toFinset ∧ Autarky f d a :=
  RailAlias.prepared_certificate seen

theorem found_iff_of_ready {f : CNF Nat} {v : Nat} (good : admits (prepare f) = true)
    (ok : ready (prepare f) = true) :
    v ∈ found f ↔ v ∈ f.vars ∧
      ∃ (s : Bool) (a : Nat → Bool),(frame f).eval a = true ∧ a (rail (v,s)) = true := by
  unfold found
  rw [RailAlias.fromPrepared_iff (Components.frame_zero f)]
  constructor
  · rintro ⟨_,seen,s,a,model,on⟩
    exact ⟨seen,s,(model_observation_iff (frame f) (fun c => c (rail (v,s)) = true)).mp ⟨a,model.1,on⟩⟩
  · rintro ⟨seen,s,a,model,on⟩
    obtain ⟨d,contracted,active⟩ :=
      (model_observation_iff (frame f) (fun c => c (rail (v,s)) = true)).mpr ⟨a,model,on⟩
    exact ⟨good,seen,s,d,⟨contracted,RailAlias.all_permitted (prepare f) (Components.frame_zero f) good ok d⟩,active⟩

theorem erase_exact {f g : CNF Nat} (subset : g ⊆ f) (a : Nat → Bool) :
    (UniformAutarky.erase (found f) g).eval a = true ↔
      ∃ b : Nat → Bool,g.eval b = true ∧ ∀ v ∉ found f,b v = a v := by
  apply ReciprocalAutarky.erase_covered_exact _ a
  intro v seen
  obtain ⟨d,b,member,within,safe⟩ := found_certificate seen
  have kept : Autarky g d b := fun r hr => safe r (subset hr)
  exact ⟨(d.toList,b),Finset.mem_toList.mpr member,
    fun _ h => List.mem_toFinset.mp (within (Finset.mem_toList.mp h)),by simpa using kept⟩

private theorem old_seed (f : CNF Nat) : (RailAlias.step f).Sublist (SeedAutarky.step f) := by
  rw [RailAlias.step_merge]
  exact UniformAutarky.erase_sublist _ _

theorem step_eq (f : CNF Nat) : step f = UniformAutarky.erase (found f) (RailAlias.step f) := by
  change (if (quotientStep f).isEmpty then quotientStep f
    else UniformAutarky.erase (found f) (RailAlias.step f)) = _
  by_cases empty : (quotientStep f).isEmpty = true
  · rw [ite_eq_left empty]
    have sub : (UniformAutarky.erase (found f) (RailAlias.step f)).Sublist (quotientStep f) :=
      (old_seed f).filter _
    have early := List.isEmpty_iff.mp empty
    rw [early] at sub
    exact early.trans (List.eq_nil_iff_forall_not_mem.mpr fun _ h => List.not_mem_nil (sub.subset h)).symm
  · exact ite_eq_right empty

theorem step_sublist_previous (f : CNF Nat) : (step f).Sublist (RailAlias.step f) := by
  rw [step_eq]
  exact UniformAutarky.erase_sublist _ _

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  rw [step_eq,← RailAlias.step_sat f]
  have sub := (old_seed f).trans (SeedAutarky.step_sublist f)
  exact ⟨fun ⟨a,h⟩ => let ⟨b,model,_⟩ := (erase_exact sub.subset a).mp h; ⟨b,model⟩,
    fun ⟨a,h⟩ => ⟨a,(erase_exact sub.subset a).mpr ⟨a,h,fun _ _ => rfl⟩⟩⟩

/-- On this recognizable subclass the first pass alone decides satisfiability. -/
theorem quotient_clears_iff {f : CNF Nat} (good : admits (prepare f) = true)
    (ok : ready (prepare f) = true) : quotientStep f = [] ↔ f.Satisfiable := by
  constructor
  · intro empty
    apply (step_sat f).mp
    have h : step f = [] := by unfold step; change (if (quotientStep f).isEmpty then quotientStep f else _) = _; rw [empty]; rfl
    rw [h]
    exact ⟨fun _ => false,rfl⟩
  · rintro ⟨a,model⟩
    obtain ⟨c,solved,marks⟩ := encode_autarky (model_autarky f a model)
    have on (v : Nat) (hv : v ∈ f.vars) : v ∈ found f :=
      (found_iff_of_ready good ok).mpr ⟨hv,a v,c,(frame_model f c).trans solved,
        (marks (v,a v)).mpr ⟨List.mem_toFinset.mpr hv,rfl⟩⟩
    unfold quotientStep UniformAutarky.erase
    apply List.filter_eq_nil_iff.mpr
    intro r hr keep
    have original := (SeedAutarky.step_sublist f).subset hr
    obtain ⟨l,hl,_⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r original)
    have selected : l.1 ∈ (found f).toFinset :=
      List.mem_toFinset.mpr (on l.1 (CNF.mem_vars.mpr ⟨r,original,l.2,hl⟩))
    exact (UniformAutarky.mem_erase.mp (List.mem_filter.mpr ⟨hr,keep⟩)).2 l hl selected

#print axioms found_certificate
#print axioms found_iff_of_ready
#print axioms erase_exact
#print axioms step_eq
#print axioms step_sublist_previous
#print axioms step_sat
#print axioms quotient_clears_iff

end CanonicalResidual.SeedAutarky.Compact.SingleRail
