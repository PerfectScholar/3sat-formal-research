import ResidualSeedAutarkyCompactRailAlias
import ResidualSeedAutarkyCompactRegionalReleaseScan

namespace CanonicalResidual.SeedAutarky.Compact.RailAlias

open Cslib.Logic.PL
open AutarkyWidth (rail Autarky)
open CanonicalResidual.ConditionalHornPairs.Regional
  (partition partition_eval partition_body partition_binary)
open Paired.RegionalProjection (Bank buildBank live)
open Paired.RegionalProjection.Release (views views_live_exact Permitted)

set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

abbrev Prepared := CNF Nat × Moves

def prepare (f : CNF Nat) : Prepared :=
  let g := frame f
  (g,moves f.distinctVars g)

def admits (p : Prepared) : Bool := changed p.2 && Paired.CoverSearch.widthThree p.1

def collect (f : CNF Nat) (rows : Moves) (banks : List Bank) : List Nat :=
  f.distinctVars.filter fun v => banks.any fun bank =>
    live bank (rename rows (rail (v,true))) || live bank (rename rows (rail (v,false)))

def fromPrepared (f : CNF Nat) (p : Prepared) : List Nat :=
  if admits p then collect f p.2 ((views (partition (reduced p.1 p.2))).map buildBank) else []

def found (f : CNF Nat) : List Nat := fromPrepared f (prepare f)

def QuotientModel (p : Prepared) (a : Nat → Bool) : Prop :=
  (reduced p.1 p.2).eval a = true ∧ Permitted (partition (reduced p.1 p.2)) a

attribute [local irreducible] frame reduced partition views moves

theorem fromPrepared_iff {f : CNF Nat} {p : Prepared} {v : Nat}
    (zero : p.1.eval (fun _ => false) = true) :
    v ∈ fromPrepared f p ↔ admits p = true ∧ v ∈ f.vars ∧
      ∃ (sign : Bool) (a : Nat → Bool),QuotientModel p a ∧ a (rename p.2 (rail (v,sign))) = true := by
  by_cases good : admits p = true
  · let g := reduced p.1 p.2
    let parts := partition g
    have pre : ∀ r ∈ p.1,r.length ≤ 3 := by
      have wide := (Bool.and_eq_true_iff.mp good).2
      simpa only [Paired.CoverSearch.widthThree,List.all_eq_true,decide_eq_true_eq] using wide
    have shape : ∀ r ∈ g,r.length ≤ 3 := reduced_width pre p.2
    have gZero : g.eval (fun _ => false) = true := (reduced_eval p.1 p.2 (fun _ => false)).trans zero
    have bodyZero := ((partition_eval shape (fun _ => false)).mp gZero).2
    have bit (n : Nat) : ((views parts).map buildBank).any (fun bank => live bank n) = true ↔
        ∃ a : Nat → Bool,QuotientModel p a ∧ a n = true := by
      apply (views_live_exact parts bodyZero (fun r hr => (partition_body g r hr).1)
        (partition_binary g) n).trans
      apply exists_congr
      intro a
      have same : (parts.1 ++ parts.2).eval a = true ↔ g.eval a = true := by
        rw [CNF.eval_append,Bool.and_eq_true]
        exact (partition_eval shape a).symm
      rw [same]
      exact and_assoc.symm
    simp only [fromPrepared,ite_eq_left good,collect,List.mem_filter,CNF.mem_distinctVars,
      List.any_eq_true,Bool.or_eq_true]
    constructor
    · rintro ⟨seen,bank,among,on⟩
      obtain ⟨s,lit⟩ : ∃ sign : Bool,live bank (rename p.2 (rail (v,sign))) = true := by
        rcases on with on | on
        · exact ⟨true,on⟩
        · exact ⟨false,on⟩
      obtain ⟨a,model,marked⟩ := (bit (rename p.2 (rail (v,s)))).mp
        (List.any_eq_true.mpr ⟨bank,among,lit⟩)
      exact ⟨good,seen,s,a,model,marked⟩
    · rintro ⟨_,seen,sign,a,model,marked⟩
      obtain ⟨bank,among,lit⟩ := List.any_eq_true.mp
        ((bit (rename p.2 (rail (v,sign)))).mpr ⟨a,model,marked⟩)
      refine ⟨seen,bank,among,?_⟩
      cases sign
      · exact Or.inr lit
      · exact Or.inl lit
  · simp [fromPrepared,good]

theorem found_iff {f : CNF Nat} {v : Nat} :
    v ∈ found f ↔ admits (prepare f) = true ∧ v ∈ f.vars ∧
      ∃ (sign : Bool) (a : Nat → Bool),QuotientModel (prepare f) a ∧
        a (rename (prepare f).2 (rail (v,sign))) = true :=
  fromPrepared_iff (Components.frame_zero f)

theorem prepared_certificate {f : CNF Nat} {rows : Moves} {v : Nat}
    (seen : v ∈ fromPrepared f (frame f,rows)) :
    ∃ (d : Finset Nat) (a : Nat → Bool), v ∈ d ∧ d ⊆ (fromPrepared f (frame f,rows)).toFinset ∧ Autarky f d a := by
  let p : Prepared := (frame f,rows)
  have answer (n : Nat) := fromPrepared_iff (f := f) (p := p) (v := n) (Components.frame_zero f)
  obtain ⟨good,appears,sign,a,model,on⟩ := (answer v).mp seen
  let c := a ∘ rename p.2
  have solved : (frame f).eval c = true := (reduced_eval p.1 p.2 a).symm.trans model.1
  have compiled : (compile f).eval c = true := (frame_model f c).symm.trans solved
  refine ⟨decoded f c,value c,(decoded_mark compiled appears on).1,?_,decode_autarky compiled⟩
  intro x hx
  obtain ⟨present,marked⟩ := Finset.mem_filter.mp hx
  apply List.mem_toFinset.mpr
  apply (answer x).mpr
  rcases marked with yes | yes
  · exact ⟨good,List.mem_toFinset.mp present,true,a,model,yes⟩
  · exact ⟨good,List.mem_toFinset.mp present,false,a,model,yes⟩

theorem found_certificate {f : CNF Nat} {v : Nat} (seen : v ∈ found f) :
    ∃ (d : Finset Nat) (a : Nat → Bool), v ∈ d ∧ d ⊆ (found f).toFinset ∧ Autarky f d a :=
  prepared_certificate seen

def quotientStep (f : CNF Nat) : CNF Nat := UniformAutarky.erase (found f) (SeedAutarky.step f)

/-- A cleared quotient result needs no scan of the original regional frame. -/
def step (f : CNF Nat) : CNF Nat :=
  let residual := quotientStep f
  if residual.isEmpty then residual else UniformAutarky.erase (Paired.RegionalProjection.Release.combined f) residual

theorem step_merge (f : CNF Nat) :
    step f = UniformAutarky.erase (found f ++ Paired.RegionalProjection.Release.combined f) (SeedAutarky.step f) := by
  rw [AutarkyProfile.erase_append]
  change (if (quotientStep f).isEmpty then quotientStep f else
    UniformAutarky.erase (Paired.RegionalProjection.Release.combined f) (quotientStep f)) =
    UniformAutarky.erase (Paired.RegionalProjection.Release.combined f) (quotientStep f)
  by_cases empty : (quotientStep f).isEmpty = true
  · simp only [empty,ite_true]
    rw [List.isEmpty_iff.mp empty]
    rfl
  · exact ite_eq_right empty

theorem step_sublist_previous (f : CNF Nat) :
    (step f).Sublist (Paired.RegionalProjection.Release.step f) := by
  rw [step_merge]
  exact Paired.erase_sublist_of_subset (fun _ h => List.mem_append_right _ h) _

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  rw [step_merge]
  apply Components.erase_seed_sat
  intro v hit
  have enlarge {names : List Nat}
      (subset : names ⊆ found f ++ Paired.RegionalProjection.Release.combined f)
      (cert : ∃ (d : Finset Nat) (a : Nat → Bool),v ∈ d ∧ d ⊆ names.toFinset ∧ Autarky f d a) :
      ∃ (d : Finset Nat) (a : Nat → Bool),
        v ∈ d ∧ d ⊆ (found f ++ Paired.RegionalProjection.Release.combined f).toFinset ∧ Autarky f d a := by
    obtain ⟨d,a,member,inside,safe⟩ := cert
    exact ⟨d,a,member,fun _ hx => List.mem_toFinset.mpr (subset (List.mem_toFinset.mp (inside hx))),safe⟩
  rcases List.mem_append.mp hit with lifted | old
  · exact enlarge (fun _ h => List.mem_append_left _ h) (found_certificate lifted)
  · rcases List.mem_append.mp old with earlier | released
    · exact enlarge
        (fun _ h => List.mem_append_right _ (List.mem_append_left _ h))
        (Components.local_certificate (fun _ => Paired.found_iff_with
          (fun recipe => Paired.CoverSearch.plan_exact recipe)) earlier)
    · exact enlarge (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
        (Paired.RegionalProjection.Release.found_certificate released)

#print axioms fromPrepared_iff
#print axioms found_iff
#print axioms found_certificate
#print axioms step_merge
#print axioms step_sublist_previous
#print axioms step_sat

end CanonicalResidual.SeedAutarky.Compact.RailAlias
