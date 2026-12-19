import ResidualSeedAutarkyCompactBitPivotQuery
import ResidualSeedAutarkyCompactSingleRailScan

namespace CanonicalResidual.SeedAutarky.Compact.BitPivot

open Cslib.Logic.PL
open CanonicalResidual.ConditionalHornPairs.Regional (partition partition_eval partition_body partition_binary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open AutarkyWidth (rail Autarky model_autarky)
open Paired.RegionalProjection (Bank buildBank live)
open RailAlias (Prepared Moves reduced reduced_width reduced_eval)

set_option maxRecDepth 24000
set_option maxHeartbeats 6800000

abbrev prepare (f : CNF Nat) := SingleRail.prepare f

def admits (p : Prepared) : Bool := Paired.CoverSearch.widthThree p.1

def fromPrepared (f : CNF Nat) (p : Prepared) : List Nat :=
  if admits p then RailAlias.collect f p.2 ((queryViews (partition (reduced p.1 p.2))).map buildBank) else []

def found (f : CNF Nat) : List Nat := fromPrepared f (prepare f)

def QuotientModel (p : Prepared) (a : Nat → Bool) : Prop :=
  (reduced p.1 p.2).eval a = true ∧ Permitted (partition (reduced p.1 p.2)) a

attribute [local irreducible] frame reduced partition queryViews SingleRail.moves

theorem fromPrepared_iff {f : CNF Nat} {p : Prepared} {v : Nat}
    (zero : p.1.eval (fun _ => false) = true) :
    v ∈ fromPrepared f p ↔ admits p = true ∧ v ∈ f.vars ∧
      ∃ (sign : Bool) (a : Nat → Bool),QuotientModel p a ∧ a (RailAlias.rename p.2 (rail (v,sign))) = true := by
  by_cases good : admits p = true
  · let g := reduced p.1 p.2
    let parts := partition g
    have pre : ∀ r ∈ p.1,r.length ≤ 3 := by
      have wide : Paired.CoverSearch.widthThree p.1 = true := good
      simpa only [Paired.CoverSearch.widthThree,List.all_eq_true,decide_eq_true_eq] using wide
    have shape : ∀ r ∈ g,r.length ≤ 3 := reduced_width pre p.2
    have gZero : g.eval (fun _ => false) = true := (reduced_eval p.1 p.2 (fun _ => false)).trans zero
    have bodyZero := ((partition_eval shape (fun _ => false)).mp gZero).2
    have bit (n : Nat) : ((queryViews parts).map buildBank).any (fun bank => live bank n) = true ↔
        ∃ a : Nat → Bool,QuotientModel p a ∧ a n = true := by
      apply (queryViews_live_exact parts bodyZero (fun r hr => (partition_body g r hr).1)
        (partition_binary g) n).trans
      apply exists_congr
      intro a
      have same : (parts.1 ++ parts.2).eval a = true ↔ g.eval a = true := by
        rw [CNF.eval_append,Bool.and_eq_true]
        exact (partition_eval shape a).symm
      rw [same]
      exact and_assoc.symm
    simp only [fromPrepared,ite_eq_left good,RailAlias.collect,List.mem_filter,CNF.mem_distinctVars,
      List.any_eq_true,Bool.or_eq_true]
    constructor
    · rintro ⟨seen,bank,among,on⟩
      obtain ⟨s,lit⟩ : ∃ sign : Bool,live bank (RailAlias.rename p.2 (rail (v,sign))) = true := by
        rcases on with on | on
        · exact ⟨true,on⟩
        · exact ⟨false,on⟩
      obtain ⟨a,model,marked⟩ := (bit (RailAlias.rename p.2 (rail (v,s)))).mp
        (List.any_eq_true.mpr ⟨bank,among,lit⟩)
      exact ⟨good,seen,s,a,model,marked⟩
    · rintro ⟨_,seen,sign,a,model,marked⟩
      obtain ⟨bank,among,lit⟩ := List.any_eq_true.mp
        ((bit (RailAlias.rename p.2 (rail (v,sign)))).mpr ⟨a,model,marked⟩)
      refine ⟨seen,bank,among,?_⟩
      cases sign
      · exact Or.inr lit
      · exact Or.inl lit
  · simp [fromPrepared,good]

theorem found_iff {f : CNF Nat} {v : Nat} :
    v ∈ found f ↔ admits (prepare f) = true ∧ v ∈ f.vars ∧
      ∃ (sign : Bool) (a : Nat → Bool),QuotientModel (prepare f) a ∧
        a (RailAlias.rename (prepare f).2 (rail (v,sign))) = true :=
  fromPrepared_iff (Components.frame_zero f)

theorem prepared_certificate {f : CNF Nat} {rows : Moves} {v : Nat}
    (seen : v ∈ fromPrepared f (frame f,rows)) :
    ∃ (d : Finset Nat) (a : Nat → Bool), v ∈ d ∧ d ⊆ (fromPrepared f (frame f,rows)).toFinset ∧ Autarky f d a := by
  let p : Prepared := (frame f,rows)
  have answer (n : Nat) := fromPrepared_iff (f := f) (p := p) (v := n) (Components.frame_zero f)
  obtain ⟨good,appears,sign,a,model,on⟩ := (answer v).mp seen
  let c := a ∘ RailAlias.rename p.2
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

def step (f : CNF Nat) : CNF Nat :=
  let picked := found f
  let residual := UniformAutarky.erase picked (SeedAutarky.step f)
  if residual.isEmpty then residual else UniformAutarky.erase picked (SingleRail.step f)

/-- When the quotient views permit every model, they decide every unrestricted activation. -/
theorem found_iff_unrestricted {f : CNF Nat} {v : Nat} (good : admits (prepare f) = true)
    (full : ∀ a,Permitted (partition (reduced (prepare f).1 (prepare f).2)) a) :
    v ∈ found f ↔ v ∈ f.vars ∧
      ∃ (s : Bool) (a : Nat → Bool),(frame f).eval a = true ∧ a (rail (v,s)) = true := by
  rw [found_iff]
  constructor
  · rintro ⟨_,seen,sign,a,model,on⟩
    exact ⟨seen,sign,(SingleRail.model_observation_iff (frame f) (fun c => c (rail (v,sign)) = true)).mp
      ⟨a,model.1,on⟩⟩
  · rintro ⟨seen,sign,a,model,on⟩
    obtain ⟨d,contracted,active⟩ :=
      (SingleRail.model_observation_iff (frame f) (fun c => c (rail (v,sign)) = true)).mpr ⟨a,model,on⟩
    exact ⟨good,seen,sign,d,⟨contracted,full d⟩,active⟩

theorem erase_exact {f g : CNF Nat} (subset : g ⊆ f) (a : Nat → Bool) :
    (UniformAutarky.erase (found f) g).eval a = true ↔
      ∃ b : Nat → Bool,g.eval b = true ∧ ∀ v ∉ found f,b v = a v := by
  apply ReciprocalAutarky.erase_covered_exact _ a
  intro v seen
  obtain ⟨d,b,member,within,safe⟩ := found_certificate seen
  have kept : Autarky g d b := fun r hr => safe r (subset hr)
  exact ⟨(d.toList,b),Finset.mem_toList.mpr member,
    fun _ h => List.mem_toFinset.mp (within (Finset.mem_toList.mp h)),by simpa using kept⟩

private theorem old_seed (f : CNF Nat) : (SingleRail.step f).Sublist (SeedAutarky.step f) := by
  have previous := (SingleRail.step_sublist_previous f)
  have seed : (RailAlias.step f).Sublist (SeedAutarky.step f) := by
    rw [RailAlias.step_merge]
    exact UniformAutarky.erase_sublist _ _
  exact previous.trans seed

theorem step_eq (f : CNF Nat) : step f = UniformAutarky.erase (found f) (SingleRail.step f) := by
  change (if (quotientStep f).isEmpty then quotientStep f
    else UniformAutarky.erase (found f) (SingleRail.step f)) = _
  by_cases empty : (quotientStep f).isEmpty = true
  · rw [ite_eq_left empty]
    have sub : (UniformAutarky.erase (found f) (SingleRail.step f)).Sublist (quotientStep f) :=
      (old_seed f).filter _
    have early := List.isEmpty_iff.mp empty
    rw [early] at sub
    exact early.trans (List.eq_nil_iff_forall_not_mem.mpr fun _ h => List.not_mem_nil (sub.subset h)).symm
  · exact ite_eq_right empty

theorem step_sublist_previous (f : CNF Nat) : (step f).Sublist (SingleRail.step f) := by
  rw [step_eq]
  exact UniformAutarky.erase_sublist _ _

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  rw [step_eq,← SingleRail.step_sat f]
  have sub := (old_seed f).trans (SeedAutarky.step_sublist f)
  exact ⟨fun ⟨a,h⟩ => let ⟨b,model,_⟩ := (erase_exact sub.subset a).mp h; ⟨b,model⟩,
    fun ⟨a,h⟩ => ⟨a,(erase_exact sub.subset a).mpr ⟨a,h,fun _ _ => rfl⟩⟩⟩

/-- On this recognizable subclass the first pass alone decides satisfiability. -/
theorem quotient_clears_iff {f : CNF Nat} (good : admits (prepare f) = true)
    (full : ∀ a,Permitted (partition (reduced (prepare f).1 (prepare f).2)) a) : quotientStep f = [] ↔ f.Satisfiable := by
  constructor
  · intro empty
    apply (step_sat f).mp
    have h : step f = [] := by unfold step; change (if (quotientStep f).isEmpty then quotientStep f else _) = _; rw [empty]; rfl
    rw [h]
    exact ⟨fun _ => false,rfl⟩
  · rintro ⟨a,model⟩
    obtain ⟨c,solved,marks⟩ := encode_autarky (model_autarky f a model)
    have on (v : Nat) (hv : v ∈ f.vars) : v ∈ found f :=
      (found_iff_unrestricted good full).mpr ⟨hv,a v,c,(frame_model f c).trans solved,
        (marks (v,a v)).mpr ⟨List.mem_toFinset.mpr hv,rfl⟩⟩
    unfold quotientStep UniformAutarky.erase
    apply List.filter_eq_nil_iff.mpr
    intro r hr keep
    have original := (SeedAutarky.step_sublist f).subset hr
    obtain ⟨l,hl,_⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r original)
    have selected : l.1 ∈ (found f).toFinset :=
      List.mem_toFinset.mpr (on l.1 (CNF.mem_vars.mpr ⟨r,original,l.2,hl⟩))
    exact (UniformAutarky.mem_erase.mp (List.mem_filter.mpr ⟨hr,keep⟩)).2 l hl selected

#print axioms fromPrepared_iff
#print axioms found_certificate
#print axioms found_iff_unrestricted
#print axioms erase_exact
#print axioms step_sublist_previous
#print axioms step_sat
#print axioms quotient_clears_iff

end CanonicalResidual.SeedAutarky.Compact.BitPivot
