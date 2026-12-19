import ResidualSeedAutarkyCompactFactoredViews
import ResidualSeedAutarkyCompactBitPivotScan

namespace CanonicalResidual.SeedAutarky.Compact.FactoredViews

open Cslib.Logic.PL
open AutarkyWidth (rail Autarky model_autarky)
open RailAlias (Prepared Moves reduced reduced_width reduced_eval)

set_option maxRecDepth 22000
set_option maxHeartbeats 6600000

abbrev prepare (f : CNF Nat) := SingleRail.prepare f
abbrev admits := BitPivot.admits

def quotient (p : Prepared) : CNF Nat := reduced p.1 p.2

def collect (f : CNF Nat) (rows : Moves) (index : Index) : List Nat :=
  f.distinctVars.filter fun v =>
    active index (RailAlias.rename rows (rail (v,true))) ||
    active index (RailAlias.rename rows (rail (v,false)))

def fromPrepared (f : CNF Nat) (p : Prepared) : List Nat :=
  if admits p then collect f p.2 (build (quotient p)) else []

def found (f : CNF Nat) : List Nat := fromPrepared f (prepare f)

def quotientStep (f : CNF Nat) : CNF Nat := UniformAutarky.erase (found f) (SeedAutarky.step f)

def step (f : CNF Nat) : CNF Nat :=
  let picked := found f
  let residual := UniformAutarky.erase picked (SeedAutarky.step f)
  if residual.isEmpty then residual else UniformAutarky.erase picked (BitPivot.step f)

attribute [local irreducible] frame reduced SingleRail.moves build active

theorem quotient_width {p : Prepared} (good : admits p = true) : ∀ r ∈ quotient p,r.length ≤ 3 := by
  have input : ∀ r ∈ p.1,r.length ≤ 3 := by
    have wide : Paired.CoverSearch.widthThree p.1 = true := good
    simpa only [Paired.CoverSearch.widthThree,List.all_eq_true,decide_eq_true_eq] using wide
  exact reduced_width input p.2

theorem fromPrepared_iff {f : CNF Nat} {p : Prepared} {v : Nat} :
    v ∈ fromPrepared f p ↔ admits p = true ∧ v ∈ f.vars ∧
      ∃ sign : Bool,active (build (quotient p)) (RailAlias.rename p.2 (rail (v,sign))) = true := by
  by_cases good : admits p = true
  · simp only [fromPrepared,good,ite_true,collect,List.mem_filter,CNF.mem_distinctVars,
      Bool.or_eq_true,true_and]
    constructor
    · rintro ⟨inside,h | h⟩
      · exact ⟨inside,true,h⟩
      · exact ⟨inside,false,h⟩
    · rintro ⟨inside,s,h⟩
      refine ⟨inside,?_⟩
      cases s
      · exact Or.inr h
      · exact Or.inl h
  · simp [fromPrepared,good]

theorem found_iff {f : CNF Nat} {v : Nat} :
    v ∈ found f ↔ admits (prepare f) = true ∧ v ∈ f.vars ∧
      ∃ sign : Bool,active (build (quotient (prepare f)))
        (RailAlias.rename (prepare f).2 (rail (v,sign))) = true := fromPrepared_iff

theorem found_certificate {f : CNF Nat} {v : Nat} (seen : v ∈ found f) :
    ∃ (d : Finset Nat) (a : Nat → Bool), v ∈ d ∧ d ⊆ (found f).toFinset ∧ Autarky f d a := by
  let p := prepare f
  obtain ⟨good,appears,sign,on⟩ := found_iff.mp seen
  have zero : (quotient p).eval (fun _ => false) = true :=
    (reduced_eval p.1 p.2 _).trans (Components.frame_zero f)
  obtain ⟨a,model,yes,support⟩ := active_witness (quotient_width good) zero on
  let c := a ∘ RailAlias.rename p.2
  have solved : (frame f).eval c = true := (reduced_eval p.1 p.2 a).symm.trans model
  have compiled : (compile f).eval c = true := (frame_model f c).symm.trans solved
  refine ⟨decoded f c,value c,(decoded_mark compiled appears yes).1,?_,decode_autarky compiled⟩
  intro x hx
  obtain ⟨present,marked⟩ := Finset.mem_filter.mp hx
  apply List.mem_toFinset.mpr
  apply found_iff.mpr
  rcases marked with yes | yes
  · exact ⟨good,List.mem_toFinset.mp present,true,support _ yes⟩
  · exact ⟨good,List.mem_toFinset.mp present,false,support _ yes⟩

theorem found_iff_unrestricted {f : CNF Nat} {v : Nat} (good : admits (prepare f) = true)
    (full : Full (quotient (prepare f))) :
    v ∈ found f ↔ v ∈ f.vars ∧
      ∃ (s : Bool) (a : Nat → Bool),(frame f).eval a = true ∧ a (rail (v,s)) = true := by
  let p := prepare f
  have zero : (quotient p).eval (fun _ => false) = true :=
    (reduced_eval p.1 p.2 _).trans (Components.frame_zero f)
  rw [found_iff]
  constructor
  · rintro ⟨_,seen,sign,on⟩
    obtain ⟨a,model,marked,_⟩ := active_witness (quotient_width good) zero on
    exact ⟨seen,sign,(SingleRail.model_observation_iff (frame f) (fun c => c (rail (v,sign)) = true)).mp
      ⟨a,model,marked⟩⟩
  · rintro ⟨seen,sign,a,model,on⟩
    obtain ⟨d,contracted,marked⟩ :=
      (SingleRail.model_observation_iff (frame f) (fun c => c (rail (v,sign)) = true)).mpr ⟨a,model,on⟩
    exact ⟨good,seen,sign,active_of_full (quotient_width good) zero full contracted marked⟩

theorem erase_exact {f g : CNF Nat} (subset : g ⊆ f) (a : Nat → Bool) :
    (UniformAutarky.erase (found f) g).eval a = true ↔
      ∃ b : Nat → Bool,g.eval b = true ∧ ∀ v ∉ found f,b v = a v := by
  apply ReciprocalAutarky.erase_covered_exact _ a
  intro v seen
  obtain ⟨d,b,member,within,safe⟩ := found_certificate seen
  have kept : Autarky g d b := fun r hr => safe r (subset hr)
  exact ⟨(d.toList,b),Finset.mem_toList.mpr member,
    fun _ h => List.mem_toFinset.mp (within (Finset.mem_toList.mp h)),by simpa using kept⟩

private theorem old_seed (f : CNF Nat) : (BitPivot.step f).Sublist (SeedAutarky.step f) := by
  have previous := (BitPivot.step_sublist_previous f).trans (SingleRail.step_sublist_previous f)
  have seed : (RailAlias.step f).Sublist (SeedAutarky.step f) := by
    rw [RailAlias.step_merge]
    exact UniformAutarky.erase_sublist _ _
  exact previous.trans seed

theorem step_eq (f : CNF Nat) : step f = UniformAutarky.erase (found f) (BitPivot.step f) := by
  change (if (quotientStep f).isEmpty then quotientStep f
    else UniformAutarky.erase (found f) (BitPivot.step f)) = _
  by_cases empty : (quotientStep f).isEmpty = true
  · rw [ite_eq_left empty]
    have sub : (UniformAutarky.erase (found f) (BitPivot.step f)).Sublist (quotientStep f) :=
      (old_seed f).filter _
    have early := List.isEmpty_iff.mp empty
    rw [early] at sub
    exact early.trans (List.eq_nil_iff_forall_not_mem.mpr fun _ h => List.not_mem_nil (sub.subset h)).symm
  · exact ite_eq_right empty

theorem step_sublist_previous (f : CNF Nat) : (step f).Sublist (BitPivot.step f) := by
  rw [step_eq]
  exact UniformAutarky.erase_sublist _ _

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  rw [step_eq,← BitPivot.step_sat f]
  have sub := (old_seed f).trans (SeedAutarky.step_sublist f)
  exact ⟨fun ⟨a,h⟩ => let ⟨b,model,_⟩ := (erase_exact sub.subset a).mp h; ⟨b,model⟩,
    fun ⟨a,h⟩ => ⟨a,(erase_exact sub.subset a).mpr ⟨a,h,fun _ _ => rfl⟩⟩⟩

/-- On this recognizable subclass the first pass alone decides satisfiability. -/
theorem quotient_clears_iff {f : CNF Nat} (good : admits (prepare f) = true)
    (full : Full (quotient (prepare f))) : quotientStep f = [] ↔ f.Satisfiable := by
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

end CanonicalResidual.SeedAutarky.Compact.FactoredViews
