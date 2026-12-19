import ResidualSeedAutarkyCompactGuardedRegionsQuery
import ResidualSeedAutarkyCompactFactoredViewsScan

namespace CanonicalResidual.SeedAutarky.Compact.GuardedRegions

open Cslib.Logic.PL
open AutarkyWidth (rail Autarky model_autarky)
open ConditionalHornPairs.Regional (partition partition_eval partition_binary partition_body)
open Paired.RegionalProjection (Bank Prepared buildBank live)
open RailAlias (Moves reduced_eval)

set_option maxRecDepth 24000
set_option maxHeartbeats 7200000

abbrev Route := List Nat × List Bank
abbrev prepare (f : CNF Nat) := SingleRail.prepare f

def route (p : RailAlias.Prepared) : Option Route :=
  if FactoredViews.admits p then
    let g := FactoredViews.quotient p
    let pins := FrozenRails.frozen g
    (attempt (partition (FrozenRails.payloadWith g pins))).map fun qs => (pins,qs.map buildBank)
  else none

def reachable (index : Route) (v : Nat) : Bool :=
  if index.1.contains v then false else index.2.any fun bank => live bank v

def collect (f : CNF Nat) (rows : Moves) (index : Route) : List Nat :=
  f.distinctVars.filter fun v =>
    reachable index (RailAlias.rename rows (rail (v,true))) ||
    reachable index (RailAlias.rename rows (rail (v,false)))

def found (f : CNF Nat) : List Nat :=
  let p := prepare f
  match route p with
  | none => []
  | some index => collect f p.2 index

def quotientStep (f : CNF Nat) : CNF Nat := UniformAutarky.erase (found f) (SeedAutarky.step f)

def step (f : CNF Nat) : CNF Nat :=
  let picked := found f
  let residual := UniformAutarky.erase picked (SeedAutarky.step f)
  if residual.isEmpty then residual else UniformAutarky.erase picked (FactoredViews.step f)

attribute [local irreducible] frame attempt reachable FrozenRails.frozen FrozenRails.payloadWith

theorem route_exact {p : RailAlias.Prepared} {index : Route} (ready : route p = some index) (v : Nat) :
    reachable index v = true ↔
      ∃ a : Nat → Bool,(FactoredViews.quotient p).eval a = true ∧ a v = true := by
  let g := FactoredViews.quotient p
  let pins := FrozenRails.frozen g
  let f := FrozenRails.payloadWith g pins
  have clean : FactoredViews.admits p = true := by
    by_contra no
    simp [route,no] at ready
  have actual : (attempt (partition f)).map (fun qs => (pins,qs.map buildBank)) = some index := by
    simpa only [route,clean,ite_true] using ready
  obtain ⟨qs,compiled,rfl⟩ := Option.map_eq_some_iff.mp actual
  have width : ∀ r ∈ f,r.length ≤ 3 := FrozenRails.payload_width (FactoredViews.quotient_width clean)
  have exactHit : hit qs v = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true := by
    apply (attempt_exact (partition_binary f) (fun r hr => (partition_body f r hr).1) compiled v).trans
    apply exists_congr
    intro a
    rw [CNF.eval_append,Bool.and_eq_true,← partition_eval width]
  apply Iff.trans _ (FrozenRails.model_observation_iff g (fun a => a v = true))
  unfold reachable
  change (if pins.contains v then false else hit qs v) = true ↔
    ∃ a : Nat → Bool,f.eval a = true ∧ (if pins.contains v then false else a v) = true
  by_cases fixed : pins.contains v = true
  · rw [ite_eq_left fixed]
    simp only [ite_eq_left fixed,Bool.false_eq_true,and_false,exists_false]
  · simp only [ite_eq_right fixed]
    exact exactHit

theorem found_iff_unrestricted {f : CNF Nat} {index : Route} (ready : route (prepare f) = some index)
    {v : Nat} : v ∈ found f ↔ v ∈ f.vars ∧
      ∃ (s : Bool) (a : Nat → Bool),(frame f).eval a = true ∧ a (rail (v,s)) = true := by
  let p := prepare f
  have bit (s : Bool) :
      reachable index (RailAlias.rename p.2 (rail (v,s))) = true ↔
        ∃ a : Nat → Bool,(frame f).eval a = true ∧ a (rail (v,s)) = true := by
    apply (route_exact ready _).trans
    exact SingleRail.model_observation_iff (frame f) (fun a => a (rail (v,s)) = true)
  simp only [found,ready,collect,List.mem_filter,CNF.mem_distinctVars,Bool.or_eq_true]
  rw [bit true,bit false]
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨a,model,one⟩ | ⟨a,model,one⟩)
    · exact ⟨true,a,model,one⟩
    · exact ⟨false,a,model,one⟩
  · rintro ⟨s,a,model,one⟩
    cases s
    · exact Or.inr ⟨a,model,one⟩
    · exact Or.inl ⟨a,model,one⟩

theorem found_certificate {f : CNF Nat} {v : Nat} (seen : v ∈ found f) :
    ∃ (d : Finset Nat) (a : Nat → Bool), v ∈ d ∧ d ⊆ (found f).toFinset ∧ Autarky f d a := by
  cases chosen : route (prepare f) with
  | none => simp [found,chosen] at seen
  | some index =>
    obtain ⟨appears,sign,a,model,on⟩ := (found_iff_unrestricted chosen).mp seen
    have compiled : (compile f).eval a = true := (frame_model f a).symm.trans model
    refine ⟨decoded f a,value a,(decoded_mark compiled appears on).1,?_,decode_autarky compiled⟩
    intro x hx
    obtain ⟨present,marked⟩ := Finset.mem_filter.mp hx
    apply List.mem_toFinset.mpr
    apply (found_iff_unrestricted chosen).mpr
    rcases marked with yes | yes
    · exact ⟨List.mem_toFinset.mp present,true,a,model,yes⟩
    · exact ⟨List.mem_toFinset.mp present,false,a,model,yes⟩

theorem erase_exact {f g : CNF Nat} (subset : g ⊆ f) (a : Nat → Bool) :
    (UniformAutarky.erase (found f) g).eval a = true ↔
      ∃ b : Nat → Bool,g.eval b = true ∧ ∀ v ∉ found f,b v = a v := by
  apply ReciprocalAutarky.erase_covered_exact _ a
  intro v seen
  obtain ⟨d,b,member,within,safe⟩ := found_certificate seen
  have kept : Autarky g d b := fun r hr => safe r (subset hr)
  exact ⟨(d.toList,b),Finset.mem_toList.mpr member,
    fun _ h => List.mem_toFinset.mp (within (Finset.mem_toList.mp h)),by simpa using kept⟩

private theorem old_seed (f : CNF Nat) : (FactoredViews.step f).Sublist (SeedAutarky.step f) := by
  have previous := (FactoredViews.step_sublist_previous f).trans ((BitPivot.step_sublist_previous f).trans (SingleRail.step_sublist_previous f))
  have seed : (RailAlias.step f).Sublist (SeedAutarky.step f) := by
    rw [RailAlias.step_merge]
    exact UniformAutarky.erase_sublist _ _
  exact previous.trans seed

theorem step_eq (f : CNF Nat) : step f = UniformAutarky.erase (found f) (FactoredViews.step f) := by
  change (if (quotientStep f).isEmpty then quotientStep f
    else UniformAutarky.erase (found f) (FactoredViews.step f)) = _
  by_cases empty : (quotientStep f).isEmpty = true
  · rw [ite_eq_left empty]
    have sub : (UniformAutarky.erase (found f) (FactoredViews.step f)).Sublist (quotientStep f) :=
      (old_seed f).filter _
    have early := List.isEmpty_iff.mp empty
    rw [early] at sub
    exact early.trans (List.eq_nil_iff_forall_not_mem.mpr fun _ h => List.not_mem_nil (sub.subset h)).symm
  · exact ite_eq_right empty

theorem step_sublist_previous (f : CNF Nat) : (step f).Sublist (FactoredViews.step f) := by
  rw [step_eq]
  exact UniformAutarky.erase_sublist _ _

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  rw [step_eq,← FactoredViews.step_sat f]
  have sub := (old_seed f).trans (SeedAutarky.step_sublist f)
  exact ⟨fun ⟨a,h⟩ => let ⟨b,model,_⟩ := (erase_exact sub.subset a).mp h; ⟨b,model⟩,
    fun ⟨a,h⟩ => ⟨a,(erase_exact sub.subset a).mpr ⟨a,h,fun _ _ => rfl⟩⟩⟩

theorem guarded_clears_iff {f : CNF Nat} {index : Route} (ready : route (prepare f) = some index) :
    quotientStep f = [] ↔ f.Satisfiable := by
  constructor
  · intro empty
    apply (step_sat f).mp
    have h : step f = [] := by unfold step; change (if (quotientStep f).isEmpty then quotientStep f else _) = _; rw [empty]; rfl
    rw [h]
    exact ⟨fun _ => false,rfl⟩
  · rintro ⟨a,model⟩
    obtain ⟨c,solved,marks⟩ := encode_autarky (model_autarky f a model)
    have on (v : Nat) (hv : v ∈ f.vars) : v ∈ found f :=
      (found_iff_unrestricted ready).mpr ⟨hv,a v,c,(frame_model f c).trans solved,
        (marks (v,a v)).mpr ⟨List.mem_toFinset.mpr hv,rfl⟩⟩
    unfold quotientStep UniformAutarky.erase
    apply List.filter_eq_nil_iff.mpr
    intro r hr keep
    have original := (SeedAutarky.step_sublist f).subset hr
    obtain ⟨l,hl,_⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r original)
    have selected : l.1 ∈ (found f).toFinset :=
      List.mem_toFinset.mpr (on l.1 (CNF.mem_vars.mpr ⟨r,original,l.2,hl⟩))
    exact (UniformAutarky.mem_erase.mp (List.mem_filter.mpr ⟨hr,keep⟩)).2 l hl selected

#print axioms route_exact
#print axioms found_iff_unrestricted
#print axioms found_certificate
#print axioms erase_exact
#print axioms step_sublist_previous
#print axioms step_sat
#print axioms guarded_clears_iff

end CanonicalResidual.SeedAutarky.Compact.GuardedRegions
