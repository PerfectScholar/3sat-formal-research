import ResidualHornSharedProductFactoredTransversalTriangleParityDecision

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineClauseVolume (Query Covered worlds mem_worlds)
open ConditionalMass (surviving)
open OverlapPeel (Uses)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods (linear)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scopes localState affine_closed ordinary_closed)
open scoped BigOperators

local notation "extendBits" => AffineClauseVolume.extend

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev Four (α : Type) := (α × α) × (α × α)
abbrev DualProfile := Four Nat × Nat

def twoSliceFraction (q : Query) (e f : Eqn) : Option Ratio :=
  let board := e :: f :: q.1
  if XORSAT.solve board then
    (rankedSurvival (board,q.2)).map fun r => (r.1,relativeDenominator q.1 [e,f] * r.2)
  else some (0,1)

theorem two_slice_fraction_exact {q : Query} {s : Finset Nat} {e f : Eqn} {r : Ratio}
    (affine : Covered s q.1) (uses : Uses s q.2)
    (seenE : ∀ v ∈ e.vars,v ∈ s) (seenF : ∀ v ∈ f.vars,v ∈ s)
    (hit : twoSliceFraction q e f = some r) :
    0 < r.2 ∧ r.1 * (worlds s q.1).card = r.2 * (surviving s (e::f::q.1) q.2).card := by
  by_cases live : XORSAT.solve (e::f::q.1) = true
  · have found : (rankedSurvival (e::f::q.1,q.2)).map
        (fun v => (v.1,relativeDenominator q.1 [e,f] * v.2)) = some r := by
      simpa only [twoSliceFraction,live,ite_true] using hit
    obtain ⟨v,known,rfl⟩ := Option.map_eq_some_iff.mp found
    have extra : Covered s ([e,f] : Equations) :=
      DenialRank.covered_prepend (DenialRank.covered_prepend (by intro _ h; contradiction) seenF) seenE
    have ⟨pos,eq⟩ := ranked_survival_exact (q := (e::f::q.1,q.2))
      (DenialRank.covered_prepend (DenialRank.covered_prepend affine seenF) seenE) uses known
    have gain : relativeDenominator q.1 [e,f] * (worlds s (e::f::q.1)).card = (worlds s q.1).card :=
      DenialRank.rank_volume affine extra
        (show XORSAT.Satisfiable (e::f::q.1) from (XORSAT.solve_eq_true_iff _).mp live)
    refine ⟨Nat.mul_pos (by unfold relativeDenominator; positivity) pos,?_⟩
    dsimp only
    rw [← gain,Nat.mul_left_comm v.1,Nat.mul_assoc,eq]
  · have eq : (0,1) = r := by simpa [twoSliceFraction,live] using hit
    subst r
    have empty : surviving s (e::f::q.1) q.2 = ∅ := by
      ext a
      simp only [surviving,Finset.mem_filter,mem_worlds,Finset.notMem_empty,iff_false]
      exact fun yes => live ((XORSAT.solve_eq_true_iff _).mpr ⟨_,yes.1⟩)
    simp [empty]

private theorem two_surviving_slice (q : Query) (s : Finset Nat) (e f : Eqn) :
    surviving s (e::f::q.1) q.2 =
      (surviving s q.1 q.2).filter (fun a =>
        linear e.vars (extendBits s a) = e.rhs ∧ linear f.vars (extendBits s a) = f.rhs) := by
  ext a
  simp only [surviving,Finset.mem_filter,mem_worlds,AffineSystem.Holds,List.forall_mem_cons]
  change ((linear e.vars (extendBits s a) = e.rhs ∧ linear f.vars (extendBits s a) = f.rhs ∧
    q.1.Holds (extendBits s a)) ∧ q.2.eval (extendBits s a) = true) ↔
    (q.1.Holds (extendBits s a) ∧ q.2.eval (extendBits s a) = true) ∧
      linear e.vars (extendBits s a) = e.rhs ∧ linear f.vars (extendBits s a) = f.rhs
  tauto

def normalizeDual (a b c d : Ratio) : DualProfile :=
  let v₀ := a.2 * b.2
  let v₁ := c.2 * d.2
  (((a.1*b.2*v₁,b.1*a.2*v₁),(c.1*d.2*v₀,d.1*c.2*v₀)),v₀*v₁)

def dualPhaseProfile (q : Query) (u v : Names) : Option DualProfile :=
  (twoSliceFraction q ⟨u,false⟩ ⟨v,false⟩).bind fun a =>
    (twoSliceFraction q ⟨u,false⟩ ⟨v,true⟩).bind fun b =>
      (twoSliceFraction q ⟨u,true⟩ ⟨v,false⟩).bind fun c =>
        (twoSliceFraction q ⟨u,true⟩ ⟨v,true⟩).map (normalizeDual a b c)

def selectedParity (u v : Names) (a b : Bool) : Names :=
  (if a then u else []) ++ (if b then v else [])

private theorem linear_select (u v : Names) (a b : Bool) (assign : Nat → Bool) :
    linear (selectedParity u v a b) assign =
      (if a then linear u assign else false) + (if b then linear v assign else false) := by
  cases a <;> cases b <;> simp [selectedParity,linear,List.sum_append] <;> rfl

def dualWeight (p : DualProfile) (a b : Bool) : Int :=
  (p.1.1.1 : Int) + paritySign b * p.1.1.2 +
    paritySign a * p.1.2.1 + paritySign a * paritySign b * p.1.2.2

private theorem moment_by_phases {α : Type} (xs : Finset α) (u v : α → Bool) (a b : Bool) :
    parityMoment xs (fun z => (if a then u z else false) + (if b then v z else false)) =
      ((xs.filter fun z => u z = false ∧ v z = false).card : Int) +
      paritySign b * (xs.filter fun z => u z = false ∧ v z = true).card +
      paritySign a * (xs.filter fun z => u z = true ∧ v z = false).card +
      paritySign a * paritySign b * (xs.filter fun z => u z = true ∧ v z = true).card := by
  classical
  have count (x y : Bool) :
      ((xs.filter fun z => u z = x ∧ v z = y).card : Int) =
        ∑ z ∈ xs, if u z = x ∧ v z = y then (1 : Int) else 0 := by
    rw [← Finset.sum_filter]; simp
  simp only [parityMoment,count,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  cases u z <;> cases v z <;> cases a <;> cases b <;> decide

theorem dual_phase_profile_exact {q : Query} {s : Finset Nat} {u v : Names} {p : DualProfile}
    (affine : Covered s q.1) (uses : Uses s q.2)
    (seenU : ∀ x ∈ u,x ∈ s) (seenV : ∀ x ∈ v,x ∈ s)
    (hit : dualPhaseProfile q u v = some p) :
    0 < p.2 ∧ ∀ a b, dualWeight p a b * (worlds s q.1).card = (p.2 : Int) *
      parityMoment (surviving s q.1 q.2) (fun x => linear (selectedParity u v a b) (extendBits s x)) := by
  obtain ⟨r₀,h₀,t₀⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r₁,h₁,t₁⟩ := Option.bind_eq_some_iff.mp t₀
  obtain ⟨r₂,h₂,t₂⟩ := Option.bind_eq_some_iff.mp t₁
  obtain ⟨r₃,h₃,rfl⟩ := Option.map_eq_some_iff.mp t₂
  have law {a b : Bool} {r : Ratio} (h : twoSliceFraction q ⟨u,a⟩ ⟨v,b⟩ = some r) :
      0 < r.2 ∧ (r.1 : Int) * (worlds s q.1).card =
        (r.2 : Int) * ((surviving s q.1 q.2).filter
          (fun x => linear u (extendBits s x) = a ∧ linear v (extendBits s x) = b)).card := by
    have ⟨pos,eq⟩ := two_slice_fraction_exact affine uses seenU seenV h
    rw [two_surviving_slice] at eq
    exact ⟨pos,by exact_mod_cast eq⟩
  obtain ⟨p₀,e₀⟩ := law h₀
  obtain ⟨p₁,e₁⟩ := law h₁
  obtain ⟨p₂,e₂⟩ := law h₂
  obtain ⟨p₃,e₃⟩ := law h₃
  refine ⟨Nat.mul_pos (Nat.mul_pos p₀ p₁) (Nat.mul_pos p₂ p₃),?_⟩
  intro a b
  simp only [linear_select,moment_by_phases,normalizeDual,dualWeight,Nat.cast_mul]
  linear_combination ((r₁.2 : Int)*r₂.2*r₃.2)*e₀ +
    (paritySign b*(r₀.2 : Int)*r₂.2*r₃.2)*e₁ +
    (paritySign a*(r₀.2 : Int)*r₁.2*r₃.2)*e₂ +
    (paritySign a*paritySign b*(r₀.2 : Int)*r₁.2*r₂.2)*e₃

theorem joint_character_count {α : Type} (xs : Finset α) (u v : α → Bool) (a b : Bool) :
    (4 : Int) * (xs.filter fun z => u z = a ∧ v z = b).card =
      parityMoment xs (fun _ => false) + paritySign a * parityMoment xs u +
        paritySign b * parityMoment xs v +
        paritySign a * paritySign b * parityMoment xs (fun z => u z + v z) := by
  classical
  calc
    _ = ∑ z ∈ xs.filter (fun z => u z = a ∧ v z = b), (4 : Int) := by simp [mul_comm]
    _ = ∑ z ∈ xs, if u z = a ∧ v z = b then (4 : Int) else 0 := Finset.sum_filter ..
    _ = ∑ z ∈ xs, (paritySign false + paritySign a * paritySign (u z) +
          paritySign b * paritySign (v z) + paritySign a * paritySign b * paritySign (u z + v z)) := by
      apply Finset.sum_congr rfl
      intro z _
      cases a <;> cases b <;> cases u z <;> cases v z <;> decide
    _ = _ := by simp only [parityMoment,Finset.sum_add_distrib,Finset.mul_sum]

def dualMomentProduct (ps : List DualProfile) (a b : Bool) : Int :=
  (ps.map fun p => dualWeight p a b).prod

def dualBlend (a b : Bool) (ps : List DualProfile) : Ratio :=
  let total := dualMomentProduct ps false false
  let first := dualMomentProduct ps true false
  let second := dualMomentProduct ps false true
  let both := dualMomentProduct ps true true
  ((total + paritySign a * first + paritySign b * second + paritySign a * paritySign b * both).natAbs,
    4*(ps.map Prod.snd).prod)

def dualParityProfiles (q : Query) (u v : Names) : List (Option DualProfile) :=
  (scopes q).map fun ns => dualPhaseProfile (localState q ns) (u.filter ns.contains) (v.filter ns.contains)

def emptyDualProfile : DualProfile := (((0,0),(0,0)),1)

def dualParityBlend (q : Query) (e f : Eqn) : Option Ratio :=
  if XORSAT.solve q.1 then
    if q.2.contains [] then some (0,1)
    else
      let ps := dualParityProfiles q e.vars f.vars
      if ps.all Option.isSome then some (dualBlend e.rhs f.rhs (ps.map (·.getD emptyDualProfile))) else none
  else none

private theorem product_den_positive (ps : List DualProfile)
    (pos : ∀ p ∈ ps,0 < p.2) : 0 < (ps.map Prod.snd).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact Nat.mul_pos (pos p List.mem_cons_self) (ih fun r hr => pos r (List.mem_cons_of_mem _ hr))

private theorem selected_covered {q : Query} {u v : Names} (cu : RegionCovered q u) (cv : RegionCovered q v)
    (a b : Bool) : RegionCovered q (selectedParity u v a b) := by
  intro x hx
  cases a <;> cases b <;> simp [selectedParity] at hx
  · exact cv x hx
  · exact cu x hx
  · exact hx.elim (cu x) (cv x)

private theorem filter_selected (u v ns : Names) (a b : Bool) :
    selectedParity (u.filter ns.contains) (v.filter ns.contains) a b =
      (selectedParity u v a b).filter ns.contains := by
  cases a <;> cases b <;> simp [selectedParity,List.filter_append]

private theorem dual_blend_exact_of_profiles {q : Query} {s : Finset Nat} (e f : Eqn)
    (affine : Covered s q.1) (uses : Uses s q.2)
    (coverE : RegionCovered q e.vars) (coverF : RegionCovered q f.vars)
    (live : XORSAT.Satisfiable q.1) (noEmpty : [] ∉ q.2)
    (all : (dualParityProfiles q e.vars f.vars).all Option.isSome = true) :
    let r := dualBlend e.rhs f.rhs ((dualParityProfiles q e.vars f.vars).map (·.getD emptyDualProfile))
    0 < r.2 ∧ r.1 * (worlds s q.1).card = r.2 * (surviving s (e::f::q.1) q.2).card := by
  classical
  let p ns := (dualPhaseProfile (localState q ns)
    (e.vars.filter ns.contains) (f.vars.filter ns.contains)).getD emptyDualProfile
  let w (i : Names) := (worlds i.toFinset (localState q i).1).card
  let moment (a b : Bool) (i : Names) := parityMoment
    (counted true (localState q i) i.toFinset) (fun x =>
      localParity i (selectedParity e.vars f.vars a b) (extendBits i.toFinset x))
  let whole (a b : Bool) := parityMoment (counted true q s)
    (fun x => linear (selectedParity e.vars f.vars a b) (extendBits s x))
  let d := ((scopes q).map (fun ns => (p ns).2)).prod
  let stat (a b : Bool) := ((scopes q).map (fun ns => dualWeight (p ns) a b)).prod
  have each (ns : Names) (here : ns ∈ scopes q) :
      0 < (p ns).2 ∧ ∀ a b, dualWeight (p ns) a b * w ns =
        ((p ns).2 : Int) * moment a b ns := by
    have entry := List.all_eq_true.mp all _ (List.mem_map_of_mem (f := fun i =>
      dualPhaseProfile (localState q i) (e.vars.filter i.contains) (f.vars.filter i.contains)) here)
    obtain ⟨value,known⟩ := Option.isSome_iff_exists.mp entry
    have book : Covered ns.toFinset (localState q ns).1 :=
      fun r hr x hx => List.mem_toFinset.mpr (affine_closed here hr hx)
    have names : Uses ns.toFinset (localState q ns).2 :=
      fun c hc l hl => List.mem_toFinset.mpr (ordinary_closed here hc l hl)
    have reads (vs : Names) : ∀ x ∈ vs.filter ns.contains,x ∈ ns.toFinset :=
      fun x hx => List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
    simpa [p,known,w,moment,counted,localParity,filter_selected] using
      dual_phase_profile_exact book names (reads e.vars) (reads f.vars) known
  have pos : 0 < d := by
    have h := product_den_positive ((scopes q).map p) (by
      intro value used
      obtain ⟨ns,here,rfl⟩ := List.mem_map.mp used
      exact (each ns here).1)
    simpa only [List.map_map,Function.comp_def,d] using h
  have listed {M : Type} [CommMonoid M] (g : Names → M) :
      (∏ i : Part q,g i.val) = ((scopes q).map g).prod := by
    rw [Finset.prod_coe_sort,List.prod_toFinset g (scopes_nodup q)]
  have scaled (a b : Bool) : stat a b * (worlds s q.1).card = (d : Int) * whole a b := by
    change _ * ((counted false q s).card : Int) = _
    rw [factor_card affine uses live noEmpty]
    push_cast
    unfold stat whole
    rw [← listed (fun ns => dualWeight (p ns) a b),
      factor_parity_moment affine uses live noEmpty (selected_covered coverE coverF a b)]
    change (∏ i : Part q,dualWeight (p i.val) a b) *
        ((freeFactor q s : Int) * ∏ i : Part q,(w i.val : Int)) =
      (d : Int) * ((freeFactor q s : Int) * ∏ i : Part q,moment a b i.val)
    calc
      _ = (freeFactor q s : Int) * ∏ i : Part q,dualWeight (p i.val) a b * (w i.val : Int) := by
        rw [Finset.prod_mul_distrib]; ring
      _ = (freeFactor q s : Int) * ∏ i : Part q,((p i.val).2 : Int) * moment a b i.val := by
        congr 1
        exact Finset.prod_congr rfl fun i _ => (each i.val (List.mem_toFinset.mp i.property)).2 a b
      _ = _ := by
        rw [Finset.prod_mul_distrib,← Nat.cast_prod,listed (fun ns => (p ns).2)]
        ring
  have relation : (4 : Int) * (surviving s (e::f::q.1) q.2).card =
      whole false false + paritySign e.rhs * whole true false +
        paritySign f.rhs * whole false true + paritySign e.rhs * paritySign f.rhs * whole true true := by
    rw [two_surviving_slice]
    unfold whole
    have left (b : Bool) : false + b = b := by cases b <;> rfl
    have right (b : Bool) : b + false = b := by cases b <;> rfl
    simpa only [linear_select,ite_true,ite_false,Bool.false_eq_true,left,right,counted]
      using joint_character_count (surviving s q.1 q.2)
        (fun x => linear e.vars (extendBits s x)) (fun x => linear f.vars (extendBits s x)) e.rhs f.rhs
  let combined := stat false false + paritySign e.rhs * stat true false +
    paritySign f.rhs * stat false true + paritySign e.rhs * paritySign f.rhs * stat true true
  have count : combined * (worlds s q.1).card =
      ((4*d : Nat) : Int) * (surviving s (e::f::q.1) q.2).card := by
    unfold combined
    rw [add_mul,add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc,
      scaled false false,scaled true false,scaled false true,scaled true true]
    push_cast
    linear_combination -(d : Int) * relation
  simp only [dualParityProfiles,dualBlend,dualMomentProduct,List.map_map,Function.comp_def]
  change 0 < 4*d ∧ combined.natAbs*(worlds s q.1).card =
    4*d*(surviving s (e::f::q.1) q.2).card
  refine ⟨by positivity,?_⟩
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs count

theorem dual_parity_blend_exact {q : Query} {s : Finset Nat} {e f : Eqn} {r : Ratio}
    (affine : Covered s q.1) (uses : Uses s q.2)
    (coverE : RegionCovered q e.vars) (coverF : RegionCovered q f.vars)
    (hit : dualParityBlend q e f = some r) :
    0 < r.2 ∧ r.1 * (worlds s q.1).card = r.2 * (surviving s (e::f::q.1) q.2).card := by
  by_cases live : XORSAT.solve q.1 = true
  · by_cases empty : [] ∈ q.2
    · have same : (0,1) = r := by simpa [dualParityBlend,live,empty] using hit
      subst r
      have impossible : surviving s (e::f::q.1) q.2 = ∅ := by
        ext a
        simp only [surviving,Finset.mem_filter,Finset.notMem_empty,iff_false]
        intro h
        simpa using (CNF.eval_eq_true_iff ..).mp h.2 [] empty
      simp [impossible]
    · by_cases all : (dualParityProfiles q e.vars f.vars).all Option.isSome = true
      · have same : dualBlend e.rhs f.rhs
          ((dualParityProfiles q e.vars f.vars).map (·.getD emptyDualProfile)) = r := by
          simpa [dualParityBlend,live,empty,all] using hit
        subst r
        exact dual_blend_exact_of_profiles e f affine uses coverE coverF
          ((XORSAT.solve_eq_true_iff _).mp live) empty all
      · simp [dualParityBlend,live,empty,all] at hit
  · simp [dualParityBlend,live] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
