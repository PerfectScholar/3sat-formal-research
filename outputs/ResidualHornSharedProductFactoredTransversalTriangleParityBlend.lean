import ResidualHornSharedProductFactoredTransversalTriangleParityMass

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
  (scopes scaffold rowSupport localState affine_closed ordinary_closed)
open scoped BigOperators

local notation "extendBits" => AffineClauseVolume.extend

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

def sliceFraction (q : Query) (e : Eqn) : Option Ratio :=
  let board := e :: q.1
  if XORSAT.solve board then
    (rankedSurvival (board,q.2)).map fun r => (r.1,relativeDenominator q.1 [e] * r.2)
  else some (0,1)

theorem slice_fraction_exact {q : Query} {s : Finset Nat} {e : Eqn} {r : Ratio}
    (affine : Covered s q.1) (uses : Uses s q.2) (seen : ∀ v ∈ e.vars,v ∈ s)
    (hit : sliceFraction q e = some r) :
    0 < r.2 ∧ r.1 * (worlds s q.1).card = r.2 * (surviving s (e::q.1) q.2).card := by
  by_cases live : XORSAT.solve (e::q.1) = true
  · have found : (rankedSurvival (e::q.1,q.2)).map
        (fun v => (v.1,relativeDenominator q.1 [e] * v.2)) = some r := by
      simpa only [sliceFraction,live,ite_true] using hit
    obtain ⟨v,known,rfl⟩ := Option.map_eq_some_iff.mp found
    have ⟨pos,eq⟩ := ranked_survival_exact (q := (e::q.1,q.2))
      (DenialRank.covered_prepend affine seen) uses known
    have gain : relativeDenominator q.1 [e] * (worlds s (e::q.1)).card = (worlds s q.1).card :=
      DenialRank.rank_volume affine (fun d hd => List.mem_singleton.mp hd ▸ seen)
        (show XORSAT.Satisfiable (e::q.1) from (XORSAT.solve_eq_true_iff _).mp live)
    refine ⟨Nat.mul_pos (by unfold relativeDenominator; positivity) pos,?_⟩
    dsimp only
    rw [← gain,Nat.mul_left_comm v.1,Nat.mul_assoc,eq]
  · have eq : (0,1) = r := by simpa [sliceFraction,live] using hit
    subst r
    have empty : surviving s (e::q.1) q.2 = ∅ := by
      ext a
      simp only [surviving,Finset.mem_filter,mem_worlds,Finset.notMem_empty,iff_false]
      exact fun yes => live ((XORSAT.solve_eq_true_iff _).mpr ⟨_,yes.1⟩)
    simp [empty]

def normalizeProfile (even odd : Ratio) : ParityProfile :=
  ((even.1*odd.2,odd.1*even.2),even.2*odd.2)

def phaseProfile (q : Query) (vs : Names) : Option ParityProfile :=
  (sliceFraction q ⟨vs,false⟩).bind fun even =>
    (sliceFraction q ⟨vs,true⟩).map (normalizeProfile even)

private theorem surviving_slice (q : Query) (s : Finset Nat) (e : Eqn) :
    surviving s (e::q.1) q.2 =
      (surviving s q.1 q.2).filter (fun a => linear e.vars (extendBits s a) = e.rhs) := by
  ext a
  simp only [surviving,Finset.mem_filter,mem_worlds,AffineSystem.Holds,List.forall_mem_cons]
  change ((linear e.vars (extendBits s a) = e.rhs ∧ q.1.Holds (extendBits s a)) ∧
    q.2.eval (extendBits s a) = true) ↔
    (q.1.Holds (extendBits s a) ∧ q.2.eval (extendBits s a) = true) ∧
      linear e.vars (extendBits s a) = e.rhs
  tauto

def profileTotal (p : ParityProfile) : Int := (p.1.1 : Int) + p.1.2

def profileSigned (p : ParityProfile) : Int := (p.1.1 : Int) - p.1.2

theorem phase_profile_exact {q : Query} {s : Finset Nat} {vs : Names} {p : ParityProfile}
    (affine : Covered s q.1) (uses : Uses s q.2) (seen : ∀ v ∈ vs,v ∈ s)
    (hit : phaseProfile q vs = some p) :
    0 < p.2 ∧
    profileTotal p * (worlds s q.1).card = (p.2 : Int) * (surviving s q.1 q.2).card ∧
    profileSigned p * (worlds s q.1).card = (p.2 : Int) *
      parityMoment (surviving s q.1 q.2) (fun a => linear vs (extendBits s a)) := by
  obtain ⟨e,even,tail⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨o,odd,rfl⟩ := Option.map_eq_some_iff.mp tail
  have ⟨ep,el⟩ := slice_fraction_exact affine uses seen even
  have ⟨op,ol⟩ := slice_fraction_exact affine uses seen odd
  rw [surviving_slice] at el ol
  have ⟨total,signed⟩ := component_card_and_moment (surviving s q.1 q.2) (fun a => linear vs (extendBits s a))
  let w := (worlds s q.1).card
  have eLaw : ((e.1*o.2 : Nat) : Int) * w =
      ((e.2*o.2 : Nat) : Int) *
        ((surviving s q.1 q.2).filter (fun a => linear vs (extendBits s a) = false)).card := by
    exact_mod_cast (show (e.1*o.2)*w = _ by
      rw [Nat.mul_right_comm e.1,el,Nat.mul_right_comm e.2])
  have oLaw : ((o.1*e.2 : Nat) : Int) * w =
      ((e.2*o.2 : Nat) : Int) *
        ((surviving s q.1 q.2).filter (fun a => linear vs (extendBits s a) = true)).card := by
    exact_mod_cast (show (o.1*e.2)*w = _ by
      rw [Nat.mul_right_comm o.1,ol,Nat.mul_right_comm o.2,Nat.mul_comm o.2 e.2])
  refine ⟨Nat.mul_pos ep op,?_,?_⟩
  · change ((e.1*o.2 : Nat) + ((o.1*e.2 : Nat) : Int)) * w =
      ((e.2*o.2 : Nat) : Int) * (surviving s q.1 q.2).card
    rw [add_mul,eLaw,oLaw,← mul_add,← total]
  · change (((e.1*o.2 : Nat) : Int) - ((o.1*e.2 : Nat) : Int)) * w =
      ((e.2*o.2 : Nat) : Int) * parityMoment (surviving s q.1 q.2) (fun a => linear vs (extendBits s a))
    rw [sub_mul,eLaw,oLaw,← mul_sub,← signed]

def blend (b : Bool) (ps : List ParityProfile) : Ratio :=
  (((ps.map profileTotal).prod + paritySign b * (ps.map profileSigned).prod).natAbs,
    2*(ps.map Prod.snd).prod)

def parityProfiles (q : Query) (vs : Names) : List (Option ParityProfile) :=
  (scopes q).map fun ns => phaseProfile (localState q ns) (vs.filter ns.contains)

def parityBlend (q : Query) (e : Eqn) : Option Ratio :=
  if XORSAT.solve q.1 then
    if q.2.contains [] then some (0,1)
    else
      let ps := parityProfiles q e.vars
      if ps.all Option.isSome then some (blend e.rhs (ps.map (·.getD ((0,0),1)))) else none
  else none

private theorem profiles_den_positive (ps : List ParityProfile)
    (pos : ∀ p ∈ ps,0 < p.2) : 0 < (ps.map Prod.snd).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact Nat.mul_pos (pos p List.mem_cons_self) (ih fun r hr => pos r (List.mem_cons_of_mem _ hr))

private theorem blend_exact_of_profiles {q : Query} {s : Finset Nat} (e : Eqn)
    (affine : Covered s q.1) (uses : Uses s q.2) (covered : RegionCovered q e.vars)
    (live : XORSAT.Satisfiable q.1) (noEmpty : [] ∉ q.2)
    (all : (parityProfiles q e.vars).all Option.isSome = true) :
    let r := blend e.rhs ((parityProfiles q e.vars).map (·.getD ((0,0),1)))
    0 < r.2 ∧ r.1 * (worlds s q.1).card = r.2 * (surviving s (e::q.1) q.2).card := by
  classical
  let p ns := (phaseProfile (localState q ns) (e.vars.filter ns.contains)).getD ((0,0),1)
  let alive i := counted true (localState q i) i.toFinset
  let w i := (worlds i.toFinset (localState q i).1).card
  let moment i := parityMoment (alive i) (fun a => localParity i e.vars (extendBits i.toFinset a))
  let d := ((scopes q).map (fun ns => (p ns).2)).prod
  let t := ((scopes q).map (fun ns => profileTotal (p ns))).prod
  let m := ((scopes q).map (fun ns => profileSigned (p ns))).prod
  have each (ns : Names) (here : ns ∈ scopes q) :
      0 < (p ns).2 ∧ profileTotal (p ns) * w ns = ((p ns).2 : Int) * (alive ns).card ∧
        profileSigned (p ns) * w ns = ((p ns).2 : Int) * moment ns := by
    have entry := List.all_eq_true.mp all _ (List.mem_map_of_mem (f := fun ns =>
      phaseProfile (localState q ns) (e.vars.filter ns.contains)) here)
    obtain ⟨value,known⟩ := Option.isSome_iff_exists.mp entry
    have book : Covered ns.toFinset (localState q ns).1 :=
      fun r hr v hv => List.mem_toFinset.mpr (affine_closed here hr hv)
    have names : Uses ns.toFinset (localState q ns).2 :=
      fun c hc l hl => List.mem_toFinset.mpr (ordinary_closed here hc l hl)
    have reads : ∀ v ∈ e.vars.filter ns.contains,v ∈ ns.toFinset :=
      fun v hv => List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)
    simpa [p,known,w,alive,moment,counted,localParity] using phase_profile_exact book names reads known
  have pos : 0 < d := by
    have h := profiles_den_positive ((scopes q).map p) (by
      intro v hv
      obtain ⟨ns,here,rfl⟩ := List.mem_map.mp hv
      exact (each ns here).1)
    simpa only [List.map_map,Function.comp_def,d] using h
  have listed {M : Type} [CommMonoid M] (h : Names → M) :
      (∏ i : Part q,h i.val) = ((scopes q).map h).prod := by
    rw [Finset.prod_coe_sort,List.prod_toFinset h (scopes_nodup q)]
  have multiply (g h : Names → Int)
      (law : ∀ ns ∈ scopes q,g ns * (w ns : Int) = ((p ns).2 : Int) * h ns) :
      ((scopes q).map g).prod * (worlds s q.1).card =
        (d : Int) * ((freeFactor q s : Int) * ∏ i : Part q,h i.val) := by
    change _ * ((counted false q s).card : Int) = _
    rw [factor_card affine uses live noEmpty,← listed g]
    push_cast
    calc
      _ = (freeFactor q s : Int) * (∏ i : Part q,g i.val * (w i.val : Int)) := by
        rw [Finset.prod_mul_distrib]
        change (∏ i : Part q,g i.val) * ((freeFactor q s : Int) * (∏ i : Part q,(w i.val : Int))) = _
        ring
      _ = (freeFactor q s : Int) * (∏ i : Part q,((p i.val).2 : Int) * h i.val) := by
        congr 1
        exact Finset.prod_congr rfl fun i _ => law i.val (List.mem_toFinset.mp i.property)
      _ = _ := by
        rw [Finset.prod_mul_distrib,← Nat.cast_prod,listed (fun ns => (p ns).2)]
        ring
  have total : t * (worlds s q.1).card = (d : Int) * (counted true q s).card := by
    have law := multiply (fun ns => profileTotal (p ns)) (fun ns => (alive ns).card)
      (fun ns here => (each ns here).2.1)
    rw [factor_card affine uses live noEmpty]
    push_cast
    exact law
  have signed : m * (worlds s q.1).card =
      (d : Int) * parityMoment (counted true q s) (fun a => linear e.vars (extendBits s a)) := by
    rw [factor_parity_moment affine uses live noEmpty covered]
    exact multiply (fun ns => profileSigned (p ns)) moment (fun ns here => (each ns here).2.2)
  have scaled : (t + paritySign e.rhs * m) * (worlds s q.1).card =
      ((2*d : Nat) : Int) * (surviving s (e::q.1) q.2).card := by
    have proj := parity_character_count (counted true q s) (fun a => linear e.vars (extendBits s a)) e.rhs
    change (2 : Int) * ((surviving s q.1 q.2).filter
      (fun a => linear e.vars (extendBits s a) = e.rhs)).card =
      (counted true q s).card + _ at proj
    rw [← surviving_slice q s e] at proj
    rw [add_mul,mul_assoc,total,signed]
    push_cast
    linear_combination -(d : Int) * proj
  simp only [parityProfiles,blend,List.map_map,Function.comp_def]
  change 0 < 2*d ∧ (t + paritySign e.rhs*m).natAbs*(worlds s q.1).card =
    2*d*(surviving s (e::q.1) q.2).card
  refine ⟨by positivity,?_⟩
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs scaled

theorem parity_blend_exact {q : Query} {s : Finset Nat} {e : Eqn} {r : Ratio}
    (affine : Covered s q.1) (uses : Uses s q.2) (covered : RegionCovered q e.vars)
    (hit : parityBlend q e = some r) :
    0 < r.2 ∧ r.1 * (worlds s q.1).card = r.2 * (surviving s (e::q.1) q.2).card := by
  by_cases live : XORSAT.solve q.1 = true
  · by_cases empty : [] ∈ q.2
    · have same : (0,1) = r := by simpa [parityBlend,live,empty] using hit
      subst r
      have impossible : surviving s (e::q.1) q.2 = ∅ := by
        ext a
        simp only [surviving,Finset.mem_filter,Finset.notMem_empty,iff_false]
        intro h
        simpa using (CNF.eval_eq_true_iff ..).mp h.2 [] empty
      simp [impossible]
    · by_cases all : (parityProfiles q e.vars).all Option.isSome = true
      · have same : blend e.rhs ((parityProfiles q e.vars).map (·.getD ((0,0),1))) = r := by
          simpa [parityBlend,live,empty,all] using hit
        subst r
        exact blend_exact_of_profiles e affine uses covered ((XORSAT.solve_eq_true_iff _).mp live) empty all
      · simp [parityBlend,live,empty,all] at hit
  · simp [parityBlend,live] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
