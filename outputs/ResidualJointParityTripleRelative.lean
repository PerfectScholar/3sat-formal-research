import ResidualJointParityTripleProfileNative

/-! Complete a partially specified ternary relation using the maximal binary consequence,
    or an exact single-parity representation. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleRelative

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open AffineScopedShortening (labels)
open TripleProfile (Ports Model)
open TernaryMixedRelation (Table Point Relation Representable BinaryHole ConstantParity reads parity
  toggle indices indices_complete holeAt hasHole hasHole_exact mode output output_exact output_width
  pairClosures_exact pairClosures_sound classification relabelRows_exact parityRow parityRow_exact)

set_option maxHeartbeats 1600000

def separated (yes no : Table) : Bool := no.all fun p => !(yes.contains p)

def clashes (yes no : Table) : Bool := no.any (holeAt yes)

def choose (yes no : Table) : Option (Option Bool) :=
  if separated yes no then
    if clashes yes no then mode yes else some none
  else none

def build (p : Ports) (yes no : Table) : Option State :=
  (choose yes no).map (TripleProfile.encode p yes)

def represented (yes : Table) (c : Option Bool) (b : Point) : Bool :=
  (c.toList.all fun rhs => parity b == rhs) && (output yes c).eval (reads b)

def Fits (yes no : Table) (r : Relation) : Prop :=
  (∀ p ∈ yes,r p = true) ∧ (∀ p ∈ no,r p = false)

def HasCompletion (yes no : Table) : Prop := ∃ r : Relation,Representable r ∧ Fits yes no r

theorem separated_iff (yes no : Table) :
    separated yes no = true ↔ ∀ b ∈ no,b ∉ yes := by
  simp [separated,List.all_eq_true]

theorem clashes_iff (yes no : Table) :
    clashes yes no = true ↔
      ∃ b ∈ no,b ∉ yes ∧ ∀ i,TernaryMixedRelation.toggle b i ∈ yes := by
  simp only [clashes,List.any_eq_true,holeAt,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    List.contains_iff_mem]
  constructor
  · rintro ⟨b,loc,out,nbr⟩
    exact ⟨b,loc,fun present => Bool.false_ne_true (out.symm.trans (List.contains_iff_mem.mpr present)),
      fun i => nbr i (indices_complete i)⟩
  · rintro ⟨b,loc,out,nbr⟩
    exact ⟨b,loc,Bool.eq_false_iff.mpr (fun h => out (List.contains_iff_mem.mp h)),fun i _ => nbr i⟩

private theorem binary_values (yes : Table) (b : Point) :
    represented yes none b = true ↔ b ∈ yes ∨ ∀ i,TernaryMixedRelation.toggle b i ∈ yes := by
  change (true && (output yes none).eval (reads b)) = true ↔ _
  have h : (output yes none).eval (reads b) = (TernaryMixedRelation.pairClosures yes.contains).eval (reads b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [output,CNF.eval_eq_true_iff,List.mem_dedup]
  simpa only [Bool.true_and,h,List.contains_iff_mem] using pairClosures_exact yes.contains b

private theorem values_of_mode {yes : Table} {c : Option Bool} (ok : mode yes = some c) (b : Point) :
    represented yes c b = true ↔ b ∈ yes := by
  simpa only [represented,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.contains_iff_mem] using
    (output_exact ok b).symm

theorem represented_is_mixed (yes : Table) (c : Option Bool) :
    Representable (represented yes c) := by
  refine ⟨c.toList.map parityRow,output yes c,output_width yes c,?_⟩
  intro b
  simp only [represented,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,AffineSystem.Holds,
    List.forall_mem_map,parityRow_exact]

theorem choose_fits {yes no : Table} {c : Option Bool} (found : choose yes no = some c) :
    Fits yes no (represented yes c) := by
  by_cases separate : separated yes no = true
  · by_cases meet : clashes yes no = true
    · have modeHit : mode yes = some c := by simpa [choose,separate,meet] using found
      refine ⟨fun b use => (values_of_mode modeHit b).mpr use,?_⟩
      intro b use
      exact Bool.eq_false_iff.mpr fun h => (separated_iff ..).mp separate b use ((values_of_mode modeHit b).mp h)
    · have same : c = none := (Option.some.inj (by simpa [choose,separate,meet] using found :
          some none = some c)).symm
      subst c
      refine ⟨fun b use => (binary_values yes b).mpr (.inl use),?_⟩
      intro b use
      apply Bool.eq_false_iff.mpr
      intro h
      have off := (separated_iff ..).mp separate b use
      rcases (binary_values yes b).mp h with inYes | near
      · exact off inYes
      · exact meet ((clashes_iff ..).mpr ⟨b,use,off,near⟩)
  · simp [choose,separate] at found

theorem choose_domain (yes no : Table) : (choose yes no).isSome = true ↔ HasCompletion yes no := by
  constructor
  · intro ok
    obtain ⟨c,found⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨represented yes c,represented_is_mixed yes c,choose_fits found⟩
  · rintro ⟨r,expressed,on,off⟩
    have separate : separated yes no = true := (separated_iff ..).mpr fun p inNo inYes =>
      Bool.false_ne_true ((off p inNo).symm.trans (on p inYes))
    by_cases meet : clashes yes no = true
    · obtain ⟨b,negative,notPositive,near⟩ := (clashes_iff ..).mp meet
      have holeR : BinaryHole r := ⟨b,off b negative,fun i => on _ (near i)⟩
      obtain ⟨rhs,common⟩ := ((classification r).mp expressed).resolve_left (fun noHole => noHole holeR)
      have parityYes : ConstantParity yes.contains :=
        ⟨rhs,fun p used => common p (on p (List.contains_iff_mem.mp used))⟩
      have ok : (mode yes).isSome = true :=
        (TernaryMixedRelation.mode_domain _).mpr ((classification _).mpr (.inr parityYes))
      simpa [choose,separate,meet] using ok
    · simp [choose,separate,meet]

theorem failure_iff {yes no : Table} (separate : separated yes no = true) :
    choose yes no = none ↔ clashes yes no = true ∧ ¬ ConstantParity yes.contains := by
  by_cases meet : clashes yes no = true
  · have bad : BinaryHole yes.contains := by
      obtain ⟨b,_,off,near⟩ := (clashes_iff ..).mp meet
      refine ⟨b, Bool.eq_false_iff.mpr (fun h => off (List.contains_iff_mem.mp h)),?_⟩
      exact fun i => List.contains_iff_mem.mpr (near i)
    simp only [choose,separate,meet,ite_true,true_and]
    constructor
    · intro no parity
      have ok := (TernaryMixedRelation.mode_domain _).mpr ((classification _).mpr (.inr parity))
      simp [no] at ok
    · intro parity
      cases decoded : mode yes
      · rfl
      · have ok : (mode yes).isSome = true := by simp [decoded]
        have h := ((classification _).mp ((TernaryMixedRelation.mode_domain _).mp ok)).resolve_left
          (fun noBad => noBad bad)
        exact (parity h).elim
  · simp [choose,separate,meet]

theorem encode_values (p : Ports) (yes : Table) (c : Option Bool) (a : Nat → Bool) :
    Model (TripleProfile.encode p yes c) a ↔ represented yes c (TernaryMixedRelation.pointOf p a) = true := by
  have holds (v : Bool) : (⟨labels p,v⟩ : AffineEquation Nat).Holds a ↔
      parity (TernaryMixedRelation.pointOf p a) = v := by
    simp [AffineEquation.Holds,labels,parity,TernaryMixedRelation.pointOf,Bool.add_eq_xor]
  simp only [TripleProfile.encode,Model,AffineSystem.Holds,List.forall_mem_map,holds,relabelRows_exact,
    represented,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]

theorem build_fits {p : Ports} {yes no : Table} {s : State} (hit : build p yes no = some s) :
    ∃ c,choose yes no = some c ∧ s = TripleProfile.encode p yes c ∧ Fits yes no (represented yes c) := by
  obtain ⟨c,chosen,eq⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨c,chosen,eq.symm,choose_fits chosen⟩

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleRelative

