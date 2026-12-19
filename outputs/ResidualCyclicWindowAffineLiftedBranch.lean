import ResidualCyclicWindowAffineThreeBitBranchNative
import ResidualTernaryBoundaryLiftSupport

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LiftedBranch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open TwoTerminal (Names)
open TernaryMixedRelation (Point Table pointOf)
open TernaryMixedRelation.Lift (Naming)
open ThreeBitBranch (Axes Ports Summary axes signature outsidePorts reusePorts aliasSummary readouts
  readouts_exact outside_signature exterior_data reuse_data translate translate_exact)

set_option maxHeartbeats 3400000
set_option maxRecDepth 17000

/-- The flag records whether the three coordinates can be read directly outside the cut. -/
abbrev Chart := Naming × Bool

def spare (g : Names) (v : Ports) : Names :=
  g.dedup.filter fun n => !(AffineScopedShortening.labels v).contains n

def choose (g : Names) (p : Axes) : Option Chart :=
  let direct := outsidePorts g p
  let ports := direct.orElse fun _ => reusePorts g.dedup
  ports.bind fun v => (TwoBitContraction.reuse (spare g v)).map fun aux => ((v,aux),direct.isSome)

def Internal (g : Names) (v : Ports) : Prop :=
  v.1 ∈ g ∧ v.2.1 ∈ g ∧ v.2.2 ∈ g ∧ v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2

structure Chosen (g : Names) (p : Axes) (k : Chart) : Prop where
  left : k.1.2.1 ∈ g
  right : k.1.2.2 ∈ g
  distinct : k.1.2.1 ≠ k.1.2.2
  avoidsLeft : k.1.2.1 ∉ AffineScopedShortening.labels k.1.1
  avoidsRight : k.1.2.2 ∉ AffineScopedShortening.labels k.1.1
  ports : if k.2 then outsidePorts g p = some k.1.1 else Internal g k.1.1

theorem choose_data {g : Names} {p : Axes} {k : Chart} (hit : choose g p = some k) :
    Chosen g p k := by
  obtain ⟨v,found,tail⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨aux,reused,rfl⟩ := Option.map_eq_some_iff.mp tail
  obtain ⟨left,right,separate⟩ := TwoBitContraction.reuse_exact reused
  have scope {n : Nat} (h : n ∈ spare g v) : n ∈ g ∧ n ∉ AffineScopedShortening.labels v := by
    obtain ⟨used,off⟩ := List.mem_filter.mp h
    refine ⟨List.mem_dedup.mp used,?_⟩
    intro member
    simp at off
    exact off member
  refine ⟨(scope left).1,(scope right).1,separate,(scope left).2,(scope right).2,?_⟩
  cases h : outsidePorts g p with
  | some q =>
    have eq : q = v := by simpa [h] using found
    simp [eq]
  | none =>
    have local_ : reusePorts g.dedup = some v := by simpa [h] using found
    obtain ⟨x,y,z,a,b,c⟩ := reuse_data local_
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false,Internal]
    exact ⟨List.mem_dedup.mp x,List.mem_dedup.mp y,List.mem_dedup.mp z,a,b,c⟩

def tableFor (p : Axes) (t : Table) (k : Chart) : Table :=
  if k.2 then translate p t else t

def compiled (g : Names) (p : Axes) (t : Table) (k : Chart) : State :=
  let core := (TernaryMixedRelation.Lift.compile k.1 (tableFor p t k)).2
  if k.2 then core else aliasSummary g p k.1.1 core

private theorem patch_ports {g : Names} {v : Ports} (h : Internal g v) (b : Nat → Bool) (w : Point) :
    ∃ a,Cofactor.AgreesOutside g b a ∧ pointOf v a = w := by
  obtain ⟨x,y,z,xy,xz,yz⟩ := h
  let a := fun i => if i = v.1 then w.1 else if i = v.2.1 then w.2.1 else if i = v.2.2 then w.2.2 else b i
  refine ⟨a,?_,?_⟩
  · intro i out
    have no₁ : i ≠ v.1 := fun e => out (e.symm ▸ x)
    have no₂ : i ≠ v.2.1 := fun e => out (e.symm ▸ y)
    have no₃ : i ≠ v.2.2 := fun e => out (e.symm ▸ z)
    simp [a,no₁,no₂,no₃]
  · simp [a,pointOf,Ne.symm xy,Ne.symm xz,Ne.symm yz]

theorem compiled_exact {es : Rows} {g : Names} {p : Axes} {k : Chart} {t : Table}
    (built : axes es g = some p) (picked : Chosen g p k) : Summary es g p t (compiled g p t k) := by
  have lift {a : Nat → Bool} (hit : (tableFor p t k).contains (pointOf k.1.1 a) = true) :=
    TernaryMixedRelation.Lift.compile_lift k.1 (tableFor p t k) a
      picked.distinct picked.avoidsLeft picked.avoidsRight hit
  have stays {a b c : Nat → Bool} (same : Cofactor.AgreesOutside g b a)
      (away : ∀ i,i ≠ k.1.2.1 → i ≠ k.1.2.2 → c i = a i) : Cofactor.AgreesOutside g b c := by
    intro i off
    rw [away i (fun e => off (e.symm ▸ picked.left)) (fun e => off (e.symm ▸ picked.right))]
    exact same i off
  by_cases direct : k.2 = true
  · have fit : outsidePorts g p = some k.1.1 := by simpa only [direct,ite_true] using picked.ports
    constructor
    · intro a b valid same eqs cnf
      have ready : (TernaryMixedRelation.Lift.compile k.1 (tableFor p t k)).2.1.Holds a ∧
          (TernaryMixedRelation.Lift.compile k.1 (tableFor p t k)).2.2.eval a = true := by
        simpa only [compiled,direct,ite_true] using And.intro eqs cnf
      have allow := TernaryMixedRelation.Lift.compile_forward k.1 _ a ready
      have shifted : (translate p t).contains (pointOf k.1.1 a) = true := by
        simpa only [tableFor,direct,ite_true] using allow
      have found := (translate_exact p t _).mp shifted
      rwa [outside_signature built fit valid same] at found
    · intro b valid yes
      have word := outside_signature built fit valid (a := b) (fun _ _ => rfl)
      have translated : (tableFor p t k).contains (pointOf k.1.1 b) = true := by
        simpa only [tableFor,direct,ite_true] using
          (translate_exact p t (pointOf k.1.1 b)).mpr (word.symm ▸ yes)
      obtain ⟨a,good,stayed⟩ := lift translated
      refine ⟨a,stays (a := b) (fun _ _ => rfl) stayed,?_,?_⟩
      · simpa only [compiled,direct,ite_true] using good.1
      · simpa only [compiled,direct,ite_true] using good.2
  · have fit : Internal g k.1.1 := by simpa only [ite_eq_right direct] using picked.ports
    constructor
    · intro a b valid same eqs cnf
      simp only [compiled,ite_eq_right direct,aliasSummary] at eqs cnf
      obtain ⟨tie,more⟩ := (holds_append ..).mp eqs
      have word := (readouts_exact built valid same k.1.1).mp tie
      have found := TernaryMixedRelation.Lift.compile_forward k.1 (tableFor p t k) a ⟨more,cnf⟩
      simpa only [word,tableFor,ite_eq_right direct] using found
    · intro b valid yes
      obtain ⟨temp,agrees,word⟩ := patch_ports fit b (signature g p b)
      have admitted : (tableFor p t k).contains (pointOf k.1.1 temp) = true := by
        simpa only [word,tableFor,ite_eq_right direct] using yes
      obtain ⟨a,good,stayed⟩ := lift admitted
      have same := stays agrees stayed
      have vWord : pointOf k.1.1 a = pointOf k.1.1 temp := by
        have keep (i : Nat) (mem : i ∈ AffineScopedShortening.labels k.1.1) : a i = temp i :=
          stayed i (fun h => picked.avoidsLeft (h ▸ mem)) (fun h => picked.avoidsRight (h ▸ mem))
        unfold pointOf
        rw [keep _ (by simp [AffineScopedShortening.labels]),keep _ (by simp [AffineScopedShortening.labels]),keep _ (by simp [AffineScopedShortening.labels])]
      have wires := (readouts_exact built valid same k.1.1).mpr (vWord.trans word)
      refine ⟨a,same,?_,?_⟩
      · simp only [compiled,ite_eq_right direct,aliasSummary]
        exact (holds_append ..).mpr ⟨wires,good.1⟩
      · simpa only [compiled,ite_eq_right direct,aliasSummary] using good.2

theorem compiled_width (g : Names) (p : Axes) (t : Table) (k : Chart) :
    ∀ r ∈ (compiled g p t k).2,r.length ≤ 2 := by
  by_cases h : k.2 = true
  · simpa only [compiled,h,ite_true] using
      (TernaryMixedRelation.Lift.compile_shape k.1 (tableFor p t k)).2
  · simpa only [compiled,ite_eq_right h,aliasSummary] using
      (TernaryMixedRelation.Lift.compile_shape k.1 (tableFor p t k)).2

theorem compiled_rows (g : Names) (p : Axes) (t : Table) (k : Chart) :
    (compiled g p t k).1.length ≤ 5 := by
  have fallbackBound : ∀ m : TernaryMixedRelation.Lift.Mask,
      (TernaryMixedRelation.Lift.fallback m).2.1.length ≤ 2 := by decide +kernel
  have small : (TernaryMixedRelation.Lift.compile k.1 (tableFor p t k)).2.1.length ≤ 2 := by
    unfold TernaryMixedRelation.Lift.compile
    cases ready : ThreeBitBranch.Encoding.compile k.1.1 (tableFor p t k) with
    | none => simpa only [ready,TernaryMixedRelation.Lift.translate,List.length_map] using
        fallbackBound (TernaryMixedRelation.Lift.mask (tableFor p t k))
    | some s => exact (ThreeBitBranch.Encoding.compile_shape ready).1.trans (by decide)
  by_cases h : k.2 = true
  · simpa only [compiled,h,ite_true] using small.trans (show 2 ≤ 5 by decide)
  · simp only [compiled,ite_eq_right h,aliasSummary,List.length_append]
    change 3 + _ ≤ 5
    omega

#print axioms choose_data
#print axioms compiled_exact
#print axioms compiled_width
#print axioms compiled_rows

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LiftedBranch
