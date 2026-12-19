import ResidualAffineBoundarySyndromeGuardPathChoiceColourPath

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph adjacent)

set_option maxHeartbeats 1250000

abbrev Node := Nat × Nat
abbrev Request := Graph × List Pin × List Nat

def pairOK (g : Graph) (a b : Node) : Bool :=
  ((a.2 == b.2) || (a.1 != b.1)) &&
    (adjacent g a.1 b.1 == ((a.2+1 == b.2) || (b.2+1 == a.2)))

def topology (g : Graph) (us : List Nat) : Bool :=
  us.all g.1.contains &&
    let entries := us.zipIdx
    entries.all (fun a => entries.all (pairOK g a))

def external (g : Graph) (us : List Nat) (p : List Pin) : Bool :=
  p.all (fun x => g.1.contains x.1 && !us.contains x.1)

def masksFor (q : Request) : List Mask := q.2.2.map (mask q.1 q.2.1)

def audited (q : Request) : Option Bool :=
  if topology q.1 q.2.2 && external q.1 q.2.2 q.2.1 then some (accepts (masksFor q)) else none

theorem topology_exact (g : Graph) (us : List Nat) :
    topology g us = true ↔ (∀ u ∈ us,u ∈ g.1) ∧
      ∀ i (hi : i < us.length) j (hj : j < us.length),
        (i = j ∨ us[i]'hi ≠ us[j]'hj) ∧
          (adjacent g (us[i]'hi) (us[j]'hj) = true ↔ i+1 = j ∨ j+1 = i) := by
  have pair (x y : Node) : pairOK g x y = true ↔
      (x.2 = y.2 ∨ x.1 ≠ y.1) ∧
        (adjacent g x.1 y.1 = true ↔ x.2+1 = y.2 ∨ y.2+1 = x.2) := by
    simp only [pairOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true,beq_iff_eq]
  simp only [topology,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,pair]
  constructor
  · rintro ⟨scope,ordered⟩
    refine ⟨scope,fun i hi j hj => ?_⟩
    exact ordered (us[i],i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))
      (us[j],j) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩))
  · rintro ⟨scope,ordered⟩
    refine ⟨scope,?_⟩
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb
    obtain ⟨hi,left⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ha)
    obtain ⟨hj,right⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hb)
    change us[i]'hi = a at left
    change us[j]'hj = b at right
    simpa only [left,right] using ordered i hi j hj

theorem external_exact (g : Graph) (us : List Nat) (p : List Pin) :
    external g us p = true ↔ ∀ x ∈ p,x.1 ∈ g.1 ∧ x.1 ∉ us := by
  simp [external,List.all_eq_true,Bool.and_eq_true]

def CompatibleWalk (q : Request) : Prop :=
  ∃ a : Nat → Color,
    (∀ i (hi : i < q.2.2.length),openAt q.1 q.2.1 (q.2.2[i]'hi) (a i) = true) ∧
    ∀ i,i+1 < q.2.2.length → a i ≠ a (i+1)

theorem masks_exact (q : Request) : accepts (masksFor q) = true ↔ CompatibleWalk q := by
  rw [accepts_exact]
  simp only [CompatibleWalk,Fits,masksFor,List.length_map,List.getElem_map,has_mask]

theorem audited_exact (q : Request) (b : Bool) :
    audited q = some b ↔
      topology q.1 q.2.2 = true ∧ external q.1 q.2.2 q.2.1 = true ∧ (b = true ↔ CompatibleWalk q) := by
  rw [audited]
  split
  · rename_i good
    obtain ⟨path,pins⟩ := Bool.and_eq_true_iff.mp good
    simp only [Option.some.injEq,path,pins,true_and]
    rw [Bool.eq_iff_iff,masks_exact]
    exact iff_comm
  · rename_i bad
    simp only [reduceCtorEq,false_iff]
    exact fun h => bad (Bool.and_eq_true_iff.mpr ⟨h.1,h.2.1⟩)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path
