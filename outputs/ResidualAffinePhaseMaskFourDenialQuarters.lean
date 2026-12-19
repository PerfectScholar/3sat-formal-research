import ResidualAffinePhaseMaskFourDenialGeometry
import ResidualAffinePhaseMaskDenialAntichain

/-! Cache pairwise disjointness of quarter-denials before looking for four of them. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.FourDenial

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Apart)
open SharedAffineDenialReplay (Book build survives survives_exact)

abbrev Pair := Row × Row

def neighbors (p : (Book × CNF Nat) × DenialAntichain.Marked) : List Pair :=
  (p.1.2.filter (fun c => !survives p.1.1 p.2.2 c)).map (fun c => (p.2.1,c))

def edges (p : Book × CNF Nat) : List Pair :=
  (p.2.map (DenialAntichain.mark p.1)).flatMap (fun c => neighbors (p,c))

private theorem separate_exact {F : Equations} {c d : Row}
    (left : SharedAffineDenialReplay.Covers F c) (right : SharedAffineDenialReplay.Covers F d) :
    (!survives (build F) (SharedAffineDenialReplay.condition (build F) c) d) = true ↔ Apart F c d := by
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨fun no a on hc hd => no ((survives_exact F left right).mpr ⟨a,on,hc,hd⟩),fun apart yes =>
    let ⟨a,on,hc,hd⟩ := (survives_exact F left right).mp yes
    apart a on hc hd⟩

theorem edge_exact {F : Equations} {f : CNF Nat} (names : ∀ c ∈ f, SharedAffineDenialReplay.Covers F c)
    (a b : Row) : (a,b) ∈ edges (build F,f) ↔ a ∈ f ∧ b ∈ f ∧ Apart F a b := by
  constructor
  · intro found
    obtain ⟨m,marked,h⟩ := List.mem_flatMap.mp found
    obtain ⟨c,used,rfl⟩ := List.mem_map.mp marked
    obtain ⟨d,passed,eq⟩ := List.mem_map.mp h
    obtain ⟨seen,key⟩ := List.mem_filter.mp passed
    change (c,d) = (a,b) at eq
    cases eq
    exact ⟨used,seen,(separate_exact (names _ used) (names _ seen)).mp key⟩
  · rintro ⟨left,right,separate⟩
    apply List.mem_flatMap.mpr
    refine ⟨DenialAntichain.mark (build F) a,List.mem_map_of_mem left,?_⟩
    apply List.mem_map_of_mem
    exact List.mem_filter.mpr ⟨right,(separate_exact (names a left) (names b right)).mpr separate⟩

def bridges (p : List Pair × (Pair × Pair)) : Bool :=
  let a := p.2.1
  let b := p.2.2
  p.1.contains (a.1,b.1) && p.1.contains (a.1,b.2) &&
    p.1.contains (a.2,b.1) && p.1.contains (a.2,b.2)

def hasSquare (t : List Pair) : Bool :=
  t.any (fun a => t.any (fun b => bridges (t,(a,b))))

def quarterCover (p : Book × CNF Nat) : Bool := hasSquare (edges p)

private theorem four_rows {f : CNF Nat} (h : f.length = 4) : ∃ a b c d : Row, f = [a,b,c,d] := by
  rcases f with _ | ⟨a,as⟩
  · simp at h
  rcases as with _ | ⟨b,bs⟩
  · simp at h
  rcases bs with _ | ⟨c,cs⟩
  · simp at h
  rcases cs with _ | ⟨d,ds⟩
  · simp at h
  have empty : ds = [] := by
    apply List.length_eq_zero_iff.mp
    simp only [List.length_cons] at h
    omega
  subst ds
  exact ⟨a,b,c,d,rfl⟩

private theorem apart_four (F : Equations) (a b c d : Row) :
    ([a,b,c,d] : CNF Nat).Pairwise (Apart F) ↔
      Apart F a b ∧ Apart F a c ∧ Apart F a d ∧ Apart F b c ∧ Apart F b d ∧ Apart F c d := by
  simp [List.pairwise_cons,and_assoc]

theorem quarterCover_exact {F : Equations} {f : CNF Nat} (names : ∀ c ∈ f, SharedAffineDenialReplay.Covers F c) :
    quarterCover (build F,f) = true ↔ ∃ g : CNF Nat, g.length = 4 ∧ g ⊆ f ∧ g.Pairwise (Apart F) := by
  simp only [quarterCover,hasSquare,List.any_eq_true,bridges,Bool.and_eq_true,List.contains_iff_mem,and_assoc]
  constructor
  · rintro ⟨⟨a,b⟩,first,⟨c,d⟩,second,ac,ad,bc,bd⟩
    obtain ⟨ha,hb,ab⟩ := (edge_exact names ..).mp first
    obtain ⟨hc,hd,cd⟩ := (edge_exact names ..).mp second
    refine ⟨[a,b,c,d],rfl,?_,(apart_four ..).mpr ⟨ab,((edge_exact names ..).mp ac).2.2,
      ((edge_exact names ..).mp ad).2.2,((edge_exact names ..).mp bc).2.2,((edge_exact names ..).mp bd).2.2,cd⟩⟩
    intro r used
    rcases (show r = a ∨ r = b ∨ r = c ∨ r = d from by simpa using used) with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · rintro ⟨g,size,inPool,disjoint⟩
    obtain ⟨a,b,c,d,rfl⟩ := four_rows size
    obtain ⟨ab,ac,ad,bc,bd,cd⟩ := (apart_four ..).mp disjoint
    have ha := inPool (by simp : a ∈ [a,b,c,d])
    have hb := inPool (by simp : b ∈ [a,b,c,d])
    have hc := inPool (by simp : c ∈ [a,b,c,d])
    have hd := inPool (by simp : d ∈ [a,b,c,d])
    exact ⟨(a,b),(edge_exact names ..).mpr ⟨ha,hb,ab⟩,(c,d),(edge_exact names ..).mpr ⟨hc,hd,cd⟩,
      (edge_exact names ..).mpr ⟨ha,hc,ac⟩,(edge_exact names ..).mpr ⟨ha,hd,ad⟩,
      (edge_exact names ..).mpr ⟨hb,hc,bc⟩,(edge_exact names ..).mpr ⟨hb,hd,bd⟩⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.FourDenial
