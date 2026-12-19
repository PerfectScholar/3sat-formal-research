import ResidualAffineBoundaryCoverDiscovery
import PolarityRejectionParityCNF

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut
open GuardedCoreProjection (Projects)
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
open PolarityProjection (xorRows xorRows_exact)

set_option maxRecDepth 19000
set_option maxHeartbeats 3800000

def border : List Nat := [0,1,2]

def block (k : Nat) (sign : Bool) : CNF Nat :=
  [[(k+2,false)],[(k+3,sign)]] ++
    xorRows 0 1 k ++ xorRows k 2 (k+1) ++ xorRows (k+1) (k+2) (k+3)

def parity (sign : Bool) : Equations := [⟨border,sign⟩]

def readParity (a : Assignment) : Bool := (a 0 ^^ a 1) ^^ a 2

theorem parity_exact (sign : Bool) (a : Assignment) : (parity sign).Holds a ↔ readParity a = sign := by
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [parity,border,readParity,AffineSystem.Holds,AffineEquation.Holds,
      Bool.add_eq_xor,Bool.zero_eq_false,h₀,h₁,h₂]

theorem block_eval (k : Nat) (sign : Bool) (a : Assignment) : (block k sign).eval a = true ↔
    (a (k+2) = false ∧ a (k+3) = sign) ∧ a k = (a 0 ^^ a 1) ∧
      a (k+1) = (a k ^^ a 2) ∧ a (k+3) = (a (k+1) ^^ a (k+2)) := by
  simp only [block,CNF.eval_append,Bool.and_eq_true,xorRows_exact,CNF.eval_cons,CNF.eval_nil,
    Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.and_true,Literal.eval_eq_true_iff]
  tauto

theorem block_projection {k : Nat} (privateRange : 3 ≤ k) (sign : Bool) (a : Assignment) :
    Projects (block k sign) border a ↔ readParity a = sign := by
  constructor
  · rintro ⟨b,model,agrees⟩
    obtain ⟨⟨cold,out⟩,first,second,third⟩ := (block_eval k sign b).mp model
    change ((a 0 ^^ a 1) ^^ a 2) = sign
    rw [← agrees 0 (by decide),← agrees 1 (by decide),← agrees 2 (by decide),← first,← second,← out,third,cold]
    simp
  · intro on
    let b : Assignment := fun v =>
      if v = k then a 0 ^^ a 1 else if v = k+1 then readParity a
      else if v = k+2 then false else if v = k+3 then sign else a v
    have same (v : Nat) (member : v ∈ border) : b v = a v := by
      have low : v ≤ 2 := by simp [border,List.mem_cons] at member; omega
      have h₀ : v ≠ k := by omega
      have h₁ : v ≠ k+1 := by omega
      have h₂ : v ≠ k+2 := by omega
      have h₃ : v ≠ k+3 := by omega
      simp [b,h₀,h₁,h₂,h₃]
    have r₀ : b k = (a 0 ^^ a 1) := by simp [b]
    have r₁ : b (k+1) = readParity a := by simp [b]
    have r₂ : b (k+2) = false := by simp [b]
    have r₃ : b (k+3) = sign := by simp [b]
    refine ⟨b,(block_eval k sign b).mpr ⟨⟨r₂,r₃⟩,?_,?_,?_⟩,same⟩
    · rwa [same 0 (by decide),same 1 (by decide)]
    · rw [r₁,r₀,same 2 (by decide)]
      rfl
    · rw [r₃,r₁,r₂,Bool.xor_false,on]

theorem block_affine {k : Nat} (privateRange : 3 ≤ k) (sign : Bool) :
    ProjectedAffine (block k sign,border) (parity sign) := by
  refine ⟨?_,fun a => (parity_exact sign a).trans (block_projection privateRange sign a).symm⟩
  intro e used
  obtain rfl := List.mem_singleton.mp used
  exact fun _ h => h

def network (sign : Bool) : Distributed.Network := ([],[block 3 false,block 7 sign])

def source (sign : Bool) : CNF Nat := (block 7 sign).reverse ++ (block 3 false).reverse

theorem found_layout (sign : Bool) : Automatic.layout (source sign,border) = network sign := by
  cases sign <;> decide +kernel

private theorem source_layout_eval (sign : Bool) (a : Assignment) :
    (Distributed.formula (network sign)).eval a = true ↔ (source sign).eval a = true := by
  have perm := Automatic.layout_perm (source sign,border)
  rw [found_layout sign] at perm
  simp only [CNF.eval_eq_true_iff,perm.mem_iff]

theorem found_interfaces (sign : Bool) : Distributed.boundary (network sign) (block 3 false) = border ∧
    Distributed.boundary (network sign) (block 7 sign) = border := by
  cases sign <;> decide +kernel

theorem found_guards (sign : Bool) : locate (block 3 false,border) = some (3,4) ∧
    locate (block 7 sign,border) = some (7,8) := by
  cases sign <;> decide +kernel

theorem old_matching_stalls (sign : Bool) : (Automatic.sweep (source sign,border)).length = (source sign).length := by
  cases sign <;> decide +kernel

theorem no_whole_formula_pair (sign : Bool) : PairSearch.search (source sign) = none := by
  cases sign <;> decide +kernel

theorem no_single_guard {k : Nat} (privateRange : 3 ≤ k) (sign : Bool) (v : Nat) :
    ¬ PairSearch.Covers (block k sign) (v,v) := by
  intro cover
  let first : Clause Nat := [(0,true),(1,true),(k,false)]
  let last : Clause Nat := [(k+1,true),(k+2,true),(k+3,false)]
  have used (c : Clause Nat) (mem : c ∈ block k sign) (len : c.length = 3) : v ∈ c.map Prod.fst := by
    obtain ⟨l,hl,on⟩ := cover c mem len
    have name : l.1 = v := on.elim id id
    rw [← name]
    exact List.mem_map_of_mem hl
  have near : v ∈ [0,1,k] := used first (by simp [first,block,xorRows]) rfl
  have far : v ∈ [k+1,k+2,k+3] := used last (by simp [last,block,xorRows]) rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at near far
  omega

theorem matched_supports : (source false).map (List.map Prod.fst) = (source true).map (List.map Prod.fst) := rfl

private theorem blocks_eligible (sign : Bool) : Eligible (block 3 false,border) ∧ Eligible (block 7 sign,border) := by
  have shape (k : Nat) (bit : Bool) : WidthThree (block k bit) := by
    simp [WidthThree,block,xorRows]
  exact ⟨.inr ⟨shape 3 false,_,locate_sound (found_guards sign).1⟩, .inr ⟨shape 7 sign,_,locate_sound (found_guards sign).2⟩⟩

theorem recognized (sign : Bool) : Ready (network sign) := by
  constructor
  · refine ⟨.inl ?_,[],?_⟩
    · simp [base,network,LocalBinary.Binary]
    · refine ⟨by simp [Support.Local],fun a => ?_⟩
      rw [base_exact]
      simp [network,AffineSystem.Holds]
  · intro f used
    rcases List.mem_cons.mp used with rfl | last
    · have eq : region (network sign) (block 3 false) = (block 3 false,border) :=
        congrArg (fun ns => (block 3 false,ns)) (found_interfaces sign).1
      rw [eq]
      exact ⟨(blocks_eligible sign).1,parity false,block_affine (by decide) false⟩
    · obtain rfl := List.mem_singleton.mp last
      have eq : region (network sign) (block 7 sign) = (block 7 sign,border) :=
        congrArg (fun ns => (block 7 sign,ns)) (found_interfaces sign).2
      rw [eq]
      exact ⟨(blocks_eligible sign).2,parity sign,block_affine (by decide) sign⟩

theorem source_satisfiable (sign : Bool) : (source sign).Satisfiable ↔ sign = false := by
  constructor
  · rintro ⟨a,model⟩
    have both := ((Distributed.glue (p := network sign) a).mpr
      ⟨a,(source_layout_eval sign a).mpr model,fun _ _ => rfl⟩).2
    have left := both (block 3 false) (by simp [network])
    have right := both (block 7 sign) (by simp [network])
    rw [(found_interfaces sign).1] at left
    rw [(found_interfaces sign).2] at right
    exact ((block_projection (by decide) sign a).mp right).symm.trans
      ((block_projection (by decide) false a).mp left)
  · rintro rfl
    let a : Assignment := fun _ => false
    have both : ∀ f ∈ (network false).2, Projects f (Distributed.boundary (network false) f) a := by
      intro f mem
      rcases List.mem_cons.mp mem with rfl | tail
      · rw [(found_interfaces false).1]
        exact (block_projection (by decide) false a).mpr rfl
      · obtain rfl := List.mem_singleton.mp tail
        rw [(found_interfaces false).2]
        exact (block_projection (by decide) false a).mpr rfl
    obtain ⟨w,model,_⟩ := ((Distributed.glue (p := network false) a).mp ⟨rfl,both⟩)
    exact ⟨w,(source_layout_eval false w).mp model⟩

theorem automatic_verdict (sign : Bool) : solve (source sign) = some (!sign) := by
  have listed : border ∈ Automatic.candidates (source sign) := by cases sign <;> decide +kernel
  have live := (solve_complete (source sign)).mpr ⟨border,listed,by simpa [found_layout] using recognized sign⟩
  cases h : solve (source sign) with
  | none => simp [h] at live
  | some answer =>
    have iff := (solve_exact h).trans (source_satisfiable sign)
    have same : answer = !sign := Bool.eq_iff_iff.mpr (iff.trans (by cases sign <;> simp))
    rw [same]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Controls
