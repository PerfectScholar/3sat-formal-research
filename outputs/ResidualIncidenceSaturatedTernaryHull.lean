import ResidualBinaryBankTernaryHullNative
import ResidualIncidenceSaturatedBinaryBranchesNative
import ResidualPairUniversalEraseNative

namespace CanonicalResidual.IncidenceSaturated.BinaryBranches.Direct

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open BinaryBankHull.TernaryHull (synth synth_exact synth_poly)

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

attribute [local irreducible] ComputableInPolyTime

def compile (p : Input) : Option (CNF Nat) :=
  if p.2.1 != p.2.2 then (synth (banks p)).map (finish p) else none

private theorem unpack {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    ∃ h,p.2.1 ≠ p.2.2 ∧ synth (banks p) = some h ∧ finish p h = g := by
  unfold compile at hit
  split at hit
  · rename_i ok
    obtain ⟨h,accepted,eq⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨h,bne_iff_ne.mp ok,accepted,eq⟩
  · contradiction

theorem compile_exact {p : Input} {g : CNF Nat} (hit : compile p = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b,(∀ v ∉ pairNames p,b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨h,ne,found,rfl⟩ := unpack hit
  apply finish_from_frames ne _ a
  intro x kept
  exact ((synth_exact found).2.2 x).trans ((banks_eval p x).trans
    (and_iff_right (Relative.exterior_agrees p x kept)))

theorem compile_sat {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    g.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (compile_exact hit a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(compile_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem compile_width {p : Input} {g : CNF Nat} (hit : compile p = some g)
    (width : ∀ r ∈ p.1,r.length ≤ 3) : ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨h,_,known,rfl⟩ := unpack hit
  exact Ternary.finish_width p h width (synth_exact known).1

theorem compile_removes {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    ∀ v ∈ pairNames p,v ∉ g.vars := by
  obtain ⟨h,_,_,rfl⟩ := unpack hit
  exact Ternary.finish_removes p h

private abbrev C := encCNF
private abbrev P := encPair encNat encNat
private abbrev I := encPair C P
private abbrev O := encOption C

theorem compile_poly : ComputableInPolyTime compile I O := by
  let selected := snd C P
  have diff := ComputableInPolyTime.bne selected.fst' selected.snd'
  unfold compile
  exact diff.ite (optionMapWithInput (f := finish) (synth_poly.comp banks_poly) finish_poly) (const none)

def reduce (f : CNF Nat) : Option (CNF Nat) :=
  (PairUniversalErase.pairs f).findSome? (fun ends => compile (f,ends))

private theorem reduce_found {f g : CNF Nat} (hit : reduce f = some g) :
    ∃ ends, compile (f,ends) = some g := by
  obtain ⟨_,ends,_,_,read,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨ends,read⟩

theorem reduce_sat {f g : CNF Nat} (hit : reduce f = some g) :
    g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨_,found⟩ := reduce_found hit
  exact compile_sat found

theorem reduce_width {f g : CNF Nat} (hit : reduce f = some g) (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨_,found⟩ := reduce_found hit
  exact compile_width found width

theorem reduce_poly : ComputableInPolyTime reduce C O :=
  findSome_poly (offer := fun f ends => compile (f,ends)) PairUniversalErase.pairs_poly compile_poly

def sourceStep (f : CNF Nat) : CNF Nat :=
  let g := Relative.Rounds.sourceSweep f
  (reduce g).getD g

theorem source_step_three (f : CNF Nat) : sourceStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  have old := Relative.Rounds.source_sweep_width f
  cases hit : reduce (Relative.Rounds.sourceSweep f)
  · rw [sourceStep,hit,Option.getD_none]
    exact (and_iff_right old).trans (Relative.Rounds.source_sweep_sat f)
  · rename_i g
    have width := reduce_width hit old
    rw [sourceStep,hit,Option.getD_some]
    exact (and_iff_right width).trans ((reduce_sat hit).trans (Relative.Rounds.source_sweep_sat f))

attribute [local irreducible] reduce Relative.Rounds.sourceSweep in
theorem source_step_poly : ComputableInPolyTime sourceStep C C := by
  unfold sourceStep
  have run : ComputableInPolyTime (fun g : CNF Nat => (reduce g).getD g) C C :=
    optionGetDWithInput reduce_poly (id' (encIn := C))
  exact run.comp Relative.Rounds.source_sweep_poly

end CanonicalResidual.IncidenceSaturated.BinaryBranches.Direct
