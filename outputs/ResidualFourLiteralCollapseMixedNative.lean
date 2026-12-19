import ResidualFourLiteralCollapseMixed
import ResidualFourLiteralCollapsePaddingNative

namespace CanonicalResidual.FourLiteralCollapse.Mixed

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

private abbrev C := encCNF
private abbrev B := encBool

theorem pad_poly : ComputableInPolyTime pad C C := by
  have maskPoly : ComputableInPolyTime (fun p : Bool × Nat => mask p.2) (encPair B encNat) B :=
    beq (binary_mod' (snd B encNat) (const 16)) (const 4)
  have changed := PolarityChange.formula_poly (mask := fun (_ : Bool) n => mask n) maskPoly
  exact (changed.comp ((const false).prod Padding.pad_poly)).of_enc_eq (fun _ => by unfold pad; rfl)

abbrev Fixed := {f : CNF Nat // HornPair.LinearThree f ∧ UniformAutarky.prepare f = f ∧ pick f = none}

def encFixed : Fixed ↪ List Bool := (Function.Embedding.subtype _).trans C

def fixedSAT : Set Fixed := {f | f.1.Satisfiable}

theorem both_stages_fixed (f : Fixed) : reduce (UniformAutarky.prepare f.1) = f.1 := by
  simp only [f.2.2.1,reduce,f.2.2.2,Option.elim_none]

def toFixed (f : CNF Nat) : Fixed :=
  ⟨pad (LinearEncoding.reduce f),pad_linear (LinearEncoding.reduce_linear f).1,
    uniform_fixed _,pad_declines (LinearEncoding.reduce_linear f).1⟩

theorem toFixed_poly : ComputableInPolyTime toFixed C encFixed :=
  (pad_poly.comp LinearEncoding.reduce_poly).of_enc_eq (fun _ => rfl)

theorem toFixed_correct (f : CNF Nat) : (toFixed f).1.Satisfiable ↔ f ∈ EUThreeSAT :=
  (pad_sat (LinearEncoding.reduce f)).trans (LinearEncoding.reduce_preserves f)

theorem fixed_hard : NPHard encFixed fixedSAT := by
  apply EUThreeSAT_npHard.trans
  exact ⟨toFixed,toFixed_poly,fun f => (toFixed_correct f).symm⟩

theorem fixed_complete : NPComplete encFixed fixedSAT := by
  have project : ComputableInPolyTime Subtype.val encFixed C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encFixed C fixedSAT ThreeSAT :=
    ⟨Subtype.val,project,fun p => by
      change p.1.Satisfiable ↔ (∀ r ∈ p.1, r.length ≤ 3) ∧ p.1.Satisfiable
      exact (and_iff_right (fun r hr => (p.2.1.1 r hr).1.le)).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,fixed_hard⟩

theorem P_eq_NP_of_fixed_solver (ask : Fixed → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ p, ask p = true ↔ p.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  fixed_complete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun p => (correct p).symm⟩) enc

end CanonicalResidual.FourLiteralCollapse.Mixed
