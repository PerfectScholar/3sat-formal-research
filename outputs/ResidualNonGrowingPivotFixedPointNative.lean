import ResidualNonGrowingPivotFixedPoint
import ResidualNonGrowingPivotNative
import ResidualChainResourceHardnessNative

namespace CanonicalResidual.NonGrowingPivot.FixedPoint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseLinearPadding (home localName)
open ChainMatching.Resources.Lifting.Hardness (widthCheck widthCheck_iff widthCheck_poly)

set_option maxHeartbeats 850000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

private theorem home_poly : ComputableInPolyTime home N N :=
  binary_mul' (const 16) id'

private theorem block_poly : ComputableInPolyTime block N C := by
  let E := encPair N R
  let root := (fst E L).fst'
  let lit := snd E L
  have coded : ComputableInPolyTime (fun p : (Nat × Clause Nat) × Literal Nat =>
      localName p.1.1 p.2.1) (encPair E L) N :=
    binary_add' (home_poly.comp root) lit.fst'
  have row : ComputableInPolyTime (fun p : Nat × Clause Nat => p.2.relabel (localName p.1)) E R :=
    mapWithInput (f := fun (p : Nat × Clause Nat) (l : Literal Nat) => (localName p.1 l.1,l.2))
      (snd N R) (coded.prod lit.snd')
  exact mapWithInput (f := fun (v : Nat) (r : Clause Nat) => r.relabel (localName v))
    (const (encIn := N) (encOut := C) table) row

theorem pad_poly : ComputableInPolyTime pad C C := by
  have newLit : ComputableInPolyTime (fun l : Literal Nat => (home l.1,l.2)) L L :=
    (home_poly.comp (fst N encBool)).prod (snd N encBool)
  have blocks := flatMapWithInput (f := fun (_ : CNF Nat) v => block v)
    (CNF.computableInPolyTime_distinctVars N) (block_poly.comp (snd C N))
  exact listAppend' (map (map newLit)) blocks

abbrev Fixed := {f : CNF Nat // (∀ r ∈ f,r.length ≤ 3) ∧ pick f = none ∧ Reachable f}

def encFixed : Fixed ↪ List Bool := (Function.Embedding.subtype _).trans C

def fixedSAT : Set Fixed := {f | f.val.Satisfiable}

private def input (f : CNF Nat) : CNF Nat :=
  if widthCheck f then normalize (pad f) else [[]]

def reduce (f : CNF Nat) : Fixed := ⟨input f,by
  by_cases fits : widthCheck f = true
  · have width := (widthCheck_iff f).mp fits
    simp only [input,fits,ite_true]
    exact ⟨pad_residual_width width,pad_fixed f,pad_residual_reachable width⟩
  · have sentinel : (∀ r ∈ ([[]] : CNF Nat),r.length ≤ 3) ∧ pick ([[]] : CNF Nat) = none ∧
        Reachable ([[]] : CNF Nat) :=
      ⟨by simp,by decide +kernel,⟨[[]],by simp,by decide +kernel⟩⟩
    simpa [input,fits] using sentinel⟩

theorem reduce_poly : ComputableInPolyTime reduce C encFixed :=
  (widthCheck_poly.ite (normalize_poly.comp pad_poly) (const ([[]] : CNF Nat))).of_enc_eq
    (fun _ => rfl)

theorem reduce_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ reduce f ∈ fixedSAT := by
  change (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable ↔ (input f).Satisfiable
  rw [← widthCheck_iff]
  by_cases fits : widthCheck f = true
  · simpa [input,fits] using ((normalize_sat (pad f)).trans (pad_sat f)).symm
  · have impossible : ¬ CNF.Satisfiable ([[]] : CNF Nat) := by
      rintro ⟨_,absurd⟩
      exact Bool.noConfusion absurd
    simp [input,fits,impossible]

theorem reduction : PolyTimeReducible C encFixed ThreeSAT fixedSAT :=
  ⟨reduce,reduce_poly,reduce_exact⟩

theorem fixed_complete : NPComplete encFixed fixedSAT := by
  have project : ComputableInPolyTime (fun p : Fixed => p.1) encFixed C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encFixed C fixedSAT ThreeSAT :=
    ⟨Subtype.val,project,fun p => by
      change p.1.Satisfiable ↔ (∀ r ∈ p.1,r.length ≤ 3) ∧ p.1.Satisfiable
      exact (and_iff_right p.2.1).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans reduction⟩

theorem P_eq_NP_of_fixed_solver (ask : Fixed → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ f, ask f = true ↔ f.val.Satisfiable)
    {InputType : Type} (enc : InputType ↪ List Bool) : P enc = NP enc :=
  fixed_complete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun f => (correct f).symm⟩) enc

end CanonicalResidual.NonGrowingPivot.FixedPoint
