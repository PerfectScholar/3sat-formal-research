import ResidualFourLiteralCollapseBalanced
import ResidualScopeGuardStarLinearNative

namespace CanonicalResidual.FourLiteralCollapse.TemplatePadding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseLinearPadding (home localName)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit

private theorem home_poly : ComputableInPolyTime home N N := binary_mul' (const 16) id'

private theorem gadget_poly (T : Template) : ComputableInPolyTime (gadget T) N C := by
  let ctx := encPair N R
  let k := snd ctx L
  let root := (fst ctx L).fst'
  have coded : ComputableInPolyTime (fun p : (Nat × Clause Nat) × Literal Nat => localName p.1.1 p.2.1)
      (encPair ctx L) N := binary_add' (home_poly.comp root) k.fst'
  have relabelRow := mapWithInput (f := fun (p : Nat × Clause Nat) l => (localName p.1 l.1,l.2))
    (snd N R) (coded.prod k.snd')
  exact (mapWithInput (f := fun v r => Clause.relabel (localName v) r)
    (const (encIn := N) (encOut := C) T.table) relabelRow).of_enc_eq (fun _ => rfl)

theorem pad_poly (T : Template) : ComputableInPolyTime (pad T) C C := by
  have newLit : ComputableInPolyTime (fun l : Literal Nat => (home l.1,l.2)) L L :=
    (home_poly.comp (fst N encBool)).prod (snd N encBool)
  have body := map (map newLit)
  have guards := flatMapWithInput (f := fun (_ : CNF Nat) v => gadget T v)
    (CNF.computableInPolyTime_distinctVars N) ((gadget_poly T).comp (snd C N))
  exact (listAppend' body guards).of_enc_eq (fun _ => rfl)

end CanonicalResidual.FourLiteralCollapse.TemplatePadding

namespace CanonicalResidual.FourLiteralCollapse.Balanced

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

private abbrev C := encCNF

abbrev Fixed := {f : CNF Nat // HornPair.LinearThree f ∧ AutarkyProfile.prepare f = f ∧ pick f = none}

def encFixed : Fixed ↪ List Bool := (Function.Embedding.subtype _).trans C

def fixedSAT : Set Fixed := {f | f.1.Satisfiable}

theorem both_stages_fixed (f : Fixed) : reduce (AutarkyProfile.prepare f.1) = f.1 := by
  simp only [f.2.2.1,reduce,f.2.2.2,Option.elim_none]

def toFixed (f : CNF Nat) : Fixed :=
  ⟨pad (LinearEncoding.reduce f),TemplatePadding.pad_linear template (LinearEncoding.reduce_linear f).1,
    profile_fixed _,pad_declines (LinearEncoding.reduce_linear f).1⟩

theorem toFixed_poly : ComputableInPolyTime toFixed C encFixed :=
  ((TemplatePadding.pad_poly template).comp LinearEncoding.reduce_poly).of_enc_eq (fun _ => rfl)

theorem toFixed_correct (f : CNF Nat) : (toFixed f).1.Satisfiable ↔ f ∈ EUThreeSAT :=
  (TemplatePadding.pad_sat template (LinearEncoding.reduce f)).trans (LinearEncoding.reduce_preserves f)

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

end CanonicalResidual.FourLiteralCollapse.Balanced
