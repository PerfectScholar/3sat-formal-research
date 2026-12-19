import ResidualAffineDenialPhaseCover
import ResidualAffineDenialFusionNative
import ResidualAffineBoundedOverlapNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseLearning (pin_poly)
open AffineClauseVolume (deny_poly)
open ClosedComponentSqueeze (assignments_poly)

private abbrev C := encCNF
private abbrev G := encSystem
private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev A := encList N
private abbrev W := encList B
private abbrev T := encPair Q R
private abbrev P := encPair T A
private abbrev O := encOption R

theorem fixed_poly : ComputableInPolyTime fixed (encPair T R) G := by
  let p := fst T R
  have pins := (map pin_poly).comp (snd T R)
  exact listAppend' (listAppend' pins (deny_poly.comp p.snd')) p.fst'.fst'

theorem emptyOrCovered_poly : ComputableInPolyTime emptyOrCovered Q B := by
  let q := fst Q R
  have test := containsDenial_poly.comp (q.fst'.prod ((const ([] : Row)).prod (snd Q R)))
  have any := anyWithInput (test := fun (p : Query) c => containsDenial (p.1,([],c))) (snd G C) test
  exact bool_or' (bool_not.comp (XORSAT.computableInPolyTime_solve.comp (fst G C))) any

theorem coversOn_poly : ComputableInPolyTime coversOn P B := by
  let axes := snd T A
  let p := fst P W
  have width := unary_le' ((length_list N).comp axes) (const 3)
  have pins := (zip N B).comp (p.snd'.prod (snd P W))
  have q := (fixed_poly.comp (p.fst'.prod pins)).prod p.fst'.fst'.snd'
  have every := allWithInput (test := fun (p : Probe) w => emptyOrCovered (fixed (p.1,p.2.zip w),p.1.1.2))
    ((assignments_poly 3).comp axes) (emptyOrCovered_poly.comp q)
  exact bool_and' width every

theorem axes_poly : ComputableInPolyTime axes Q (encList A) :=
  (map (map (fst N B))).comp pool_poly

theorem discovers_poly : ComputableInPolyTime discovers T B :=
  anyWithInput (test := fun (p : Target) ns => coversOn (p,ns))
    (axes_poly.comp (fst Q R)) (coversOn_poly.comp ((fst T A).prod (snd T A)))

theorem kept_poly : ComputableInPolyTime kept T C := by
  let p := fst T R
  have test := containsDenial_poly.comp (p.fst'.fst'.prod ((snd T R).prod p.snd'))
  exact filterWithInput (test := fun (p : Target) c => !containsDenial (p.1.1,(c,p.2)))
    (fst Q R).snd' (bool_not.comp test)

theorem replace_poly : ComputableInPolyTime replace T C := cons' (snd Q R) kept_poly

theorem good_poly : ComputableInPolyTime good T B := by
  let len := length_list R
  have small := unary_lt' (len.comp replace_poly) (len.comp (fst Q R).snd')
  exact bool_and' small discovers_poly

theorem whole_poly : ComputableInPolyTime whole T B :=
  bool_and' ((listIsEmpty' R).comp kept_poly) good_poly

attribute [local irreducible] whole good kept replace

theorem pickTarget_poly : ComputableInPolyTime pickTarget Q O := by
  have first := findWithInput (test := fun (q : Query) r => whole (q,r)) pool_poly whole_poly
  have next := findWithInput (test := fun (q : Query) r => good (q,r)) pool_poly good_poly
  have stay := (optionSome R).comp (snd Q R)
  exact (optionElimWithInput (body := fun (_ : Query) r => some r) first next stay).of_enc_eq
    (fun q => by unfold pickTarget; cases (pool q).find? (fun t => whole (q,t)) <;> rfl)

theorem contract_poly : ComputableInPolyTime contract Q C :=
  optionElimWithInput (body := fun (q : Query) t => replace (q,t)) pickTarget_poly (snd G C) replace_poly

def solve (q : Query) : Option Bool :=
  AffineClauseVolume.BoundedOverlap.solve (q.1,contract q)

theorem solve_exact {q : Query} {b : Bool} (has : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q :=
  (AffineClauseVolume.BoundedOverlap.solve_exact has).trans (exists_congr fun a =>
    and_congr_right fun ha => by rw [contract_exact q ha])

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) :=
  AffineClauseVolume.BoundedOverlap.solve_poly.comp ((fst G C).prod contract_poly)

def decideCNF (f : CNF Nat) : Option Bool := solve (AffineClauseBatch.body f).2

theorem decideCNF_exact {f : CNF Nat} {b : Bool} (has : decideCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact has).trans (exists_congr (AffineClauseBatch.body_exact f))

theorem decideCNF_poly : ComputableInPolyTime decideCNF C (encOption B) :=
  solve_poly.comp (AffineClauseBatch.body_poly.snd')

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.contract_poly
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.decideCNF_exact
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.decideCNF_poly
