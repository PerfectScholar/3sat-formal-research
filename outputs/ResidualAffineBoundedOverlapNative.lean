import ResidualAffineBoundedOverlap
import ResidualAffineDisjointCoverNative
import ResidualAffineClauseBatchNative

namespace CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)

private abbrev R := BatchBinary.encRow
private abbrev T := encPair R encCNF
private abbrev P := encPair R R
private abbrev TP := encPair encSystem T
private abbrev PP := encPair encSystem P
private abbrev CP := encPair encSystem (encPair R P)
private abbrev I := encPair R encUnary

theorem tails_poly : ComputableInPolyTime tails encCNF (encList T) := by
  let f := fst encCNF I
  let i := snd encCNF I
  have drop := listDropWithInput f (unary_add' i.snd' (const 1))
  exact mapWithInput (f := fun (f : CNF Nat) (i : Row × Nat) => (i.1,f.drop (i.2+1)))
    (zipIdx R) (i.fst'.prod drop)

theorem fromHead_poly : ComputableInPolyTime fromHead T (encList P) :=
  mapWithInput (f := fun (t : Tail) d => (t.1,d)) (snd R encCNF) ((fst T R).fst'.prod (snd T R))

theorem pairs_poly : ComputableInPolyTime pairs encCNF (encList P) :=
  flatMapWithInput (f := fun (_ : CNF Nat) t => fromHead t) tails_poly (fromHead_poly.comp (snd encCNF T))

theorem clashes_poly : ComputableInPolyTime clashes CP encBool := by
  let clauses := snd encSystem (encPair R P)
  have append := listAppend' (listAppend' clauses.fst' clauses.snd'.fst') clauses.snd'.snd'
  have build := listAppend' (deny_poly.comp append) (fst encSystem (encPair R P))
  exact XORSAT.computableInPolyTime_solve.comp build

theorem free_poly : ComputableInPolyTime free TP encBool := by
  let ctx := fst TP P
  have query := ctx.fst'.prod (ctx.snd'.fst'.prod (snd TP P))
  exact allWithInput (test := fun (p : AffineRows.Equations × Tail) de => !clashes (p.1,(p.2.1,de)))
    (pairs_poly.comp (snd encSystem T).snd') (bool_not.comp (clashes_poly.comp query))

theorem shallow_poly : ComputableInPolyTime shallow encQuery encBool :=
  allWithInput (test := fun (q : Query) tail => free (q.1,tail))
    (tails_poly.comp (snd encSystem encCNF)) (free_poly.comp ((fst encQuery T).fst'.prod (snd encQuery T)))

theorem singleWeight_poly : ComputableInPolyTime singleWeight encQuery encNat := by
  let p := fst encQuery R
  have weights := mapWithInput (f := fun (q : Query) c => weight 6 q.1 c)
    (snd encSystem encCNF) ((weight_poly 6).comp (p.fst'.prod (snd encQuery R)))
  exact binary_sum.comp weights

theorem pairWeight_poly : ComputableInPolyTime pairWeight PP encNat := by
  let rows := snd encSystem P
  exact (weight_poly 6).comp ((fst encSystem P).prod (listAppend' rows.fst' rows.snd'))

theorem doubleWeight_poly : ComputableInPolyTime doubleWeight encQuery encNat := by
  let p := fst encQuery P
  have weights := mapWithInput (f := fun (q : Query) de => pairWeight (q.1,de))
    (pairs_poly.comp (snd encSystem encCNF)) (pairWeight_poly.comp (p.fst'.prod (snd encQuery P)))
  exact binary_sum.comp weights

attribute [local irreducible] XORSAT.solve fits shallow singleWeight doubleWeight

theorem solve_poly : ComputableInPolyTime solve encQuery (encOption encBool) := by
  have live := XORSAT.computableInPolyTime_solve.comp (fst encSystem encCNF)
  have verdict := (optionSome encBool).comp (binary_lt' singleWeight_poly (binary_add' (const 64) doubleWeight_poly))
  have branch := (bool_and' fits_poly shallow_poly).ite verdict (const none)
  exact (live.ite branch (const (some false))).of_enc_eq (fun _ => rfl)

def decideCNF (f : CNF Nat) : Option Bool := solve (AffineClauseBatch.body f).2

theorem decideCNF_exact {f : CNF Nat} {b : Bool} (has : decideCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact has).trans (exists_congr (AffineClauseBatch.body_exact f))

theorem decideCNF_poly : ComputableInPolyTime decideCNF encCNF (encOption encBool) :=
  solve_poly.comp (AffineClauseBatch.body_poly.snd')

end CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap

#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap.decideCNF_exact
#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap.decideCNF_poly
