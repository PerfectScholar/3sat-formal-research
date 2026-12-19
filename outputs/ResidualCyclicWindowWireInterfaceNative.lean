import ResidualCyclicWindowWireInterface
import ResidualCyclicWindowImplicationBarrierNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier
  (width decideCNF decideWithPolyBudget decideWithPolyBudget_poly
    decideWithPolyBudget_exact decideWithPolyBudget_of_width)

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := encClause N
private abbrev Ns := encList N
private abbrev Groups := encList Ns

theorem wireRepresentative_poly : ComputableInPolyTime
    (fun p : List (List Nat) × Nat => wireRepresentative p.1 p.2) (encPair Groups N) N := by
  let test := anyWithInput (test := fun (p : (List (List Nat) × Nat) × List Nat) x => p.1.2 == x)
    (snd (encPair Groups N) Ns)
    (beq (fst (encPair (encPair Groups N) Ns) N).fst'.snd' (snd (encPair (encPair Groups N) Ns) N))
  let group := findWithInput (test := fun (p : List (List Nat) × Nat) g => g.contains p.2)
    (fst Groups N) (test.of_enc_eq (fun p => by rw [List.contains_eq_any_beq]))
  let matched := optionGetDWithInput group (const ([] : List Nat))
  let head := (head? (enc := N) (encL := Ns)).comp matched
  exact (optionGetDWithInput head (snd Groups N)).of_enc_eq (fun p => by
    simp only [wireRepresentative,List.headD_eq_head?_getD,Function.comp_apply])

theorem wireQuotient_poly : ComputableInPolyTime wireQuotient encCopyQuery C := by
  let row := snd encCopyQuery R
  let env := fst (encPair encCopyQuery R) (encPair N B)
  let lit := snd (encPair encCopyQuery R) (encPair N B)
  let name := wireRepresentative_poly.comp (env.fst'.snd'.snd'.prod lit.fst')
  let result := name.prod lit.snd'
  have clause : ComputableInPolyTime
      (fun p : CopyQuery × Clause Nat => p.2.relabel (wireRepresentative p.1.2.2))
      (encPair encCopyQuery R) R :=
    mapWithInput (f := fun (p : CopyQuery × Clause Nat) (l : Literal Nat) =>
      (wireRepresentative p.1.2.2 l.1,l.2)) row result
  exact mapWithInput (f := fun (q : CopyQuery) r => r.relabel (wireRepresentative q.2.2))
    (id' (encIn := encCopyQuery)).fst' clause

def wireDistinct (q : CopyQuery) : Bool := q.2.2.flatten.dedup == q.2.2.flatten

theorem wireDistinct_exact (q : CopyQuery) : wireDistinct q = true ↔ q.2.2.flatten.Nodup := by
  rw [wireDistinct,beq_iff_eq,List.dedup_eq_self]

theorem wireDistinct_poly : ComputableInPolyTime wireDistinct encCopyQuery B := by
  let names := (flatten N).comp (id' (encIn := encCopyQuery)).snd'.snd'
  exact beq ((AutarkyProfile.dedup_poly N).comp names) names

def wireFrontier (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then decideWithPolyBudget d (wireQuotient q) else none

theorem wireFrontier_poly (d : Nat) : ComputableInPolyTime (wireFrontier d) encCopyQuery (encOption B) :=
  wireDistinct_poly.ite ((decideWithPolyBudget_poly d).comp wireQuotient_poly) (const none)

theorem wireFrontier_exact {d : Nat} {q : CopyQuery} {b : Bool}
    (ok : wireFrontier d q = some b) : b = true ↔ (wiredFormula q).Satisfiable := by
  unfold wireFrontier at ok
  split at ok
  · rename_i distinct
    exact (decideWithPolyBudget_exact ok).trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct))
  · contradiction

theorem wireFrontier_of_width {d : Nat} {q : CopyQuery} (distinct : q.2.2.flatten.Nodup)
    (wide : ∀ r ∈ q.1, r.length ≤ 3)
    (fits : 2^(width [] (wireQuotient q)) ≤ ((C (wireQuotient q)).length+1)^d) :
    wireFrontier d q = some (decideCNF (wireQuotient q)) := by
  simp only [wireFrontier,(wireDistinct_exact q).mpr distinct,ite_true]
  exact decideWithPolyBudget_of_width (wireQuotient_ternary wide) fits

theorem wireFrontier_of_log_width {d : Nat} {q : CopyQuery} (distinct : q.2.2.flatten.Nodup)
    (wide : ∀ r ∈ q.1, r.length ≤ 3)
    (fits : width [] (wireQuotient q) ≤ d * Nat.log 2 ((C (wireQuotient q)).length+1)) :
    wireFrontier d q = some (decideCNF (wireQuotient q)) := by
  apply wireFrontier_of_width distinct wide
  let n := (C (wireQuotient q)).length+1
  have powered := Nat.pow_le_pow_right (n := 2) (by decide) fits
  rw [Nat.mul_comm d (Nat.log 2 n),pow_mul] at powered
  exact powered.trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)) d)

theorem wireFrontier_rejects_copy_conflict :
    wireFrontier 1 (presentForReduction [[(0,false)],[(0,true)]]) = some false := by decide

theorem wireFrontier_accepts_copy_agreement :
    wireFrontier 1 (presentForReduction [[(0,false)],[(0,false)]]) = some true := by decide

#print axioms wireRepresentative_poly
#print axioms wireQuotient_poly
#print axioms wireDistinct_exact
#print axioms wireFrontier_poly
#print axioms wireFrontier_exact
#print axioms wireFrontier_of_width
#print axioms wireFrontier_of_log_width
#print axioms wireFrontier_rejects_copy_conflict
#print axioms wireFrontier_accepts_copy_agreement

end CanonicalResidual.SettledCutBarriers.CyclicWindow
