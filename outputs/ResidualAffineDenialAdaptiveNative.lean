import ResidualAffineDenialAdaptive
import ResidualAffineDenialPhaseCoverNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseLearning (pin_poly)
open AffineClauseVolume (deny_poly)

private abbrev C := encCNF
private abbrev G := encSystem
private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev A := encList N
private abbrev T := encPair Q R
private abbrev I := encPair A Q
private abbrev O := encOption R
private abbrev V := encOption B

theorem pinState_poly (b : Bool) : ComputableInPolyTime (fun p : Query × Nat => pinState p.1 p.2 b)
    (encPair Q N) Q := by
  let q := fst Q N
  have one := pin_poly.comp ((snd Q N).prod (const b))
  exact (cons' one q.fst').prod q.snd'

theorem check_poly (k : Nat) : ComputableInPolyTime (fun p : Axis × Query => check k p.1 p.2) I B := by
  induction k with
  | zero => exact PhaseCover.emptyOrCovered_poly.comp (snd A Q)
  | succ k ih =>
    let p := fst I N
    let v := snd I N
    let q := p.snd'.prod v
    have left := ih.comp (p.fst'.prod ((pinState_poly false).comp q))
    have right := ih.comp (p.fst'.prod ((pinState_poly true).comp q))
    have choose := anyWithInput
      (test := fun (p : Axis × Query) v => check k p.1 (pinState p.2 v false) &&
        check k p.1 (pinState p.2 v true)) (fst A Q) (bool_and' left right)
    exact bool_or' (PhaseCover.emptyOrCovered_poly.comp (snd A Q)) choose

theorem sliceBase_poly : ComputableInPolyTime sliceBase T Q := by
  let p := fst Q R
  exact (listAppend' (deny_poly.comp (snd Q R)) p.fst').prod p.snd'

private theorem labels_poly : ComputableInPolyTime labels Q A := by
  have board := AffineRows.labels_poly.comp (fst G C)
  have body := (CNF.computableInPolyTime_distinctVars encNat).comp (snd G C)
  exact (AutarkyProfile.dedup_poly N).comp (listAppend' board body)

theorem accepts_poly (k : Nat) : ComputableInPolyTime (accepts k) T B :=
  (check_poly k).comp ((labels_poly.comp (fst Q R)).prod sliceBase_poly)

theorem good_poly (k : Nat) : ComputableInPolyTime (good k) T B := by
  let len := length_list R
  have short := unary_lt' (len.comp PhaseCover.replace_poly) (len.comp (fst Q R).snd')
  exact bool_and' short (accepts_poly k)

theorem whole_poly (k : Nat) : ComputableInPolyTime (whole k) T B :=
  bool_and' ((listIsEmpty' R).comp PhaseCover.kept_poly) (good_poly k)

attribute [local irreducible] good whole replace

theorem pick_poly (k : Nat) : ComputableInPolyTime (pick k) Q O := by
  have first := findWithInput (test := fun (q : Query) t => whole k (q,t)) pool_poly (whole_poly k)
  have next := findWithInput (test := fun (q : Query) t => good k (q,t)) pool_poly (good_poly k)
  have stay := (optionSome R).comp (snd Q R)
  exact (optionElimWithInput (body := fun (_ : Query) r => some r) first next stay).of_enc_eq
    (fun q => by unfold pick; cases (pool q).find? (fun t => whole k (q,t)) <;> rfl)

theorem contract_poly (k : Nat) : ComputableInPolyTime (contract k) Q C :=
  optionElimWithInput (body := fun (q : Query) t => replace (q,t))
    (pick_poly k) (snd G C) PhaseCover.replace_poly

def direct (k : Nat) (q : Query) : Option Bool :=
  AffineClauseVolume.BoundedOverlap.solve (q.1,contract k q)

theorem direct_exact {k : Nat} {q : Query} {b : Bool} (hit : direct k q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q :=
  (AffineClauseVolume.BoundedOverlap.solve_exact hit).trans (exists_congr fun a =>
    and_congr_right fun ha => by rw [contract_exact k q ha])

theorem direct_poly (k : Nat) : ComputableInPolyTime (direct k) Q V :=
  AffineClauseVolume.BoundedOverlap.solve_poly.comp ((fst G C).prod (contract_poly k))

def solve (k : Nat) (q : Query) : Option Bool :=
  (direct k q).orElse fun _ => PhaseCover.solve q

theorem solve_exact {k : Nat} {q : Query} {b : Bool} (hit : solve k q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases h : direct k q with
  | none => exact PhaseCover.solve_exact (by simpa [solve,h] using hit)
  | some c =>
    have eq : c = b := by simpa [solve,h] using hit
    exact eq ▸ direct_exact h

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Q V := by
  have stay := (optionSome B).comp (snd Q B)
  exact (optionElimWithInput (body := fun (_ : Query) r => some r) (direct_poly k)
    PhaseCover.solve_poly stay).of_enc_eq (fun q => by unfold solve; cases direct k q <;> rfl)

def decideCNF (f : CNF Nat) : Option Bool := solve 4 (AffineClauseBatch.body f).2

theorem decideCNF_exact {f : CNF Nat} {b : Bool} (hit : decideCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (AffineClauseBatch.body_exact f))

theorem decideCNF_poly : ComputableInPolyTime decideCNF C V :=
  (solve_poly 4).comp (AffineClauseBatch.body_poly.snd')

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.check_poly
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.decideCNF_exact
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.decideCNF_poly
