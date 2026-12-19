import ResidualAffinePhaseMaskGramAlternationRun
import ResidualAffinePhaseMaskGramDifferenceRun

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encNames)
open AffineClauseVolume (deny)

set_option maxHeartbeats 1700000

private abbrev T := encTable
private abbrev G := encSystem
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev N := encNat
private abbrev Ns := encNames
private abbrev B := encBool
private abbrev O := encOption T
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encQuery
private abbrev A := encPair U Q
private abbrev Result := encOption B

private theorem seed_poly : ComputableInPolyTime (fun q : Query => start q.1) Q T :=
  cons' ((fst G C).prod (const (1 : Int) (encOut := I))) (const ([] : Table))

theorem vocabulary_poly : ComputableInPolyTime vocabulary Q Ns := by
  have rest := (map (AffineClauseVolume.deny_poly.prod (const (1 : Int) (encOut := I)))).comp (snd G C)
  exact Support.names_poly.comp (cons' ((fst G C).prod (const (1 : Int) (encOut := I))) rest)

theorem envelopeBits_poly : ComputableInPolyTime envelopeBits Ns U := by
  let len := length_list N
  let bits := encoding_length Ns
  have width := unary_add' (unary_mul' (const 2) bits) (const 1)
  have rows := unary_add' (unary_mul' (const 4) (unary_mul' len width)) (const 5)
  exact unary_mul' len rows

theorem chainBits_poly : ComputableInPolyTime chainBits Ns U := by
  let n := unary_add' (length_list N) (const 2)
  let system := unary_mul' (const 2) envelopeBits_poly
  let entry := unary_add' (unary_add' system (const coefficientWidth)) (const 1)
  exact unary_mul' n (unary_add' (unary_mul' (const 2) entry) (const 1))

theorem capFor_poly : ComputableInPolyTime capFor Q U :=
  unary_add' ((encoding_length T).comp seed_poly) (chainBits_poly.comp vocabulary_poly)

attribute [local irreducible] pack clip in
theorem repack_poly : ComputableInPolyTime (fun p : Nat × Table => repack p.1 p.2) (encPair U T) O := by
  let arg := encPair U T
  have prog := optionElimWithInput (body := fun p : Nat × Table => fun ts => clip p.1 ts)
    (pack_poly.comp (snd U T)) (const none) (SignedCoverStream.clip_poly.comp
      ((fst arg T).fst'.prod (snd arg T)))
  exact prog.of_enc_eq (fun p => by
    unfold repack
    cases h : pack p.2 <;> simp [Function.comp_apply,h,Option.elim])

attribute [local irreducible] repack step in
theorem advance_poly :
    ComputableInPolyTime (fun p : (Nat × Option Table) × Row => advance p.1.1 p.1.2 p.2)
      (encPair (encPair U O) R) O := by
  let ctx := fst (encPair (encPair U O) R) T
  let data := snd (encPair (encPair U O) R) T
  let next := step_poly.comp (data.prod ctx.snd')
  have prog := optionElimWithInput (body := fun (p : (Nat × Option Table) × Row) ts =>
    repack p.1.1 (step ts p.2)) (fst (encPair U O) R).snd' (const none)
    (repack_poly.comp (ctx.fst'.fst'.prod next))
  exact prog.of_enc_eq (fun p => by cases p.1.2 <;> rfl)

theorem advance_size (cap : Nat) (curr : Option Table) (c : Row) :
    (O (advance cap curr c)).length ≤ cap + 1 := by
  cases curr with
  | none => simp [advance,O]
  | some ts =>
    cases h : pack (step ts c) with
    | none => simp [advance,repack,h,O]
    | some next => simpa [advance,repack,h] using clip_size cap next

theorem bounded_poly : ComputableInPolyTime (fun p : Nat × Query => bounded p.1 p.2) A O := by
  let ctx := fst (encPair A O) R
  let q := snd U Q
  have seed := SignedCoverStream.clip_poly.comp ((fst U Q).prod (seed_poly.comp q))
  have next := advance_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd (encPair A O) R))
  refine foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := O)
    (list := fun p : Nat × Query => p.2.2) (step := fun p : Nat × Query => advance p.1)
    (growth := fun p => p.1 + 1) seed ⟨q.snd',next,inferInstance,inferInstance⟩ ⟨?_,?_⟩
  · have h : PolyBounded (fun p : Nat × Query => (A p).length) Prod.fst := by
      simpa only [U,encUnary_apply,List.length_replicate] using (fst U Q).polyBounded_length
    exact h.add (.const 1)
  · exact fun p state c _ => (advance_size p.1 state c).trans (Nat.le_add_left _ _)

attribute [local irreducible] bounded total in
theorem decideBounded_poly :
    ComputableInPolyTime (fun p : Nat × Query => decideBounded p.1 p.2) A Result := by
  have weight := total_poly.comp (snd A T)
  have body : ComputableInPolyTime (fun p : (Nat × Query) × Table => some (decide (total p.2 ≠ 0)))
      (encPair A T) Result := by
    exact ((optionSome B).comp (bool_not.comp (intBin_isZero.comp weight))).of_enc_eq (by intro p; simp)
  have prog := optionElimWithInput (body := fun (_ : Nat × Query) ts => some (decide (total ts ≠ 0)))
    bounded_poly (const none) body
  exact prog.of_enc_eq (fun p => by unfold decideBounded; cases bounded p.1 p.2 <;> rfl)

def decideQuery (q : Query) : Option Bool := decideBounded (capFor q) q

theorem decideQuery_iff (q : Query) : (∃ b, decideQuery q = some b) ↔ PrefixRepresentable q := by
  change (∃ b, (bounded (capFor q) q).map _ = some b) ↔ PrefixRepresentable q
  rw [← bounded_cap_iff]
  cases bounded (capFor q) q with
  | none => simp
  | some ts => exact ⟨fun _ => ⟨ts,rfl⟩,fun _ => ⟨decide (total ts ≠ 0),rfl⟩⟩

theorem decideQuery_poly : ComputableInPolyTime decideQuery Q Result :=
  decideBounded_poly.comp (capFor_poly.prod id')

def solve (q : Query) : Option Bool := (decideQuery q).orElse fun _ => Difference.solve q

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases h : decideQuery q with
  | none => exact Difference.solve_exact (by simpa [solve,h] using hit)
  | some ans =>
    have e : ans = b := by simpa [solve,h] using hit
    exact e ▸ decideBounded_exact h

theorem solve_extends {q : Query} {b : Bool} (prev : Difference.solve q = some b) :
    solve q = some b := by
  cases h : decideQuery q with
  | none => simpa [solve,h] using prev
  | some new =>
    have agree := (decideBounded_exact (show decideBounded (capFor q) q = some new from h)).trans
      (Difference.solve_exact prev).symm
    have e : new = b := Bool.eq_iff_iff.mpr agree
    simp [solve,h,e]

attribute [local irreducible] decideQuery Difference.solve in
theorem solve_poly : ComputableInPolyTime solve Q Result := by
  have prog := optionElimWithInput (body := fun (_ : Query) b => some b) decideQuery_poly
    Difference.solve_poly ((optionSome B).comp (snd Q B))
  exact prog.of_enc_eq (fun q => by unfold solve; cases decideQuery q <;> rfl)

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C Result :=
  solve_poly.comp MinimumClause.ofCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
