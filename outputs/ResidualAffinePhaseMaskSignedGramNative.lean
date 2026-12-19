import ResidualAffinePhaseMaskSignedGramSolve
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encEqn)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1800000

private abbrev T := encTable
private abbrev E := encEntry
private abbrev G := encSystem
private abbrev I := encIntBin
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev W := encPair G T
private abbrev A := encPair T G
private abbrev O := encOption T
private abbrev C := encCNF
private abbrev Q := encQuery
private abbrev H := encPair U Q
private abbrev R := BatchBinary.encRow
private abbrev Route := encOption B

theorem multiply_poly : ComputableInPolyTime multiply (encPair E E) E := by
  let x := fst E E
  let y := snd E E
  exact (listAppend' x.fst' y.fst').prod (intBin_mul' x.snd' y.snd')

attribute [local irreducible] multiply in
theorem product_poly : ComputableInPolyTime product (encPair T T) T := by
  let args := encPair (encPair T T) E
  let ctx := fst args E
  let row := snd args E
  have mul := multiply_poly.comp (ctx.snd'.prod row)
  have inner := mapWithInput (f := fun (p : (Table × Table) × Entry) y => multiply (p.2,y))
    (fst (encPair T T) E).snd' mul
  exact flatMapWithInput (f := fun (p : Table × Table) x => p.2.map (fun y => multiply (x,y))) (fst T T) inner

theorem energy_poly : ComputableInPolyTime energy T I :=
  total_poly.comp (product_poly.comp (id'.prod id'))

theorem scaledSum_poly : ComputableInPolyTime scaledSum (encPair U T) I :=
  intBin_sum.comp (mapWithInput (f := fun (p : Nat × Table) t => weighted (p.1,t))
    (snd U T) (weighted_poly.comp ((fst (encPair U T) E).fst'.prod (snd (encPair U T) E))))

theorem quot_poly : ComputableInPolyTime quot (encPair I N) I := by
  let x := fst I N
  let d := snd I N
  have sign := intBin_isNeg.comp x
  have mag := binary_div' (intBin_natAbs.comp x) d
  exact (intBin_signMagnitude' sign mag).of_enc_eq (fun p => by simp [quot,Function.comp_apply])

theorem denomBudget_poly : ComputableInPolyTime denomBudget W U :=
  unary_add' ((length_list encEqn).comp (fst G T)) (sizeBudget_poly.comp (snd G T))

attribute [local irreducible] quot scaledSum denomBudget in
theorem anchorWeight_poly : ComputableInPolyTime anchorWeight W I := by
  let H := fst G T
  have top := scaledSum_poly.comp (denomBudget_poly.prod (snd G T))
  let cuts := H
  have live := XORSAT.computableInPolyTime_solve.comp cuts
  have rank := (length_list encEqn).comp (AffineRelativeBasis.select_poly.comp
    ((const ([] : Equations) (encOut := G)).prod cuts))
  have bot := live.ite (binary_pow' (const 2) (unary_sub' denomBudget_poly rank)) (const 0)
  exact (quot_poly.comp (top.prod bot)).of_enc_eq (fun p => by
    simp [anchorWeight,SmallCoverage.mass,SmallCoverage.scale])

attribute [local irreducible] implies in
theorem below_poly : ComputableInPolyTime below A T := by
  let ctx := fst A E
  let t := snd A E
  have test : ComputableInPolyTime (fun p : (Table × Equations) × Entry => implies (p.2.1,p.1.2))
      (encPair A E) B := SignedCoverStream.implies_poly.comp (t.fst'.prod ctx.snd')
  exact filterWithInput (test := fun (p : Table × Equations) t => implies (t.1,p.2))
    (fst T G) test

attribute [local irreducible] implies in
theorem outside_poly : ComputableInPolyTime outside A T := by
  let ctx := fst A E
  let t := snd A E
  have test : ComputableInPolyTime (fun p : (Table × Equations) × Entry => implies (p.2.1,p.1.2))
      (encPair A E) B := SignedCoverStream.implies_poly.comp (t.fst'.prod ctx.snd')
  exact filterWithInput (test := fun (p : Table × Equations) t => !implies (t.1,p.2))
    (fst T G) (bool_not.comp test)

theorem replacement_poly : ComputableInPolyTime replacement E T :=
  ite_decide (intBin_isZero.comp (snd G I)) (const ([] : Table)) (cons' id' (const ([] : Table)))

attribute [local irreducible] below outside replacement energy anchorWeight in
theorem attempt_poly : ComputableInPolyTime attempt A O := by
  let ctx := encPair A T
  let raw := fst ctx I
  let p := raw.fst'
  let group := raw.snd'
  let w := snd ctx I
  have shared := (id' (encIn := ctx)).prod (anchorWeight_poly.comp ((fst A T).snd'.prod (snd A T)))
  have many := unary_le' (const 2) ((length_list E).comp group)
  have delta := p.snd'.prod (intBin_neg.comp w)
  have terms := listAppend' group (cons' delta (const ([] : Table)))
  have zero := intBin_isZero.comp (energy_poly.comp terms)
  have result := listAppend' (outside_poly.comp p)
    (replacement_poly.comp (p.snd'.prod w))
  have prog := ite_decide (decide_and many zero) ((optionSome T).comp result) (const none)
  have machine := prog.comp (shared.comp (id'.prod below_poly))
  exact machine.of_enc_eq (fun p => by
    by_cases h : 2 ≤ (below p).length ∧ energy (errorTerms (p.2,below p)) = 0 <;>
      simp only [attempt,errorTerms,Function.comp_apply,errorTerms] at h ⊢ <;>
      simp [h])

attribute [local irreducible] attempt in
theorem pick_poly : ComputableInPolyTime pick T O :=
  findSome_poly (offer := fun ts h => attempt (ts,h)) (map (fst G I)) attempt_poly

attribute [local irreducible] pick in
theorem reduce_poly : ComputableInPolyTime reduce T T :=
  optionGetDWithInput pick_poly id'

attribute [local irreducible] Parallel.polish reduce step in
theorem advance_poly : ComputableInPolyTime (fun p : (Nat × Option Table) × Row => advance p.1.1 p.1.2 p.2)
    (encPair (encPair U O) R) O := by
  let ctx := fst (encPair (encPair U O) R) T
  let arg := snd (encPair (encPair U O) R) T
  have next := reduce_poly.comp (step_poly.comp (arg.prod ctx.snd'))
  have body := Parallel.polish_poly.comp (ctx.fst'.fst'.prod next)
  have prog := optionElimWithInput
    (body := fun (p : (Nat × Option Table) × Row) ts => Parallel.polish p.1.1 (reduce (step ts p.2)))
    (fst (encPair U O) R).snd' (const none) body
  exact prog.of_enc_eq (fun p => by cases p.1.2 <;> rfl)

private theorem advance_growth (cap : Nat) (s : Option Table) (c : Row) :
    (O (advance cap s c)).length ≤ (O s).length + (cap+1) := by
  cases hit : advance cap s c with
  | none => simp [O]
  | some out =>
    have h := advance_fits hit
    change (T out).length ≤ cap at h
    simp only [O,encOption_some,List.length_cons]
    omega

theorem bounded_poly : ComputableInPolyTime (fun p : Nat × Query => bounded p.1 p.2) H O := by
  let ctx := fst (encPair H O) R
  let q := snd U Q
  have init := cons' (q.fst'.prod (const (1 : Int) (encOut := I))) (const ([] : Table))
  have seed := SignedCoverStream.clip_poly.comp ((fst U Q).prod init)
  have update := advance_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd (encPair H O) R))
  refine foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := O)
    (list := fun p : Nat × Query => p.2.2) (step := fun p : Nat × Query => advance p.1)
    (growth := fun p => p.1 + 1) seed ⟨q.snd',update,inferInstance,inferInstance⟩ ⟨?_,?_⟩
  · have h : PolyBounded (fun p : Nat × Query => (H p).length) Prod.fst := by
      simpa only [U,encUnary_apply,List.length_replicate] using (fst U Q).polyBounded_length
    exact h.add (.const 1)
  · exact fun p s c _ => advance_growth p.1 s c

attribute [local irreducible] bounded total in
theorem decideBounded_poly : ComputableInPolyTime (fun p : Nat × Query => decideBounded p.1 p.2) H Route := by
  let weight := total_poly.comp (snd H T)
  have body : ComputableInPolyTime (fun p : (Nat × Query) × Table => some (decide (total p.2 ≠ 0)))
      (encPair H T) Route := by
    apply ((optionSome B).comp (bool_not.comp (intBin_isZero.comp weight))).of_enc_eq
    intro p
    simp
  have prog := optionElimWithInput (body := fun (_ : Nat × Query) ts => some (decide (total ts ≠ 0)))
    bounded_poly (const none) body
  exact prog.of_enc_eq (fun p => by unfold decideBounded; cases bounded p.1 p.2 <;> rfl)

def decideQuery (q : Query) : Option Bool := decideBounded (queryCap q) q

attribute [local irreducible] decideBounded queryCap in
theorem decideQuery_poly : ComputableInPolyTime decideQuery Q Route :=
  decideBounded_poly.comp (queryCap_poly.prod id')

def solve (q : Query) : Option Bool := (decideQuery q).orElse (fun _ => Parallel.solve q)

theorem solve_exact {q : Query} {b : Bool} (h : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases found : decideQuery q with
  | none => exact Parallel.solve_exact (by simpa [solve,found] using h)
  | some b' =>
    have h' : b' = b := by simpa [solve,found] using h
    exact h' ▸ decideBounded_exact found

attribute [local irreducible] decideQuery Parallel.solve in
theorem solve_poly : ComputableInPolyTime solve Q Route := by
  have prog := optionElimWithInput (body := fun (_ : Query) b => some b) decideQuery_poly
    Parallel.solve_poly ((optionSome B).comp (snd Q B))
  exact prog.of_enc_eq (fun q => by unfold solve; cases decideQuery q <;> rfl)

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (h : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact h).trans (exists_congr (MinimumClause.ofCNF_exact f))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C Route :=
  solve_poly.comp MinimumClause.ofCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram
