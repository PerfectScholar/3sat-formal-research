import ResidualAffinePhaseMaskSignedCoverCount
import ResidualAffinePhaseMaskSharedCoverNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encEqn)

set_option maxHeartbeats 1800000

private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encEntry
private abbrev T := encTable
private abbrev O := encOption T
private abbrev H := encPair U Q

theorem implies_poly : ComputableInPolyTime implies (encPair G G) B := by
  let frame := (fst (encPair G G) encEqn).fst'
  let next := snd (encPair G G) encEqn
  have test := AffineWidthTwo.implies_poly.comp (frame.prod next)
  exact allWithInput (test := fun (p : Equations × Equations) e => AffineWidthTwo.implies (p.1,e)) (snd G G) test

theorem same_poly : ComputableInPolyTime (fun p : Equations × Equations => same p.1 p.2) (encPair G G) B :=
  bool_and' implies_poly (implies_poly.comp ((snd G G).prod (fst G G)))

attribute [local irreducible] same in
theorem coefficient_poly : ComputableInPolyTime (fun p : Table × Equations => coefficient p.1 p.2) (encPair T G) I := by
  let args := fst (encPair T G) E
  let term := snd (encPair T G) E
  have sameKey := same_poly.comp (term.fst'.prod args.snd')
  have vals := mapWithInput (f := fun (p : Table × Equations) (t : Entry) => if same t.1 p.2 then t.2 else 0)
    (fst T G) (sameKey.ite term.snd' (const 0))
  exact intBin_sum.comp vals

theorem representatives_poly : ComputableInPolyTime representatives T (encList G) := by
  let ctx := encPair T G
  have test := same_poly.comp ((fst ctx G).snd'.prod (snd ctx G))
  exact eraseDupsByWithInput (r := fun (_ : Table) p q => same p q) (map (fst G I)) test

attribute [local irreducible] representatives coefficient in
theorem normalize_poly : ComputableInPolyTime normalize T T := by
  let sys := snd T G
  have grouped := mapWithInput (f := fun (p : Table) F => (F,coefficient p F)) representatives_poly
    (sys.prod coefficient_poly)
  have nz := bool_not.comp (intBin_isZero.comp (snd T E).snd')
  exact filterWithInput (test := fun (_ : Table) t => nonzero t) grouped
    (nz.of_enc_eq (by intro p; simp [nonzero]))

attribute [local irreducible] normalize in
theorem step_poly : ComputableInPolyTime (fun p : Table × Row => step p.1 p.2) (encPair T R) T := by
  let e := fst (encPair T R) E
  let term := snd (encPair T R) E
  let cut := AffineClauseVolume.deny_poly.comp e.snd'
  have system := listAppend' cut term.fst'
  have new := system.prod (intBin_neg.comp term.snd')
  have extra := mapWithInput (f := fun (p : Table × Row) t => intersection p.2 t) (fst T R) new
  have stillLive := XORSAT.computableInPolyTime_solve.comp (snd (encPair T R) E).fst'
  exact normalize_poly.comp (listAppend' (fst T R) (filterWithInput (test := fun (_ : Table × Row) t => live t) extra stillLive))

theorem clip_poly : ComputableInPolyTime (fun p : Nat × Table => clip p.1 p.2) (encPair U T) O := by
  let ts := snd U T
  let size := unary_le' ((encoding_length T).comp ts) (fst U T)
  exact ite_decide size ((optionSome T).comp ts) (const none)

attribute [local irreducible] step clip in
theorem carry_poly : ComputableInPolyTime (fun p : (Nat × Option Table) × Row => carry p.1.1 p.1.2 p.2)
    (encPair (encPair U O) R) O := by
  let parent := fst (encPair (encPair U O) R) T
  let ts := snd (encPair (encPair U O) R) T
  have next := step_poly.comp (ts.prod parent.snd')
  have body := clip_poly.comp (parent.fst'.fst'.prod next)
  have prog := optionElimWithInput (body := fun (p : (Nat × Option Table) × Row) ts => clip p.1.1 (step ts p.2))
    (fst (encPair U O) R).snd' (const none) body
  exact prog.of_enc_eq (fun p => by cases p.1.2 <;> rfl)

theorem clip_size (cap : Nat) (ts : Table) : (O (clip cap ts)).length ≤ cap + 1 := by
  by_cases h : (T ts).length ≤ cap
  · simp only [clip,h,ite_true,O,encOption_some,List.length_cons]
    omega
  · simp [clip,h,O,encOption_none]

theorem bounded_poly : ComputableInPolyTime (fun p : Nat × Query => bounded p.1 p.2) H O := by
  let ctx := fst (encPair H O) R
  let q := snd U Q
  have init := cons' (q.fst'.prod (const (1 : Int) (encOut := I))) (const ([] : Table))
  have start' := clip_poly.comp ((fst U Q).prod init)
  have advance := carry_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd (encPair H O) R))
  refine foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := O)
    (list := fun p : Nat × Query => p.2.2) (step := fun p : Nat × Query => carry p.1)
    (growth := fun p => p.1 + 1) start' ⟨q.snd',advance,inferInstance,inferInstance⟩ ⟨?_,?_⟩
  · have pc : PolyBounded (fun p : Nat × Query => (H p).length) Prod.fst := by
      simpa only [U,encUnary_apply,List.length_replicate] using (fst U Q).polyBounded_length
    exact pc.add (.const 1)
  · intro p old c _
    cases old with
    | none => simp [carry]
    | some ts =>
      exact (clip_size p.1 (step ts c)).trans (Nat.le_add_left _ _)

theorem sizeBudget_poly : ComputableInPolyTime sizeBudget T U := by
  have flat : ComputableInPolyTime (List.flatMap (Prod.fst : Entry → Equations)) T G := by
    apply ((flatten encEqn).comp (map (fst G I))).of_enc_eq
    intro ts
    congr 1
  exact (length_list encEqn).comp flat

theorem weighted_poly : ComputableInPolyTime weighted (encPair U E) I := by
  let bound := fst U E
  let term := snd U E
  let sys := term.fst'
  have live := XORSAT.computableInPolyTime_solve.comp sys
  have rank := (length_list encEqn).comp (AffineRelativeBasis.select_poly.comp
    ((const ([] : Equations) (encOut := G)).prod sys))
  have mag := live.ite (binary_pow' (const 2) (unary_sub' bound rank)) (const 0)
  have weighted' := intBin_mul' term.snd' (intBin_natCast.comp mag)
  exact weighted'.of_enc_eq (fun p => by simp [weighted,SmallCoverage.mass,SmallCoverage.scale])

theorem total_poly : ComputableInPolyTime total T I := by
  let w := weighted_poly.comp ((sizeBudget_poly.comp (fst T E)).prod (snd T E))
  exact intBin_sum.comp (mapWithInput (f := fun (ts : Table) t => weighted (sizeBudget ts,t)) id' w)

theorem decideBounded_poly : ComputableInPolyTime (fun p : Nat × Query => decideBounded p.1 p.2) H (encOption B) := by
  let weight := total_poly.comp (snd H T)
  have body : ComputableInPolyTime (fun p : (Nat × Query) × Table => some (decide (total p.2 ≠ 0)))
      (encPair H T) (encOption B) := by
    apply ((optionSome B).comp (bool_not.comp (intBin_isZero.comp weight))).of_enc_eq
    intro p
    simp
  have prog := optionElimWithInput (body := fun (_ : Nat × Query) ts => some (decide (total ts ≠ 0)))
    bounded_poly (const none) body
  exact prog.of_enc_eq (fun p => by unfold decideBounded; cases bounded p.1 p.2 <;> rfl)

def queryCap (q : Query) : Nat := ((Q q).length + 1)^2

theorem queryCap_poly : ComputableInPolyTime queryCap Q U := by
  let n := unary_add' (encoding_length Q) (const 1)
  unfold queryCap
  simpa only [pow_two] using unary_mul' n n

def decideQuery (q : Query) : Option Bool := decideBounded (queryCap q) q

theorem decideQuery_exact {q : Query} {b : Bool} (h : decideQuery q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := decideBounded_exact h

theorem decideQuery_poly : ComputableInPolyTime decideQuery Q (encOption B) :=
  decideBounded_poly.comp (queryCap_poly.prod id')

def solve (q : Query) : Option Bool := (decideQuery q).orElse (fun _ => SharedCoverMass.solve q)

theorem solve_exact {q : Query} {b : Bool} (h : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases found : decideQuery q with
  | none => exact SharedCoverMass.solve_exact (by simpa [solve,found] using h)
  | some b' =>
    have h' : b' = b := by simpa [solve,found] using h
    exact h' ▸ decideQuery_exact found

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  have prog := optionElimWithInput (body := fun (_ : Query) b => some b) decideQuery_poly
    SharedCoverMass.solve_poly ((optionSome B).comp (snd Q B))
  exact prog.of_enc_eq (fun q => by unfold solve; cases decideQuery q <;> rfl)

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (h : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact h).trans (exists_congr (MinimumClause.ofCNF_exact f))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C (encOption B) :=
  solve_poly.comp MinimumClause.ofCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
