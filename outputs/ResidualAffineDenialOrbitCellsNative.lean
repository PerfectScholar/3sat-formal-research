import ResidualAffineDenialOrbitCells
import ResidualAffineDenialOrbitAlignedClosure
import ResidualColourPairRigidAffineNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query Denials SAT)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (Pins read read_poly)
open CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine
  (parallel_poly)

set_option maxRecDepth 17000
set_option maxHeartbeats 3850000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev N := encNat
private abbrev B := encBool
private abbrev D := encList G
private abbrev W := encBits
private abbrev Ws := encList W
private abbrev Q := encPair G D
private abbrev T := encPair G Ws
private abbrev Prep := encPair G (encPair G D)
private abbrev J := encPair G G
private abbrev O := encOption B
private abbrev A := BatchBinary.encRow

theorem rowZero_poly : ComputableInPolyTime (rowWith false) E E :=
  encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N id') (const false)

theorem zeroRows_poly : ComputableInPolyTime zeroRows G G := map rowZero_poly

theorem liveDenials_poly : ComputableInPolyTime liveDenials Q D := by
  let q := fst Q G
  let d := snd Q G
  exact filterWithInput (test := fun (q : Query) d => XORSAT.solve (q.1 ++ d)) (snd G D)
    (XORSAT.computableInPolyTime_solve.comp (listAppend' q.fst' d))

theorem chart_poly : ComputableInPolyTime (fun p : Query => chart p.1 p.2) Q G := by
  let first := (headD (encA := G) []).comp (snd G D)
  exact AffineRelativeBasis.select_poly.comp ((zeroRows_poly.comp (fst G D)).prod (zeroRows_poly.comp first))

private theorem detects_poly : ComputableInPolyTime
    (fun p : Equations × Equations × Denials => detects p.1 p.2.1 p.2.2) Prep B := by
  let ctx := fst Prep G
  let denial := snd Prep G
  let key := listAppend' ctx.fst' ctx.snd'.fst'
  let input := listAppend' ctx.fst' denial
  exact allWithInput (test := fun (p : Equations × Equations × Denials) d =>
    Parallels.parallel (p.1 ++ p.2.1) (p.1 ++ d)) (snd G (encPair G D)).snd'
    (parallel_poly.comp (key.prod input))

theorem wordOf_poly : ComputableInPolyTime
    (fun p : Equations × Equations => wordOf p.1 p.2) J W := by
  let region := (fst J E).snd'
  let e := snd J E
  let target := rowZero_poly.comp e
  let fixed := AffineWidthTwo.implies_poly.comp (region.prod target)
  exact mapToBitsWithInput (f := fun (p : Equations × Equations) e => Parallels.rightRhs p.2 e)
    (fst G G) (bool_not.comp fixed)

theorem occupied_poly : ComputableInPolyTime
    (fun p : Equations × Equations × Denials => occupied p.1 p.2.1 p.2.2) Prep Ws := by
  let ctx := fst Prep G
  let d := snd Prep G
  let f := wordOf_poly.comp (ctx.snd'.fst'.prod (listAppend' ctx.fst' d))
  exact (AutarkyProfile.dedup_poly W).comp (mapWithInput
    (f := fun (q : Equations × Equations × Denials) d => wordOf q.2.1 (q.1 ++ d))
    (snd G (encPair G D)).snd' f)

attribute [local irreducible] chart detects occupied in
theorem compile_poly : ComputableInPolyTime compile Q (encOption T) := by
  let input := (fst G D).prod liveDenials_poly
  let key := (fst G D).prod (chart_poly.prod (snd G D))
  let p := id' (encIn := Prep)
  let yes := (optionSome T).comp (p.snd'.fst'.prod occupied_poly)
  exact (detects_poly.ite yes (const none)).comp (key.comp input)

theorem decision_poly : ComputableInPolyTime decision T B := by
  let count := unary_to_binary.comp ((length_list W).comp (snd G Ws))
  let size := binary_two_pow.comp ((length_list E).comp (fst G Ws))
  exact binary_lt' count size

attribute [local irreducible] compile decision in
theorem run_poly : ComputableInPolyTime run Q O := by
  let check := XORSAT.computableInPolyTime_solve.comp (fst G D)
  let step := optionMapWithInput (f := fun (_ : Query) t => decision t) compile_poly
    (decision_poly.comp (snd Q T))
  exact check.ite step (const (some false))

private theorem reading_poly : ComputableInPolyTime
    (fun p : Pins × Eqn => reading (read p.1) p.2) (encPair A E) B := by
  let p := fst (encPair A E) N
  let v := snd (encPair A E) N
  let bits := mapToBitsWithInput (f := fun (p : Pins × Eqn) v => read p.1 v)
    (encAffineEquation_vars_polyTime N (snd A E)) (read_poly.comp (p.fst'.prod v))
  exact XORSAT.computableInPolyTime_sum.comp bits

private theorem signature_poly : ComputableInPolyTime
    (fun p : Equations × Pins => signature p.1 (read p.2)) (encPair G A) W :=
  mapToBitsWithInput (f := fun (p : Equations × Pins) r => reading (read p.2) r)
    (fst G A) (reading_poly.comp ((fst (encPair G A) E).snd'.prod (snd (encPair G A) E)))

theorem addWord_poly : ComputableInPolyTime
    (fun p : Word × Word => addWord p.1 p.2) (encPair W W) W := by
  exact (bitsZipWith Bool.xor).of_enc_eq (fun p => by simp [addWord,Bool.add_eq_xor])

theorem chooseSide_poly : ComputableInPolyTime
    (fun p : Table × Pins => chooseSide p.1 (read p.2)) (encPair T A) B := by
  let p := id' (encIn := encPair T A)
  exact contains p.fst'.snd' (signature_poly.comp (p.fst'.fst'.prod p.snd'))

theorem clean_poly : ComputableInPolyTime (fun p : Table × Pins => clean p.1 (read p.2)) (encPair T A) B := by
  let p := fst (encPair T A) W
  let w := snd (encPair T A) W
  let word := signature_poly.comp (p.fst'.fst'.prod p.snd')
  let other := addWord_poly.comp (w.prod word)
  let collides := anyWithInput (test := fun (p : Table × Pins) w =>
      p.1.2.contains (addWord w (signature p.1.1 (read p.2)))) (fst T A).snd'
    (contains p.fst'.snd' other)
  exact bool_not.comp collides

def quiet (base : Equations) (h : Pins) : Bool :=
  base.all fun e => !(reading (read h) e)

theorem quiet_exact (base : Equations) (h : Pins) :
    quiet base h = true ↔ (zeroRows base).Holds (read h) := by
  simp [quiet,zeroRows_exact,List.all_eq_true]

private theorem quiet_poly : ComputableInPolyTime
    (fun p : Equations × Pins => quiet p.1 p.2) (encPair G A) B := by
  let p := fst (encPair G A) E
  let e := snd (encPair G A) E
  exact allWithInput (test := fun (p : Equations × Pins) e => !(reading (read p.2) e))
    (fst G A) (bool_not.comp (reading_poly.comp (p.snd'.prod e)))

def orbitCheck (p : Query × Pins) : Option Bool :=
  if XORSAT.solve p.1.1 then
    if quiet p.1.1 p.2 then (compile p.1).map fun t => clean t (read p.2) else none
  else some true

theorem orbitCheck_exact {q : Query} {h : Pins} {b : Bool} (hit : orbitCheck (q,h) = some b) :
    b = true ↔ ∀ a, q.1.Holds a →
      ¬ ((∃ d ∈ q.2,d.Holds a) ∧ (∃ e ∈ q.2,e.Holds (moved a (read h)))) := by
  unfold orbitCheck at hit
  dsimp only at hit
  split at hit
  · rename_i live
    split at hit
    · rename_i held
      obtain ⟨⟨key,table⟩,data,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact clean_exact data ((XORSAT.solve_eq_true_iff _).mp live) ((quiet_exact ..).mp held)
    · contradiction
  · rename_i blocked
    have same := Option.some.inj hit
    subst b
    exact ⟨fun _ a base => (blocked ((XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩)).elim,fun _ => rfl⟩

attribute [local irreducible] compile clean quiet in
theorem orbitCheck_poly : ComputableInPolyTime orbitCheck (encPair Q A) O := by
  let p := id' (encIn := encPair Q A)
  let check := XORSAT.computableInPolyTime_solve.comp p.fst'.fst'
  let valid := quiet_poly.comp (p.fst'.fst'.prod p.snd')
  let t := snd (encPair Q A) T
  let h := (fst (encPair Q A) T).snd'
  let clean' := optionMapWithInput (f := fun (p : Query × Pins) t => clean t (read p.2))
    (compile_poly.comp p.fst') (clean_poly.comp (t.prod h))
  exact check.ite (valid.ite clean' (const none)) (const (some true))

def finish (q : Query) : Option Bool := (run q).orElse fun _ => Aligned.afterClosure q

theorem finish_exact {q : Query} {b : Bool} (hit : finish q = some b) : b = true ↔ SAT q := by
  cases early : run q with
  | none => exact Aligned.afterClosure_exact (by simpa only [finish,early,Option.orElse_none] using hit)
  | some v => exact run_exact (early.trans (by simpa only [finish,early,Option.orElse_some] using hit))

theorem finish_retains {q : Query} {b : Bool} (old : Aligned.afterClosure q = some b) : finish q = some b := by
  cases early : run q with
  | none => simpa only [finish,early,Option.orElse_none] using old
  | some v =>
    have same := Bool.eq_iff_iff.mpr ((run_exact early).trans (Aligned.afterClosure_exact old).symm)
    simp only [finish,early,Option.orElse_some,same]

theorem finish_poly : ComputableInPolyTime finish Q O := by
  let action := optionElimWithInput (body := fun (_ : Query) b => some b)
    run_poly Aligned.afterClosure_poly ((optionSome B).comp (snd Q B))
  exact action.of_enc_eq (fun q => by unfold finish; cases run q <;> rfl)

#print axioms compile_poly
#print axioms decision_poly
#print axioms run_poly
#print axioms clean_poly
#print axioms chooseSide_poly
#print axioms orbitCheck_exact
#print axioms orbitCheck_poly
#print axioms finish_exact
#print axioms finish_retains
#print axioms finish_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells
