import ResidualSharedXORBinaryCover
import ResidualPhaseChoicePathNative
import ResidualAffineScopedShorteningNative

/-! Build one binary table and share each filtered falsifier list before testing pairs. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open PrivateXORProjection (Loads encLoads)
open AffineDenialFusion (Query encQuery)

set_option maxHeartbeats 1400000

private abbrev B := encBool
private abbrev C := encCNF
private abbrev E := XORSAT.encoding
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair C R
private abbrev I := encPair Q R

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat B).prod (bool_not.comp (snd encNat B))

private theorem conditioned_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Lit => ChoicePath.live p.1 p.2)
      (encPair Q L) B := by
  let args := fst Q L
  let pins := cons' (snd Q L) args.snd'
  exact bool_not.comp (BinaryAffine.blocked_poly.comp (args.fst'.prod pins))

theorem liveFalsifiers_poly : ComputableInPolyTime liveFalsifiers I R := by
  let candidates := (map flip_poly).comp (snd Q R)
  exact filterWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) l => ChoicePath.live p.1 l) candidates
    (conditioned_poly.comp ((fst I L).fst'.prod (snd I L)))

theorem covered_poly : ComputableInPolyTime covered (encPair C encLoads) B := by
  let table := fst C encLoads
  let ls := snd C encLoads
  let choice := table.prod ls.fst'
  let left := liveFalsifiers_poly.comp (choice.prod ls.snd'.fst')
  let right := liveFalsifiers_poly.comp (choice.prod ls.snd'.snd')
  let Rs := encPair R R
  let D := encPair C Rs
  let P := encPair D L
  let q := fst P L
  let a := q.snd'
  let b := snd P L
  let matchPair := ChoicePath.compatible_poly.comp (q.fst'.fst'.prod (a.prod b))
  have joinRight := anyWithInput
    (test := fun (p : (CNF Nat × Clause Nat × Clause Nat) × Lit) l => ChoicePath.compatible p.1.1 p.2 l)
    (fst D L).snd'.snd' matchPair
  have join := anyWithInput (test := fun (p : CNF Nat × Clause Nat × Clause Nat) l =>
      p.2.2.any (ChoicePath.compatible p.1 l)) (snd C Rs).fst' joinRight
  exact (bool_not.comp (join.comp (table.prod (left.prod right)))).of_enc_eq (fun _ => rfl)

theorem trimLoad_poly : ComputableInPolyTime trimLoad (encPair C encLoads) encLoads := by
  let table := fst C encLoads
  let ls := snd C encLoads
  let t := ls.fst'
  let u := ls.snd'.fst'
  let v := ls.snd'.snd'
  let dropT := covered_poly
  let dropU := covered_poly.comp (table.prod (u.prod (t.prod v)))
  let dropV := covered_poly.comp (table.prod (v.prod (t.prod u)))
  exact dropT.ite (u.prod (v.prod u)) (dropU.ite (t.prod (v.prod t))
    (dropV.ite (t.prod (u.prod t)) ls))

private theorem literals_poly : ComputableInPolyTime literals encState R := by
  have rows := flatMapWithInput (f := fun (_ : State) f => terms f) (snd encQuery encFactors)
    (terms_poly.comp (snd encState encLoads))
  exact (flatten L).comp rows

theorem alphabet_poly : ComputableInPolyTime alphabet encState R := by
  let signs := listAppend' (id' (encIn := R)) (map flip_poly)
  exact (AutarkyProfile.dedup_poly L).comp (signs.comp literals_poly)

theorem relation_poly : ComputableInPolyTime relation encState C :=
  BinaryAffine.summary_poly.comp ((fst encQuery encFactors).snd'.prod alphabet_poly)

theorem compact_poly : ComputableInPolyTime compact encState encState := by
  let F := encPair encFactors C
  have apply' : ComputableInPolyTime applyTable F encFactors := by
    exact mapWithInput (f := fun (p : List Loads × CNF Nat) f => trimLoad (p.2,f))
      (fst encFactors C) (trimLoad_poly.comp ((fst F encLoads).snd'.prod (snd F encLoads)))
  exact (fst encQuery encFactors).prod (apply'.comp ((snd encQuery encFactors).prod relation_poly))

theorem wideCheck_poly : ComputableInPolyTime wideCheck C B := by
  unfold wideCheck
  exact allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 2))
    (id' (encIn := C)) (unary_le' ((length_list L).comp (snd C R)) (const 2))

theorem solve_poly : ComputableInPolyTime solve encState (encOption B) := by
  let result := encOption B
  let saved := encPair encState result
  let test := wideCheck_poly.comp (fst encQuery encFactors).snd'
  let without := Binary.solve_poly.comp (fst encState result)
  let withAnswer := (optionSome B).comp (snd saved B)
  have join := optionElimWithInput (body := fun (_ : State × Option Bool) (answer : Bool) => some answer)
    (snd encState result) without withAnswer
  have machine := test.ite (join.comp (id'.prod (Binary.solve_poly.comp compact_poly))) Binary.solve_poly
  apply machine.of_enc_eq
  intro s
  cases width : wideCheck s.1.2 <;> cases got : Binary.solve (compact s) <;>
    simp [solve,width,got,Function.comp_apply]

def uniqueRows (q : Query) : Query := (q.1.dedup,q.2)

theorem uniqueRows_exact (q : Query) : AffineClauseVolume.Satisfiable (uniqueRows q) ↔
    AffineClauseVolume.Satisfiable q := by
  unfold AffineClauseVolume.Satisfiable
  apply exists_congr
  intro a
  simp only [uniqueRows,AffineSystem.Holds,List.mem_dedup]

theorem uniqueRows_poly : ComputableInPolyTime uniqueRows encQuery encQuery :=
  ((AutarkyProfile.dedup_poly (encAffineEquation encNat)).comp (fst E C)).prod (snd E C)

def solveQuery (q : Query) : Option Bool := solve (normalize (uniqueRows q))

theorem solveQuery_exact {q : Query} {b : Bool} (hit : solveQuery q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q :=
  (solve_exact hit).trans ((normalize_sat _).trans (uniqueRows_exact _))

theorem solveQuery_poly : ComputableInPolyTime solveQuery encQuery (encOption B) :=
  solve_poly.comp (normalize_poly.comp uniqueRows_poly)

def run (f : CNF Nat) : Option Bool := solveQuery (AffineScopedShortening.prepare f).2

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  exact (solveQuery_exact hit).trans (exists_congr (AffineScopedShortening.prepare_exact f))

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  solveQuery_poly.comp ((snd B encQuery).comp AffineScopedShortening.prepare_poly)

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryCover
