import ResidualSharedXORBinaryFeedbackSchedule

/-! Charge the initial binary summary, table-only updates, and the optional solver. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open PrivateXORProjection (Loads encLoads)
open AffineDenialFusion (Query encQuery)
open ConsequenceClosure (shortWords shortWords_poly length_shortWords_succ)

set_option maxHeartbeats 2000000

private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev A := encPair C encLoads
private abbrev P := encPair A R
private abbrev U := encPair (encPair R C) R
private abbrev W := encPair encState C
private abbrev O := encOption B

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat B).prod (bool_not.comp (snd encNat B))

theorem test_poly : ComputableInPolyTime test P B := by
  let source := fst P R
  let table := source.fst'.fst'
  let trial := snd P R
  let deny := (map flip_poly).comp source.snd'
  let pins := listAppend' trial deny
  let blocker := BinaryAffine.blocked_poly.comp (table.prod pins)
  unfold test
  exact allWithInput (test := fun (p : Probe) t => BinaryAffine.blocked p.1.1 (t ++ p.2.map Unate.flip))
    (terms_poly.comp (fst A R).snd') blocker

private theorem localTest_poly :
    ComputableInPolyTime
      (fun p : (Clause Nat × CNF Nat) × (Clause Nat × Clause Nat) => BinaryAffine.localTest p.1.2 p.2.1 p.2.2)
      (encPair (encPair R C) (encPair R R)) B := by
  let Rs := encPair R R
  let Input := encPair (encPair R C) Rs
  let parent := fst Input L
  let table := parent.fst'.snd'
  let extra := snd Input L
  let denied := (map flip_poly).comp parent.snd'.snd'
  let hit := BinaryAffine.blocked_poly.comp (table.prod (cons' extra denied))
  exact allWithInput (test := fun (p : (Clause Nat × CNF Nat) × (Clause Nat × Clause Nat)) l =>
    BinaryAffine.blocked p.1.2 (l :: p.2.2.map Unate.flip)) (snd (encPair R C) Rs).fst' hit

theorem update_poly : ComputableInPolyTime update U C := by
  let read := fst U R
  let alphabet' := (fst (encPair R C) R).fst'
  let key := read.fst'.prod (read.snd'.prod (snd U R))
  unfold update
  exact filterWithInput (test := fun (p : Update) r => BinaryAffine.localTest p.1.2 p.2 r)
    ((shortWords_poly L 2).comp alphabet') (localTest_poly.comp key)

theorem catalog_poly : ComputableInPolyTime catalog encState C :=
  (shortWords_poly L 2).comp BinaryCover.alphabet_poly

theorem catalog_count (s : State) :
    (catalog s).length = 1 + (BinaryCover.alphabet s).length + (BinaryCover.alphabet s).length ^ 2 := by
  unfold catalog
  rw [length_shortWords_succ,length_shortWords_succ]
  simp only [shortWords,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
  ring

theorem seed_poly : ComputableInPolyTime seed encState C := BinaryCover.relation_poly

private theorem eligible_poly : ComputableInPolyTime eligible (encPair W R) B := by
  let D := encPair W R
  let view := fst W R
  let target := snd W R
  let table := view.snd'
  let missing := bool_not.comp (contains table target)
  let words := view.fst'.snd'
  let root := fst D encLoads
  let tag := (root.fst'.snd'.prod (snd D encLoads)).prod root.snd'
  have scan := anyWithInput (test := fun (p : (State × CNF Nat) × Clause Nat) f => test ((p.1.2,f),p.2))
    words (test_poly.comp tag)
  exact bool_and' missing scan

theorem first_poly :
    ComputableInPolyTime (fun p : State × CNF Nat => first p.1 p.2) W (encOption R) :=
  findWithInput (test := fun p r => eligible (p,r)) (catalog_poly.comp (fst encState C)) eligible_poly

theorem step_poly : ComputableInPolyTime step W C := by
  let p := fst W R
  let names := BinaryCover.alphabet_poly.comp p.fst'
  let refresh := update_poly.comp ((names.prod p.snd').prod (snd W R))
  have route := optionElimWithInput (body := fun (p : State × CNF Nat) r =>
    update ((BinaryCover.alphabet p.1,p.2),r)) first_poly (snd encState C) refresh
  exact route.of_enc_eq (fun p => by cases h : first p.1 p.2 <;> simp [step,h])

theorem learned_poly : ComputableInPolyTime learned encState C := by
  have fuel := (length_list R).comp catalog_poly
  exact (iterateWith_spec (step := fun s t => next s t) id' fuel seed_poly step_poly
    (fun (s : State) _ t => t.Sublist (catalog s)) seed_sublist
    (fun _ _ _ _ good => step_sublist good)
    (size := fun s => (C (catalog s)).length) catalog_poly.polyBounded_length
    (fun _ _ _ _ good => length_encList_sublist R good)).1

private theorem applyTable_poly : ComputableInPolyTime BinaryCover.applyTable (encPair encFactors C) encFactors := by
  let E := encPair encFactors C
  exact mapWithInput (f := fun (p : List Loads × CNF Nat) f => BinaryCover.trimLoad (p.2,f))
    (fst encFactors C) (BinaryCover.trimLoad_poly.comp ((fst E encLoads).snd'.prod (snd E encLoads)))

theorem recast_poly : ComputableInPolyTime recast W encState := by
  let old := fst encState C
  let query := old.fst'
  let table := snd encState C
  let joined := listAppend' query.snd' table
  let factors := applyTable_poly.comp (old.snd'.prod table)
  exact (query.fst'.prod joined).prod factors

theorem decideAt_poly : ComputableInPolyTime decideAt W O := by
  let table := snd encState C
  let bad := contains table (const (encOut := R) [])
  let prior := BinaryCover.solve_poly.comp (fst encState C)
  let answer := (optionSome B).comp (snd W B)
  let modern := Binary.solve_poly.comp recast_poly
  have route := optionElimWithInput (body := fun (_ : State × CNF Nat) b => some b) modern prior answer
  exact (bad.ite (const (some false)) route).of_enc_eq (fun p => by
    by_cases member : ([] : Clause Nat) ∈ p.2
    · simp [decideAt,member]
    · cases h : Binary.solve (recast p) <;> simp [decideAt,member,h])

theorem solve_poly : ComputableInPolyTime solve encState O := by
  let allowed := BinaryCover.wideCheck_poly.comp (fst encQuery encFactors).snd'
  exact allowed.ite (decideAt_poly.comp (id'.prod learned_poly)) BinaryCover.solve_poly

def solveQuery (q : Query) : Option Bool := solve (normalize (BinaryCover.uniqueRows q))

theorem solveQuery_exact {q : Query} {b : Bool} (hit : solveQuery q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q :=
  (solve_exact hit).trans ((normalize_sat _).trans (BinaryCover.uniqueRows_exact _))

theorem solveQuery_poly : ComputableInPolyTime solveQuery encQuery O :=
  solve_poly.comp (normalize_poly.comp BinaryCover.uniqueRows_poly)

def run (f : CNF Nat) : Option Bool := solveQuery (AffineScopedShortening.prepare f).2

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  (solveQuery_exact hit).trans (exists_congr (AffineScopedShortening.prepare_exact f))

theorem run_poly : ComputableInPolyTime run C O :=
  solveQuery_poly.comp ((snd B encQuery).comp AffineScopedShortening.prepare_poly)

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback
