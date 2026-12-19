import ResidualSharedXORBinaryPairFeedbackSchedule

/-! Charge pair search, one shared denial list per query, and the table-only updates. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open AffineDenialFusion (encQuery)
open PrivateXORProjection (Loads encLoads)

set_option maxHeartbeats 1300000

private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair C R
private abbrev RE := encPair Q (encPair encLoads encLoads)
private abbrev W := encPair encState C
private abbrev O := encOption B

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat B).prod (bool_not.comp (snd encNat B))

theorem blockedPair_poly : ComputableInPolyTime blockedPair RE B := by
  let P := encPair RE R
  let e := fst P R
  let table := e.fst'.fst'.fst'
  let deny := e.fst'.fst'.snd'
  let l := e.snd'
  let r := snd P R
  let pins := listAppend' (listAppend' l r) deny
  let test := BinaryAffine.blocked_poly.comp (table.prod pins)
  let right := terms_poly.comp (fst RE R).snd'.snd'
  have each := allWithInput (test := fun (p : Request × Clause Nat) r =>
    BinaryAffine.blocked p.1.1.1 ((p.2 ++ r) ++ p.1.1.2)) right test
  exact allWithInput (test := fun (p : Request) l => (terms p.2.2).all fun r =>
    BinaryAffine.blocked p.1.1 ((l ++ r) ++ p.1.2))
    (terms_poly.comp (snd Q (encPair encLoads encLoads)).fst') each

theorem anyPair_poly : ComputableInPolyTime anyPair (encPair Q encFactors) B := by
  let T := encPair Q encFactors
  let P := encPair T encLoads
  let parent := fst P encLoads
  let form := parent.fst'.fst'.prod (parent.snd'.prod (snd P encLoads))
  let candidates := snd Q encFactors
  have right := anyWithInput (test := fun (p : (Query × List Loads) × Loads) r =>
    blockedPair (p.1.1,(p.2,r))) (fst T encLoads).snd' (blockedPair_poly.comp form)
  exact anyWithInput (test := fun (p : Query × List Loads) l =>
    p.2.any fun r => blockedPair (p.1,(l,r))) candidates right

private theorem eligible_poly : ComputableInPolyTime eligible (encPair W R) B := by
  let p := fst W R
  let r := snd W R
  let table := p.snd'
  let missing := bool_not.comp (contains table r)
  let denial := (map flip_poly).comp r
  let pair := anyPair_poly.comp ((table.prod denial).prod p.fst'.snd')
  exact bool_and' missing pair

theorem pick_poly : ComputableInPolyTime (fun p : State × CNF Nat => pick p.1 p.2) W (encOption R) :=
  findWithInput (test := fun p r => eligible (p,r))
    (BinaryFeedback.catalog_poly.comp (fst encState C)) eligible_poly

theorem step_poly : ComputableInPolyTime step W C := by
  let p := fst W R
  let names := BinaryCover.alphabet_poly.comp p.fst'
  let refresh := BinaryFeedback.update_poly.comp ((names.prod p.snd').prod (snd W R))
  have route := optionElimWithInput (body := fun (p : State × CNF Nat) r =>
    update ((BinaryCover.alphabet p.1,p.2),r)) pick_poly (snd encState C) refresh
  exact route.of_enc_eq (fun p => by cases h : pick p.1 p.2 <;> simp [step,h])

theorem learned_poly : ComputableInPolyTime learned encState C := by
  let catalogMachine := BinaryFeedback.catalog_poly
  have fuel := (length_list R).comp catalogMachine
  exact (iterateWith_spec (step := fun s t => next s t) id' fuel BinaryFeedback.seed_poly step_poly
    (fun (s : State) _ t => t.Sublist (catalog s)) seed_sublist
    (fun _ _ _ _ good => step_sublist good)
    (size := fun s => (C (catalog s)).length) catalogMachine.polyBounded_length
    (fun _ _ _ _ good => length_encList_sublist R good)).1

theorem solve_poly : ComputableInPolyTime solve encState O := by
  let allowed := BinaryCover.wideCheck_poly.comp (fst encQuery encFactors).snd'
  let old := BinaryFeedback.solve_poly
  let fresh := BinaryFeedback.decideAt_poly.comp (id'.prod learned_poly)
  let verdict := (optionSome B).comp (snd encState B)
  have decideThis := optionElimWithInput (body := fun (_ : State) b => some b) fresh old verdict
  exact (allowed.ite decideThis old).of_enc_eq (fun s => by
    cases width : BinaryCover.wideCheck s.1.2 <;>
      cases q : BinaryFeedback.decideAt (s,learned s) <;> simp [solve,width,q])

def solveQuery (q : AffineDenialFusion.Query) : Option Bool := solve (normalize (BinaryCover.uniqueRows q))

theorem solveQuery_exact {q : AffineDenialFusion.Query} {b : Bool} (hit : solveQuery q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q :=
  (solve_exact hit).trans ((normalize_sat _).trans (BinaryCover.uniqueRows_exact _))

theorem solveQuery_poly : ComputableInPolyTime solveQuery encQuery O :=
  solve_poly.comp (normalize_poly.comp BinaryCover.uniqueRows_poly)

def run (f : CNF Nat) : Option Bool := solveQuery (AffineScopedShortening.prepare f).2

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  (solveQuery_exact hit).trans (exists_congr (AffineScopedShortening.prepare_exact f))

theorem run_poly : ComputableInPolyTime run C O :=
  solveQuery_poly.comp ((snd B encQuery).comp AffineScopedShortening.prepare_poly)

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs
