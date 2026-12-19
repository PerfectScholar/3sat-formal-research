import ResidualAffineSignalExteriorSupportCliquePeelRun
import ResidualAffineSignalExteriorSupportWiresNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open Triangle (Edges)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (adjacent)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 8500
set_option maxHeartbeats 5500000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev V := encList N
private abbrev Ds := encList V
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev C := encCNF
private abbrev S := encPair C Ds
private abbrev G := encPair Es Ds
private abbrev T := encPair Es V
private abbrev A := encPair T N
private abbrev P := encPair N Ds
private abbrev R := encPair V B
private abbrev O := encOption B

private theorem adjacent_poly : ComputableInPolyTime (fun q : Edges × Edge => adjacent q.1 q.2.1 q.2.2) (encPair Es E) B := by
  let es := fst Es E
  let e := snd Es E
  exact bool_or' (contains es e) (contains es (e.snd'.prod e.fst'))

theorem allClique_poly : ComputableInPolyTime allClique T B := by
  let outer := fst A N
  let v := snd A N
  let test := bool_or' (beq outer.snd' v) (adjacent_poly.comp (outer.fst'.fst'.prod (outer.snd'.prod v)))
  let row := allWithInput (test := fun (q : Local) y => (q.2 == y) || adjacent q.1.1 q.2 y) (fst T N).snd' test
  exact allWithInput (test := fun (q : Edges × Names) x => q.2.all fun y => (x == y) || adjacent q.1 x y) (snd Es V) row

theorem without_poly : ComputableInPolyTime without (encPair V N) V := by
  let old := fst (encPair V N) N
  exact filterWithInput (test := fun (p : Names × Nat) v => !(v == p.2)) (fst V N)
    (bool_not.comp (beq (snd (encPair V N) N) old.snd'))

theorem neighbors_poly : ComputableInPolyTime neighbors A V := by
  let arg := fst A N
  let test := adjacent_poly.comp (arg.fst'.fst'.prod (arg.snd'.prod (snd A N)))
  exact filterWithInput (test := fun (q : Local) x => adjacent q.1.1 q.2 x) (fst T N).snd' test

theorem hitsCheck_poly : ComputableInPolyTime hitsCheck (encPair Ds V) B := by
  let req := encPair Ds V
  let ctx := fst (encPair req V) N
  let name := snd (encPair req V) N
  let hit := anyWithInput (test := fun (q : (Demands × Names) × Names) x => q.1.2.contains x)
    (snd req V) (contains ctx.fst'.snd' name)
  exact allWithInput (test := fun (q : Demands × Names) row => row.any q.2.contains) (fst Ds V) hit

theorem splitAt_poly : ComputableInPolyTime splitAt (encPair A N) Ds := by
  let q := fst A N
  let u := snd A N
  let rest := without_poly.comp ((neighbors_poly.comp q).prod u)
  let old := fst (encPair A N) N
  let test := adjacent_poly.comp (old.fst'.fst'.fst'.prod (old.snd'.prod (snd (encPair A N) N)))
  let withU := filterWithInput (test := fun (q : Local × Nat) x => adjacent q.1.1.1 q.2 x) rest test
  exact cons' (cons' q.snd' rest) (cons' (cons' q.snd' (cons' u withU)) (const []))

theorem options_poly : ComputableInPolyTime options A (encOption Ds) := by
  let Q := encPair A V
  let paired := (id' (encIn := A)).prod neighbors_poly
  let q := fst A V
  let near := snd A V
  let whole := allClique_poly.comp (q.fst'.fst'.prod near)
  let plain := (optionSome Ds).comp (cons' (cons' q.snd' near) (const []))
  let scan := fst Q N
  let u := snd Q N
  let rest := without_poly.comp (scan.snd'.prod u)
  let test := allClique_poly.comp (scan.fst'.fst'.fst'.prod rest)
  let cut := findWithInput (test := fun (q : Local × Names) u => allClique (q.1.1.1,without (q.2,u))) near test
  let other := optionMapWithInput (f := fun (q : Local × Names) u => splitAt (q.1,u)) cut
    (splitAt_poly.comp (scan.fst'.prod u))
  exact (whole.ite plain other).comp paired

theorem pick_poly : ComputableInPolyTime pick T (encOption P) :=
  findSome_poly (offer := fun (q : Edges × Names) v => atPivot (q,v)) (snd Es V)
    (optionMapWithInput (f := fun (q : Local) xs => (q.2,xs)) options_poly ((fst A Ds).snd'.prod (snd A Ds)))

theorem step_poly : ComputableInPolyTime (fun q : Graph × Scan => step q.1 q.2) (encPair G R) R := by
  let Q := encPair G R
  let g := fst G R
  let s := snd G R
  let plan := pick_poly.comp (g.fst'.prod s.fst')
  let arg := fst Q P
  let w := snd Q P
  let offers := w.snd'
  let testCtx := fst (encPair Q P) V
  let hit := hitsCheck_poly.comp (testCtx.fst'.fst'.snd'.prod (snd (encPair Q P) V))
  let success := anyWithInput (test := fun (q : (Graph × Scan) × (Nat × List Names)) xs => hitsCheck (q.1.1.2,xs)) offers hit
  let use := (without_poly.comp (arg.snd'.fst'.prod w.fst')).prod success
  exact s.snd'.ite s (optionElimWithInput (body := fun (q : Graph × Scan) p => update q.1 q.2.1 p) plan s use)

theorem close_poly : ComputableInPolyTime close (encPair G V) R := by
  let pool := snd G V
  let init := pool.prod (const (encOut := B) false)
  have bitSize (b : Bool) : (B b).length = 1 := by cases b <;> decide
  have growth (g : Graph) (s : Scan) : (R (step g s)).length ≤ (R s).length := by
    rw [length_encPair,length_encPair,bitSize,bitSize]
    have poolSize : (V (step g s).1).length ≤ (V s.1).length := length_encList_sublist N (step_sublist g s)
    omega
  exact (iterateWith_spec (fst G V) ((length_list N).comp pool) init step_poly
    (fun q _ s => (R s).length ≤ (R (q.2,false)).length)
    (fun _ => le_rfl) (fun q _ s _ inv => (growth q.1 s).trans inv)
    (size := fun q => (R (q.2,false)).length) init.polyBounded_length (fun _ _ _ _ inv => inv)).1

theorem decideGraph_poly : ComputableInPolyTime decideGraph (encPair G V) O := by
  let s := snd V B
  let empty := (listIsEmpty' N).comp (fst V B)
  exact (s.ite (const (some true)) (empty.ite (const (some false)) (const none))).comp close_poly

theorem viable_poly : ComputableInPolyTime viable S V := by
  have names : ComputableInPolyTime (fun q : Source => q.2.flatten) S V :=
    (flatMapWithInput (f := fun (_ : Source) row => row) (snd C Ds) (snd S V)).of_enc_eq
      (fun _ => by simp only [List.flatMap_id'])
  let alphabet := (AutarkyProfile.dedup_poly N).comp names
  let request := fst S N
  let test := ProjectedPins.viable_poly.comp (request.fst'.prod
    (cons' ((snd S N).prod (const (encOut := B) true)) (const (encOut := encList L) [])))
  exact filterWithInput (test := fun (q : Source) x => ProjectedPins.viable q.1 [(x,true)]) alphabet test

theorem solve_poly : ComputableInPolyTime solve S O := by
  let q := fst S V
  let pool := snd S V
  let es := edges_poly.comp (q.fst'.prod pool)
  let reuse := ((es.prod q.snd').prod pool)
  let live := (decideGraph_poly.comp reuse).comp ((id' (encIn := S)).prod viable_poly)
  let empty := (listIsEmpty' V).comp (snd C Ds)
  let classify := (TwoSAT.computableInPolyTime_solve.comp (fst C Ds)).ite (empty.ite (const (some true)) live) (const (some false))
  exact (ExteriorPeel.fits_poly.comp (fst C Ds)).ite classify (const none)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel
