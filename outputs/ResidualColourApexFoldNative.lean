import ResidualColourApexFoldRaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.ColourApexFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair Ns Es
private abbrev Q := encPair H N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev A := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev O := encOption encBool

set_option maxHeartbeats 1200000

theorem adjacent_poly : ComputableInPolyTime (fun p : Graph × Edge => adjacent p.1 p.2.1 p.2.2)
    (encPair H E) encBool := by
  let graph := fst H E
  let e := snd H E
  exact bool_or' (contains graph.snd' e) (contains graph.snd' (e.snd'.prod e.fst'))

theorem shadows_poly : ComputableInPolyTime (fun p : Graph × Nat => shadows p.1 p.2) Q Ns := by
  let x := fst Q N
  let v := snd Q N
  exact filterWithInput (test := fun (p : Graph × Nat) v => adjacent p.1 p.2 v)
    (fst H N).fst' (adjacent_poly.comp (x.fst'.prod (x.snd'.prod v)))

theorem base_poly : ComputableInPolyTime (fun p : Graph × Nat => base p.1 p.2) Q Ns := by
  let x := fst Q N
  let v := snd Q N
  have different := bool_not.comp (beq v x.snd')
  have outside := bool_not.comp (adjacent_poly.comp (x.fst'.prod (x.snd'.prod v)))
  exact filterWithInput (test := fun (p : Graph × Nat) v => v != p.2 && !adjacent p.1 p.2 v)
    (fst H N).fst' (bool_and' different outside)

theorem contains_links_poly : ComputableInPolyTime (fun p : (Graph × List Nat) × Edge =>
    containsLinks p.1.1 p.1.2 p.2.1 p.2.2) (encPair (encPair H Ns) E) encBool := by
  let T := encPair (encPair H Ns) E
  let x := fst T N
  let v := snd T N
  let g := x.fst'.fst'
  have hit := adjacent_poly.comp (g.prod (x.snd'.fst'.prod v))
  have reuse := adjacent_poly.comp (g.prod (x.snd'.snd'.prod v))
  exact allWithInput (test := fun (p : (Graph × List Nat) × Edge) v =>
    !adjacent p.1.1 p.2.1 v || adjacent p.1.1 p.2.2 v)
    (fst (encPair H Ns) E).snd' (bool_or' (bool_not.comp hit) reuse)

theorem eligible_poly : ComputableInPolyTime (fun p : Graph × Nat => eligible p.1 p.2) Q encBool := by
  let B := encPair Q (encPair Ns Ns)
  let front := fst Q (encPair Ns Ns)
  let parts := snd Q (encPair Ns Ns)
  let x := fst (encPair B N) N
  let p := x.fst'
  let y := snd (encPair B N) N
  let g := p.fst'.fst'
  have apart := bool_not.comp (adjacent_poly.comp (g.prod (x.snd'.prod y)))
  have pairCheck := allWithInput (test := fun (p : ((Graph × Nat) × List Nat × List Nat) × Nat) v =>
    !adjacent p.1.1.1 p.2 v) (fst B N).snd'.snd' apart
  have independent := allWithInput (test := fun (p : (Graph × Nat) × List Nat × List Nat) u =>
    p.2.2.all (fun v => !adjacent p.1.1 u v)) parts.snd' pairCheck
  have owns := contains_links_poly.comp ((g.prod p.snd'.fst').prod (x.snd'.prod y))
  have someOwner := anyWithInput (test := fun (p : ((Graph × Nat) × List Nat × List Nat) × Nat) t =>
    containsLinks p.1.1.1 p.1.2.1 p.2 t) (fst B N).snd'.snd' owns
  have each := allWithInput (test := fun (p : (Graph × Nat) × List Nat × List Nat) u =>
    p.2.2.any (containsLinks p.1.1 p.2.1 u)) parts.fst' someOwner
  have apexPresent := contains front.fst'.fst' front.snd'
  have apexLoop := adjacent_poly.comp (front.fst'.prod (front.snd'.prod front.snd'))
  let verdict := bool_and' (bool_and' (bool_and' apexPresent (bool_not.comp apexLoop)) independent) each
  exact (verdict.comp (id'.prod (base_poly.prod shadows_poly))).of_enc_eq (fun _ => rfl)

theorem induce_poly : ComputableInPolyTime (fun p : Graph × List Nat => induce p.1 p.2) (encPair H Ns) H := by
  let x := fst (encPair H Ns) E
  let e := snd (encPair H Ns) E
  have inside := bool_and' (contains x.snd' e.fst') (contains x.snd' e.snd')
  have es := filterWithInput (test := fun (p : Graph × List Nat) e => p.2.contains e.1 && p.2.contains e.2)
    (fst H Ns).snd' inside
  exact (snd H Ns).prod es

theorem reduced_poly : ComputableInPolyTime (fun p : Graph × Nat => reduced p.1 p.2) Q H :=
  induce_poly.comp ((fst H N).prod base_poly)

private theorem two_edges_poly : ComputableInPolyTime twoEdges E C := by
  let x := fst N N
  let y := snd N N
  let pair := fun b : Bool =>
    cons' (x.prod (const (encOut := encBool) b)) (cons' (y.prod (const (encOut := encBool) b)) (const (encOut := R) []))
  exact cons' (pair true) (cons' (pair false) (const (encOut := C) []))

theorem two_cnf_poly : ComputableInPolyTime twoCNF H C := by
  exact flatMapWithInput (f := fun (_ : Graph) e => twoEdges e) (snd Ns Es) (two_edges_poly.comp (snd H E))

theorem solve_graph_poly : ComputableInPolyTime solveGraph H O := by
  let eligibleVertex := findWithInput (test := fun (g : Graph) v => eligible g v) (fst Ns Es) eligible_poly
  have solveAt := TwoSAT.computableInPolyTime_solve.comp (two_cnf_poly.comp reduced_poly)
  exact optionMapWithInput (f := fun (g : Graph) v => TwoSAT.solve (twoCNF (reduced g v))) eligibleVertex solveAt

private theorem name_poly : ComputableInPolyTime (fun p : Nat × Nat => name p.1 p.2) E N :=
  binary_add' (binary_mul' (const (encOut := N) 3) (fst N N)) (snd N N)

private theorem names_at_poly : ComputableInPolyTime (fun v => palette.map (name v)) N Ns :=
  mapWithInput (f := fun v c => name v c) (const (encOut := Ns) palette) name_poly

private theorem parity_poly : ComputableInPolyTime parity N A :=
  encAffineEquation_mk_polyTime N names_at_poly (const true)

private theorem forbid_poly : ComputableInPolyTime (fun p : Edge => forbid p.1 p.2) E R := by
  let left := (fst N N).prod (const (encOut := encBool) false)
  let right := (snd N N).prod (const (encOut := encBool) false)
  exact cons' left (cons' right (const (encOut := R) []))

private theorem within_poly : ComputableInPolyTime within N C := by
  let lit := fun i => name_poly.comp ((id' (encIn := N)).prod (const (encOut := N) i))
  let pair := fun i j => forbid_poly.comp ((lit i).prod (lit j))
  exact cons' (pair 0 1) (cons' (pair 0 2) (cons' (pair 1 2) (const (encOut := C) [])))

private theorem across_poly : ComputableInPolyTime across E C := by
  let e := fst E N
  let k := snd E N
  let emit := forbid_poly.comp ((name_poly.comp (e.fst'.prod k)).prod (name_poly.comp (e.snd'.prod k)))
  exact mapWithInput (f := fun (e : Edge) c => forbid (name e.1 c) (name e.2 c))
    (const (encOut := Ns) palette) emit

theorem encoding_poly : ComputableInPolyTime encoding H M := by
  have localRows := flatMapWithInput (f := fun (_ : Graph) v => within v) (fst Ns Es) (within_poly.comp (snd H N))
  have crossRows := flatMapWithInput (f := fun (_ : Graph) e => across e) (snd Ns Es) (across_poly.comp (snd H E))
  exact ((map parity_poly).comp (fst Ns Es)).prod (listAppend' localRows crossRows)

theorem group_poly : ComputableInPolyTime group A N := by
  let list := encAffineEquation_vars_polyTime N (id' (encIn := A))
  let first := (headD (encA := N) (encL := Ns) 0).comp list
  exact binary_div' first (const (encOut := N) 3)

theorem key_poly : ComputableInPolyTime key R E := by
  let read := headD (encA := L) (encL := R) (0,false)
  have first := binary_div' read.fst' (const (encOut := N) 3)
  have next := binary_div' (read.comp (listTail L)).fst' (const (encOut := N) 3)
  exact first.prod next

private theorem edge_source_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => edgeSource p.1 p.2)
    (encPair Ns R) encBool := by
  let x := fst (encPair Ns R) E
  let e := snd (encPair Ns R) E
  have sorted := binary_lt' e.fst' e.snd'
  have left := contains x.fst' e.fst'
  have right := contains x.fst' e.snd'
  let zero := const (encIn := encPair (encPair Ns R) E) (encOut := N) 0
  let first := name_poly.comp (e.fst'.prod zero)
  let other := name_poly.comp (e.snd'.prod zero)
  have format := beq x.snd' (forbid_poly.comp (first.prod other))
  exact ((bool_and' (bool_and' (bool_and' sorted left) right) format).comp
    (id'.prod (key_poly.comp (snd Ns R)))).of_enc_eq (fun _ => rfl)

private theorem read_edges_poly : ComputableInPolyTime (fun p : List Nat × CNF Nat => readEdges p.1 p.2)
    (encPair Ns C) Es := by
  let x := fst (encPair Ns C) R
  let r := snd (encPair Ns C) R
  have input := filterWithInput (test := fun (p : List Nat × CNF Nat) r => edgeSource p.1 r)
    (snd Ns C) (edge_source_poly.comp (x.fst'.prod r))
  exact (map key_poly).comp input

theorem image_poly : ComputableInPolyTime image M H := by
  have groups := (AutarkyProfile.dedup_poly N).comp ((map group_poly).comp (fst G C))
  have gather := groups.prod (snd G C)
  exact (((fst Ns C).prod read_edges_poly).comp gather).of_enc_eq (fun _ => rfl)

private theorem same_members_poly {α : Type} [BEq α] [LawfulBEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List α => sameMembers p.1 p.2)
      (encPair (encList enc) (encList enc)) encBool := by
  let K := encList enc
  let p := fst (encPair K K) enc
  let v := snd (encPair K K) enc
  have left := allWithInput (test := fun (p : List α × List α) a => p.2.contains a)
    (fst K K) (contains p.snd' v)
  have right := allWithInput (test := fun (p : List α × List α) a => p.1.contains a)
    (snd K K) (contains p.fst' v)
  exact bool_and' left right

theorem checked_poly : ComputableInPolyTime (fun p : Mixed × Mixed => checked p.1 p.2) (encPair M M) encBool := by
  let orig := fst M M
  let made := snd M M
  have board := (same_members_poly A).comp (orig.fst'.prod made.fst')
  have frame := (same_members_poly R).comp (orig.snd'.prod made.snd')
  exact bool_and' board frame

theorem read_graph_poly : ComputableInPolyTime readGraph M (encOption H) := by
  let graph := snd M H
  let check := checked_poly.comp ((fst M H).prod (encoding_poly.comp graph))
  have accepting := (optionSome H).comp graph
  exact ((check.ite accepting (const none)).comp (id'.prod image_poly)).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt M O := by
  have res := optionMapWithInput (f := fun (_ : Mixed) g => solveGraph g) read_graph_poly
    (solve_graph_poly.comp (snd M H))
  exact (optionGetDWithInput res (const (encOut := O) none)).of_enc_eq
    (fun s => by cases h : readGraph s <;> simp [attempt,h])

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp Raw.decode_poly)
    (CanonicalResidual.AffineHallDemands.DemandGrounding.solve_cnf_poly rank cap held width)

end CanonicalResidual.ColourApexFold
