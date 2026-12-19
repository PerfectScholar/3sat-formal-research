import ResidualColourPairFeedbackPairs

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback.Pair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle Rows encOracle encRows)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev B := encBool
private abbrev N := encName
private abbrev V := encNames
private abbrev H := encNetwork
private abbrev T := encPair H (encPair V V)
private abbrev A := encPair H N
private abbrev L := CanonicalResidual.BatchBinary.encLit
private abbrev R := CanonicalResidual.BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev Q := encPair T O
private abbrev K := encPair L L
private abbrev Cat := encList K
private abbrev S := encPair T Cat
private abbrev J := encPair encRows K
private abbrev U := encPair Q J
private abbrev Z := encPair B Cat
private abbrev D := encOption B

set_option maxHeartbeats 1700000

theorem approved_poly : ComputableInPolyTime (fun q : Pins => approved q.1 q.2) K B := by
  let a := fst L L
  let b := snd L L
  let order := binary_lt' a.fst' b.fst'
  let weak := bool_or' (bool_not.comp a.snd') b.snd'
  exact bool_or' order (bool_and' (beq a.fst' b.fst') weak)

theorem literals_poly : ComputableInPolyTime literals T R :=
  (AutarkyProfile.dedup_poly L).comp Feedback.pool_poly

theorem catalogue_poly : ComputableInPolyTime catalogue T Cat := by
  let ctx := fst (encPair R L) L
  let r := snd (encPair R L) L
  let test := approved_poly.comp (ctx.snd'.prod r)
  let rights := filterWithInput (test := fun (s : Clause Nat × Lit) r => approved s.2 r) (fst R L) test
  let row := mapWithInput (f := fun (s : Clause Nat × Lit) r => (s.2,r)) rights (ctx.snd'.prod r)
  exact (flatMapWithInput (f := fun (ls : Clause Nat) l => (ls.filter (approved l)).map (l,·))
    (id' (encIn := R)) row).comp literals_poly

theorem book_poly : ComputableInPolyTime (fun p : Pattern × Oracle => book p.1 p.2) Q encRows := by
  let literals := literals_poly.comp (fst T O)
  let ns := (map ((id' (encIn := N)).prod (const (encOut := B) false))).comp under_poly
  exact mapWithInput (f := fun (p : Pattern × Oracle) l => (l,(under p.1 p.2 l).map (·,false)))
    literals ((snd Q L).prod ns)

theorem combined_poly : ComputableInPolyTime (fun p : Rows × Pins => combined p.1 p.2) J V := by
  let rs := fst encRows K
  let q := snd encRows K
  let names := (map (fst N B)).comp GuardImplicationTable.read_poly
  exact listAppend' (names.comp (rs.prod q.fst')) (names.comp (rs.prod q.snd'))

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem skip_poly : ComputableInPolyTime (fun p : Oracle × Pins => skip p.1 p.2)
    (encPair O K) B := by
  let q := snd O K
  exact (GuardImplicationTable.precedes_poly.comp ((fst O K).prod (q.fst'.prod (negate_poly.comp q.snd')))).of_enc_eq
    (fun _ => rfl)

theorem trial_pair_poly : ComputableInPolyTime
    (fun s : (Pattern × Oracle) × (Rows × Pins) => trialPair s.1.1 s.1.2 s.2.1 s.2.2) U B := by
  let src := fst Q J
  let data := snd Q J
  let skipIt := skip_poly.comp (src.snd'.prod data.snd')
  let off := combined_poly.comp data
  let check := Feedback.clashes_poly.comp (src.fst'.prod off)
  exact (bool_and' (bool_not.comp skipIt) check).of_enc_eq (fun _ => rfl)

theorem denial_poly : ComputableInPolyTime denial K R :=
  cons' (negate_poly.comp (fst L L)) (cons' (negate_poly.comp (snd L L)) (const (encOut := R) []))

theorem premise_poly : ComputableInPolyTime (fun s : Pattern × Catalogue => premise s.1 s.2) S C :=
  listAppend' (frame_poly.comp (fst T Cat)) ((map denial_poly).comp (snd T Cat))

theorem pass_poly : ComputableInPolyTime (fun s : Pattern × Catalogue => pass s.1 s.2) S Cat := by
  let M := encPair S O
  let rows := (fst S O).snd'
  let context := (fst S O).fst'.prod (snd S O)
  let fresh := book_poly.comp context
  let global := Feedback.dead_poly.comp context
  let candidates := catalogue_poly.comp (fst S O).fst'
  let P := encPair M encRows
  let base := fst P K
  let q := snd P K
  let h := base.fst'
  let ctx := h.fst'.fst'.prod h.snd'
  let held := contains h.fst'.snd' q
  let parity := trial_pair_poly.comp (ctx.prod (base.snd'.prod q))
  let scan := filterWithInput (test := fun (s : ((Pattern × Catalogue) × Oracle) × Rows) q =>
    s.1.1.2.contains q || trialPair s.1.1.1 s.1.2 s.2 q)
    (candidates.comp (fst M encRows)) (bool_or' held parity)
  let next := global.ite candidates (scan.comp (id'.prod fresh))
  let evaluate := next.comp (id'.prod (GuardImplicationTable.build_poly.comp premise_poly))
  exact ((beq (snd T Cat) (catalogue_poly.comp (fst T Cat))).ite (snd T Cat) evaluate).of_enc_eq (fun _ => rfl)

theorem advance_poly : ComputableInPolyTime (fun p : Pattern × State => advance p.1 p.2) (encPair T Z) Z := by
  let old := (snd T Z).snd'
  let updated := pass_poly.comp ((fst T Z).prod old)
  let test := (beq (snd Cat Cat) (fst Cat Cat)).prod (snd Cat Cat)
  exact ((snd T Z).fst'.ite (snd T Z) (test.comp (old.prod updated))).of_enc_eq (fun _ => rfl)

theorem execute_poly : ComputableInPolyTime execute T Cat := by
  have size := catalogue_poly.polyBounded_length
  have grows (p : Pattern) (s : State) : (Z (advance p s)).length ≤ (Z s).length + (Cat (catalogue p)).length := by
    by_cases done : s.1 = true
    · simp [advance,done]
    · have len := length_encList_sublist K (pass_sublist p s.2)
      change (Cat (pass p s.2)).length ≤ (Cat (catalogue p)).length at len
      have flags : ∀ x y : Bool, (B x).length = (B y).length := by decide
      rw [advance,ite_eq_right done]
      simp only [length_encPair]
      rw [flags (pass p s.2 == s.2) s.1]
      omega
  exact (snd B Cat).comp (iterateWith_of_bounded_growth (step := advance) (id' (encIn := T))
    ((length_list K).comp catalogue_poly) (const (encOut := Z) (false,[])) advance_poly size grows)

theorem attempt_poly : ComputableInPolyTime attempt A D := by
  let aug := premise_poly.comp (id'.prod execute_poly)
  let finish := Feedback.finish_poly.comp (id'.prod aug)
  exact (shape_poly.ite finish (const (encOut := D) none)).comp Erase.inspect_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V (encList encEdge)) attempt_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Feedback.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Feedback.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Feedback.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Feedback.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (Feedback.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback.Pair
