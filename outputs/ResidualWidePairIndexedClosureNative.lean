import ResidualWidePairIndexedClosure
import ResidualWidePairIndexedProbingNative

namespace CanonicalResidual.WidePairSupport.IndexedProbing.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open Reification.Conditioning.UnitIndex (cache cache_poly inspectWith inspectWith_poly)

set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime inspectWith cache

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev K := encPair R GuardImplicationTable.encRows
private abbrev PC := encPair K C
private abbrev OB := encOption B
private abbrev RP := encPair R OB
private abbrev RS := encList RP
private abbrev SC := encPair B RS
private abbrev ST := encPair B (encPair OB C)

private theorem examine_poly : ComputableInPolyTime (fun p : (Context × Scan) × Clause Nat =>
    examine p.1.1 p.1.2 p.2) (encPair (encPair PC SC) R) SC := by
  let ctx := encPair PC SC
  let st := fst ctx R
  let q := snd ctx R
  let p := st.fst'
  let old := st.snd'
  let answer := inspectWith_poly.comp (p.fst'.prod (p.snd'.prod q))
  let pack := old.snd'.prod (q.prod answer)
  let saved := fst RS RP
  let item := snd RS RP
  let next := (beq item.snd' (const (some true))).prod ((snoc RP).comp (saved.prod item))
  exact ite' old.fst' old (next.comp pack)

theorem scan_poly : ComputableInPolyTime scan C SC := by
  let prepared := cache_poly.prod (id' (encIn := C))
  let reportSize (f : CNF Nat) := (RS (report f)).length + 3
  have bounded (f : CNF Nat) (used : CNF Nat) (s : Scan) (included : used <+: catalogue f)
      (eq : s = used.foldl (examine (cache f,f)) (false,[])) : (SC s).length ≤ reportSize f := by
    have seen : keyReports (cache f,f) used <+: report f := included.map (fun q => (q,inspectWith (cache f) (f,q)))
    have sub : (firstPrefix (keyReports (cache f,f) used)).Sublist (report f) :=
      ((firstPrefix_isPrefix _).trans seen).sublist
    rw [eq,scan_prefix]
    have size := length_encList_sublist RP sub
    change (RS (firstPrefix (keyReports (cache f,f) used))).length ≤ (RS (report f)).length at size
    have flag : (B (hasModel (keyReports (cache f,f) used))).length = 1 := by
      cases hasModel (keyReports (cache f,f) used) <;> rfl
    change (encPair B RS (hasModel (keyReports (cache f,f) used),firstPrefix (keyReports (cache f,f) used))).length ≤
      (RS (report f)).length + 3
    rw [length_encPair,flag]
    change 3 + (RS (firstPrefix (keyReports (cache f,f) used))).length ≤ (RS (report f)).length + 3
    omega
  have scanProof := (foldlWith_spec (step := examine) prepared catalogue_poly (const (false,[])) examine_poly
    (fun f used s => s = used.foldl (examine (cache f,f)) (false,[])) (fun _ => rfl)
    (fun f used s q _ eq => by rw [eq,List.foldl_append]; rfl)
    (size := reportSize) (report_poly.polyBounded_length.add (.const 3)) bounded).1
  exact scanProof

private theorem pins_poly : ComputableInPolyTime pins RS R :=
  (map (headD (encA := L) (0,false))).comp units_poly

private theorem empty_poly : ComputableInPolyTime (List.isEmpty : Clause Nat → Bool) R B := by
  refine (beq id' (const (encOut := R) [])).of_enc_eq ?_
  intro ps
  cases ps <;> rfl

theorem afterScan_poly : ComputableInPolyTime (fun p : CNF Nat × Scan => afterScan p.1 p.2) (encPair C SC) ST := by
  let f := fst C SC
  let result := snd C SC
  let selected := pins_poly.comp result.snd'
  let input := f.prod selected
  let new := SemanticSupport.FloodClosure.restrictList_poly
  let original := fst C R
  let held := (const (encOut := B) true).prod ((const (encOut := OB) none).prod original)
  let reduced := (const (encOut := B) false).prod ((const (encOut := OB) none).prod new)
  let proceed := ite' (empty_poly.comp (snd C R)) held reduced
  let solved := (const (encOut := B) true).prod ((const (encOut := OB) (some true)).prod f)
  exact ite' result.fst' solved (proceed.comp input)

attribute [local irreducible] scan Capacity.inspect

theorem round_poly : ComputableInPolyTime round C ST := by
  let prepared := afterScan_poly.comp (id'.prod scan_poly)
  let keep := (const (encOut := B) true).prod (((optionSome B).comp (snd C B)).prod (fst C B))
  refine (optionElimWithInput (body := fun (f : CNF Nat) b => (true,some b,f))
    Capacity.inspect_poly prepared keep).of_enc_eq ?_
  intro f
  let old := Capacity.inspect f
  let after := afterScan f (scan f)
  change ST (match old with | some b => (true,some b,f) | none => after) =
    ST (old.elim after (fun b => (true,some b,f)))
  cases old <;> rfl

attribute [local irreducible] round

theorem tick_poly : ComputableInPolyTime tick ST ST :=
  ite' (fst B (encPair OB C)) id' (round_poly.comp (snd B (encPair OB C)).snd')

private theorem restrict_bits (f : CNF Nat) (ps : Clause Nat) :
    (C (f.restrictList ps)).length ≤ (C f).length := by
  induction ps generalizing f with
  | nil => exact le_rfl
  | cons l tail ih =>
    have size : (C (f.restrict l.1 l.2)).length ≤ (C f).length :=
      (length_encList_map_le _ _ fun _ _ => length_encList_sublist L List.filter_sublist).trans
        (length_encList_sublist R List.filter_sublist)
    exact (ih _).trans size

private theorem round_bits (f : CNF Nat) : (C (round f).2.2).length ≤ (C f).length := by
  rcases round_cases f with ⟨b,e,_⟩ | e | ⟨e,_⟩
  · rw [e]
  · rw [e]
  · rw [e]
    exact restrict_bits ..

private theorem tick_bits (s : State) : (C (tick s).2.2).length ≤ (C s.2.2).length := by
  cases done : s.1
  · simpa [tick,done] using round_bits s.2.2
  · simp [tick,done]

private theorem state_bits (s : State) : (ST s).length ≤ (C s.2.2).length + 8 := by
  have flag : (B s.1).length = 1 := by cases s.1 <;> rfl
  have optional : (OB s.2.1).length ≤ 2 := by rcases s.2.1 with _ | (_ | _) <;> decide
  change (encPair B (encPair OB C) s).length ≤ _
  rw [length_encPair,length_encPair,flag]
  omega

theorem finish_poly : ComputableInPolyTime finish C ST := by
  have count : ComputableInPolyTime (fun f : CNF Nat => f.numVars + 1) C encUnary :=
    unary_add' SAT.computableInPolyTime_numVars (const 1)
  have init : ComputableInPolyTime start C ST := (const false).prod ((const (encOut := OB) none).prod id')
  exact (iterate_spec (step := tick) count init tick_poly
    (fun f _ s => (C s.2.2).length ≤ (C f).length) (fun _ => Nat.le_refl _)
    (fun _ _ s _ bound => (tick_bits s).trans bound)
    (size := fun f => (C f).length+8) (PolyBounded.self.add (.const 8))
    (fun _ _ s _ bound => (state_bits s).trans (Nat.add_le_add_right bound _))).1

attribute [local irreducible] finish IndexedProbing.decideCNF

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  let attempt := (snd B (encPair OB C)).fst'.comp finish_poly
  let pass := (optionSome B).comp (snd C B)
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    attempt (IndexedProbing.decideCNF_poly k cap) pass).of_enc_eq ?_
  intro f
  let old := (finish f).2.1
  let fallback := IndexedProbing.decideCNF k cap f
  change OB (old.orElse fun _ => fallback) = OB (old.elim fallback some)
  cases old <;> rfl

end CanonicalResidual.WidePairSupport.IndexedProbing.Closure
