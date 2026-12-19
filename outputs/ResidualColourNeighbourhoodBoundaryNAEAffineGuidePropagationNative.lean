import ResidualColourNeighbourhoodBoundaryNAEAffineGuidePropagation
import ResidualBinaryBankTernaryTripleNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.Propagation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourBoundary.Affine (Board)
open RankSearch (System Eqn)
open PhaseJoin.AffineClauseLearning (pin pin_poly)

set_option maxRecDepth 21900
set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev O := encOption E

private theorem unit_poly :
    ComputableInPolyTime (fun p : System × Row => unit p.1 p.2) (encPair G R) O := by
  let base := fst G R
  let raw := snd G R
  let width := beq ((length_list L).comp raw) (const (encOut := encUnary) 3)
  let charted := contains base (equation_poly.comp raw)
  let reps := RankSearch.representatives_poly
  let one := beq ((length_list L).comp reps) (const (encOut := encUnary) 1)
  let head := listHeadDWithInput reps (const ((0,false) : Lit))
  let answer := (optionSome E).comp (pin_poly.comp head)
  let yes := bool_and' (bool_and' width charted) one
  exact (yes.ite answer (const none)).of_enc_eq (fun p => by
    rcases p with ⟨base,row⟩
    change O (unit base row) = O (if
        ((row.length == 3 && base.contains (rowEquation row)) &&
          ((RankSearch.representatives base row).length == 1)) then
        some (pin ((RankSearch.representatives base row).headD (0,false))) else none)
    by_cases guard : (row.length == 3 && base.contains (rowEquation row)) = true
    · cases h : RankSearch.representatives base row with
      | nil => simp [unit,h]
      | cons l tail => cases tail <;> simp [unit,h]
    · have off := Bool.eq_false_of_not_eq_true guard
      simp only [unit,off,Bool.false_and,Bool.false_eq_true,ite_false])

private theorem batch_poly : ComputableInPolyTime batch M G := by
  let frame := fst M R
  let row := snd M R
  exact CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.filterMapWith
    (items := fun s : Board => s.2) (model := fun s r => unit s.1 r)
    (snd G C) (unit_poly.comp (frame.fst'.prod row))

private theorem round_poly : ComputableInPolyTime round M M := by
  let setup := batch_poly.prod id'
  let new := fst G M
  let old := snd G M
  let applyBatch := AffineSubsumption.trim_poly.comp ((listAppend' new old.fst').prod old.snd')
  let stage := ((listIsEmpty' E).comp new).ite old applyBatch
  have run : ComputableInPolyTime round M M :=
    (stage.comp (setup.comp AffineSubsumption.trim_poly)).of_enc_eq (fun s => by
      by_cases h : batch (AffineSubsumption.trim s) = []
      · simp [round,addBatch,h,AffineSubsumption.trim_idempotent]
      · simp [round,addBatch,h])
  exact (((listIsEmpty' R).comp (snd G C)).ite id' run).of_enc_eq (fun s => by
    rcases s with ⟨base,raw⟩
    cases raw <;> rfl)

private theorem iter_bounds (i : Nat) (s : Board) :
    let t := round^[i] s
    t.1.length + t.2.length ≤ s.1.length + s.2.length ∧ t.2.Sublist s.2 ∧
      ∀ e ∈ t.1, e ∈ s.1 ∨ ∃ r ∈ s.2, ∃ l ∈ r, e = pin l := by
  induction i with
  | zero =>
    change s.1.length+s.2.length ≤ s.1.length+s.2.length ∧ s.2.Sublist s.2 ∧ _
    exact ⟨le_rfl,List.Sublist.refl _,fun _ used => .inl used⟩
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨(round_tally _).trans ih.1,(round_raw_sublist _).trans ih.2.1,fun e used => ?_⟩
    rcases round_equation used with old | ⟨r,src,l,seen,rfl⟩
    · exact ih.2.2 e old
    · exact .inr ⟨r,ih.2.1.subset src,l,seen,rfl⟩

private theorem pin_bits {s : Board} {r : Row} {l : Lit} (src : r ∈ s.2) (inRow : l ∈ r) :
    (E (pin l)).length ≤ 4*(M s).length+4 := by
  have left := length_le_encPair_left N B l
  have raw : (L l).length ≤ (M s).length := (length_le_encList_of_mem L inRow).trans ((length_le_encList_of_mem R src).trans
    (length_le_encPair_right G C s))
  have label : (N l.1).length ≤ (M s).length := left.trans raw
  rw [pin,encAffineEquation_apply,length_encPair]
  change 2*(encList N [l.1]).length+2 ≤ _
  simp only [encList_cons,encList_nil,List.append_nil,length_frame]
  omega

theorem board_storage (i : Nat) (s : Board) : (M (round^[i] s)).length ≤ 80*((M s).length+1)^2 := by
  let t := round^[i] s
  let n := (M s).length
  obtain ⟨tally,raw,origin⟩ := iter_bounds i s
  have es : s.1.length ≤ n := (length_le_length_encList E _).trans (length_le_encPair_left G C s)
  have rows : s.2.length ≤ n := (length_le_length_encList R _).trans (length_le_encPair_right G C s)
  have count : t.1.length ≤ 2*n := by change t.1.length + t.2.length ≤ _ at tally; omega
  have each (e : Eqn) (used : e ∈ t.1) : (E e).length ≤ 4*n+4 := by
    rcases origin e used with old | ⟨r,src,l,inRow,rfl⟩
    · have cap := (length_le_encList_of_mem E old).trans (length_le_encPair_left G C s)
      change (E e).length ≤ n at cap
      omega
    · exact pin_bits src inRow
  have affineBits : (G t.1).length ≤ (2*n)*(2*(4*n+4)+1) :=
    (length_encList_le E t.1 each).trans (Nat.mul_le_mul_right _ count)
  have rawBits : (C t.2).length ≤ n :=
    (length_encList_sublist R raw).trans (length_le_encPair_right G C s)
  change (M t).length ≤ 80*(n+1)^2
  rw [length_encPair]
  nlinarith

theorem close_poly : ComputableInPolyTime close M M := by
  have n : PolyBounded (fun s : Board => (M s).length) (fun s => (M s).length) := PolyBounded.self
  have bound : PolyBounded (fun s : Board => (M s).length) (fun s => 80*((M s).length+1)^2) :=
    (PolyBounded.const 80).mul ((n.add (PolyBounded.const 1)).pow 2)
  exact iterateWith (step := fun (_ : Board) s => round s) id'
    ((length_list R).comp (snd G C)) id' (round_poly.comp (snd M M)) bound
    (fun s i _ => board_storage i s)

theorem accepts_poly : ComputableInPolyTime accepts C B :=
  reported_poly.comp (close_poly.comp (chart_poly.prod id'))

#print axioms board_storage
#print axioms close_poly
#print axioms accepts_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.Propagation
