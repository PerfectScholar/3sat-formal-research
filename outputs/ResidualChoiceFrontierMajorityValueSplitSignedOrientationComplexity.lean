import ResidualChoiceFrontierMajorityValueSplitSignedOrientationNative
import ResidualChoiceFrontierMajorityValueSplitSignedOrientationHard
import ResidualChoiceFrontierMajorityValueSplitSignedOrientationSignatures

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 850000

private abbrev N := encList encNat
private abbrev S := encList N

def NoOrderProblem : Set Form := {f | NoOrder f}

theorem compiled_count (f : Form) (s : Samples) : (compile f s).length ≤ 4 * f.length ^ 2 := by
  rw [compile,List.length_map,← pairs_length f]
  exact List.length_filter_le _ _

theorem visible_count (f : Form) : (visible f).length = 6 * f.length := by
  have count (qs : Requests) : (qs.flatMap (fun p => [p.1,p.2])).length = 2 * qs.length := by
    induction qs with
    | nil => rfl
    | cons p rest ih => simp [ih,Nat.mul_succ]
  rw [visible,count,requests_length]
  ring

theorem noOrder_mem_NP : NoOrderProblem ∈ NP encForm := by
  obtain ⟨c,d,h⟩ := visible_poly.polyBounded_length.exists_le
  let p : Polynomial ℕ := Polynomial.C 6 * Polynomial.X *
    (Polynomial.C 2 * (Polynomial.C c * (Polynomial.X + 1)^d) + 1)
  refine mem_NP_of_check (p := p) (Decoder.list (Decoder.list Decoder.nat)) check_poly
    (fun _ _ pass => check_sound pass) ?_
  intro f bad
  obtain ⟨samples,sampleCount,valid,confirmed⟩ := small_rejection_certificate bad
  refine ⟨samples,confirmed,?_⟩
  have one (w : List Nat) (used : w ∈ samples) :
      (N w).length ≤ c * ((encForm f).length + 1)^d :=
    (length_encList_sublist encNat (valid w used).2).trans (h f)
  have length : (S samples).length ≤ samples.length *
      (2 * (c * ((encForm f).length + 1)^d) + 1) := length_encList_le N _ one
  have rows := length_le_length_encList encTriple f
  have count : samples.length ≤ 6 * (encForm f).length := by
    calc
      samples.length ≤ (visible f).toFinset.card - 1 := sampleCount
      _ ≤ (visible f).toFinset.card := Nat.sub_le _ _
      _ ≤ (visible f).length := List.toFinset_card_le _
      _ = 6 * f.length := visible_count f
      _ ≤ 6 * (encForm f).length := Nat.mul_le_mul_left 6 rows
  simpa [p] using length.trans (Nat.mul_le_mul_right _ count)

theorem even_poly : ComputableInPolyTime even encNat encNat := binary_mul' (const 2) id'

private theorem move_poly : ComputableInPolyTime move encTriple encTriple := by
  let tail := snd encNat (encPair encNat encNat)
  exact (even_poly.comp (fst encNat (encPair encNat encNat))).prod
    ((even_poly.comp tail.fst').prod (even_poly.comp tail.snd'))

private theorem pool_poly : ComputableInPolyTime pool encCNF N :=
  listAppend' (const [1,3,5,7]) ((map even_poly).comp (visible_poly.comp plant_poly))

private theorem guarded_poly : ComputableInPolyTime guarded encCNF encForm := by
  have skip := bool_and' (ComputableInPolyTime.bne (id' (encIn := encNat)) (const 0))
    (ComputableInPolyTime.bne (id' (encIn := encNat)) (const 2))
  have emits : ComputableInPolyTime (fun v : Nat => (v,0,2)) encNat encTriple :=
    id'.prod (const (0,2))
  exact (map emits).comp ((filter skip).comp pool_poly)

theorem instanceOf_poly : ComputableInPolyTime instanceOf encCNF encForm :=
  listAppend' (listAppend' (const fan) guarded_poly) ((map move_poly).comp plant_poly)

theorem reduce_poly : ComputableInPolyTime reduce encCNF encForm :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite instanceOf_poly (const [])

theorem noOrder_reduction : PolyTimeReducible encCNF encForm NAEEUThreeSAT NoOrderProblem :=
  ⟨reduce,reduce_poly,fun f => (reduce_noOrder f).symm⟩

theorem noOrder_npComplete : NPComplete encForm NoOrderProblem :=
  ⟨noOrder_mem_NP,NAEEUThreeSAT_npComplete.2.trans noOrder_reduction⟩

def CanOrient (f : Form) : Prop := ∃ choose,Faithful (orient f choose)

theorem canOrient_coNPComplete : coNPComplete encForm {f | CanOrient f} := by
  classical
  have eq : NoOrderProblemᶜ = {f | CanOrient f} := Set.ext (fun f => by simp [NoOrderProblem,NoOrder,CanOrient])
  exact eq ▸ noOrder_npComplete.compl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation
