import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedMixedRegionCore
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedMixedRegionNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion

open SignedSharing (encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2100000

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev F := encForm
private abbrev S := encState
private abbrev V := encNames
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev Q := encQuery
private abbrev H := encPair S V
private abbrev O := encOption B

private def storage (n : Nat) : Nat :=
  2*((5*n)*(2*((n+2)*(4*n+5))+1))+(n+1)

private theorem storage_bound {s : State} {limit rounds : Nat} (fuel : rounds ≤ s.2.length) :
    (S (((step limit)^[rounds]) s)).length ≤ storage (H (s,Projected.keys s)).length := by
  let out := ((step limit)^[rounds]) s
  let n := (H (s,Projected.keys s)).length
  have startLen : (S s).length ≤ n := length_le_encPair_left S V (s,Projected.keys s)
  have boardLen : (C s.1).length ≤ n := (length_le_encPair_left C F s).trans startLen
  have rowsLen : (F s.2).length ≤ n := (length_le_encPair_right C F s).trans startLen
  have nameLen : (V (Projected.keys s)).length ≤ n := length_le_encPair_right S V (s,Projected.keys s)
  have countBoard : s.1.length ≤ n := (length_le_length_encList R s.1).trans boardLen
  have countRows : s.2.length ≤ n := (length_le_length_encList encTriple s.2).trans rowsLen
  have shape := iteration (limit := limit) s rounds
  have count : out.1.length ≤ 5*n := by
    have cap := shape.2.2.1
    change out.1.length ≤ s.1.length+4*rounds at cap
    omega
  have rank : ∀ c ∈ out.1,c.length ≤ n+2 := by
    apply shape.2.2.2 (n+2) (by omega)
    intro c used
    have lengthC := (length_le_length_encList L c).trans
      ((length_le_encList_of_mem R used).trans boardLen)
    omega
  have rowBits (r : Cslib.Logic.PL.Clause Nat) (used : r ∈ out.1) :
      (R r).length ≤ (n+2)*(4*n+5) := by
    have litBits (l : Literal Nat) (part : l ∈ r) : (L l).length ≤ 2*n+2 := by
      have present : l.1 ∈ out.1.vars := CNF.mem_vars.mpr ⟨r,used,l.2,part⟩
      have inKeys : l.1 ∈ Projected.keys out := List.mem_dedup.mpr
        (List.mem_append_left _ (CNF.mem_distinctVars.mpr present))
      have label := (length_le_encList_of_mem N (shape.2.1 inKeys)).trans nameLen
      simp only [L,length_encPair,encBool_apply,List.length_cons,List.length_nil]
      omega
    have exactBound := (length_encList_le L r litBits).trans
      (Nat.mul_le_mul_right (2*(2*n+2)+1) (rank r used))
    rw [show 2*(2*n+2)+1 = 4*n+5 by omega] at exactBound
    exact exactBound
  have cnfCap := (length_encList_le R out.1 rowBits).trans
    (Nat.mul_le_mul_right (2*((n+2)*(4*n+5))+1) count)
  have rawCap := (length_encList_sublist encTriple shape.1).trans rowsLen
  change (C out.1).length ≤ (5*n)*(2*((n+2)*(4*n+5))+1) at cnfCap
  change (F out.2).length ≤ n at rawCap
  change (S out).length ≤ storage n
  rw [show (S out).length = 2*(C out.1).length+1+(F out.2).length from length_encPair out]
  change 2*(C out.1).length+1+(F out.2).length ≤ storage n
  rw [storage]
  omega

theorem core_poly (limit : Nat) : ComputableInPolyTime (core limit) S S := by
  let extent := (length_list encTriple).comp (snd C F)
  let paired := (id' (encIn := S)).prod Projected.keys_poly
  have n := paired.polyBounded_length
  have size := ((PolyBounded.const 2).mul (((PolyBounded.const 5).mul n).mul
      (((PolyBounded.const 2).mul ((n.add (.const 2)).mul
        (((PolyBounded.const 4).mul n).add (.const 5)))).add (.const 1)))).add (n.add (.const 1))
  have bound : PolyBounded (fun s : State => (S s).length)
      (fun s => storage (H (s,Projected.keys s)).length) := by
    simpa only [storage,Function.comp_apply,paired] using size
  have actual := iterate extent id' (step_poly limit) bound (fun s rounds enough =>
    storage_bound (s := s) (limit := limit) (rounds := rounds) enough)
  exact actual.of_enc_eq (fun s => by unfold core; rfl)

theorem normalize_poly (limit : Nat) : ComputableInPolyTime (normalize limit) Q S :=
  (core_poly limit).comp (RegionPeel.normalize_poly limit)

theorem answer_poly : ComputableInPolyTime answer S O :=
  (TwoSAT.computableInPolyTime_solve.comp (fst C F)).ite
    (((listIsEmpty' encTriple).comp (snd C F)).ite (const (some true)) (const none))
    (const (some false))

theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) Q O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b)
    (answer_poly.comp (normalize_poly limit)) (RegionPeel.solve_poly limit cap)
    ((optionSome B).comp (snd Q B))).of_enc_eq (fun q => by
      cases h : answer (normalize limit q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion
