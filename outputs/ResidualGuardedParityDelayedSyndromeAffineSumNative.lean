import ResidualGuardedParityDelayedSyndromeAffineTable
import ResidualGuardedParityDelayedSyndromeImageNative

/-! Native binary certificates for an affine signature sum and an explicit cover merge. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations Eqn encSystem encEqn encNames)

set_option maxHeartbeats 800000

abbrev encCover := encList encSystem
abbrev encSum := encPair encUnary (encPair encSystem encSystem)
abbrev encMerge := encPair encUnary (encPair encCover encCover)
private abbrev encProject := encPair encSystem (encPair encNames encSystem)

private def readIndex (p : Nat × Nat) : Nat :=
  ((List.range p.1).find? (fun j => decide (SignatureImage.coordinate 0 j=p.2))).getD 0

private theorem readIndex_at (r j : Nat) (inside : j < r) :
    readIndex (r,SignatureImage.coordinate 0 j) = j := by
  have hit : ((List.range r).find? (fun i => decide
      (SignatureImage.coordinate 0 i = SignatureImage.coordinate 0 j))) = some j := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨by simp,j,by simpa only [List.length_range] using inside,List.getElem_range _,?_⟩
    intro i hi
    simp only [List.getElem_range,Bool.not_eq_true',decide_eq_false_iff_not]
    exact fun eq => (Nat.ne_of_lt hi) (SignatureImage.coordinate_inj eq).2
  simp only [readIndex,hit,Option.getD_some]

private theorem tag_poly : ComputableInPolyTime (SignatureImage.coordinate 0) encUnary encNat := by
  have n := unary_to_binary
  have f := binary_add' (binary_mul' (const 2) (binary_mul' n n)) (const 1)
  exact f.of_enc_eq (fun j => congrArg encNat (by
    rcases Nat.eq_zero_or_pos j with rfl | pos
    · rfl
    · simp [SignatureImage.coordinate,Nat.pair,pos]))

private theorem readIndex_poly : ComputableInPolyTime readIndex (encPair encUnary encNat) encNat := by
  let input := encPair encUnary encNat
  have keys := unary_range' (fst encUnary encNat)
  have test := decide_eq' (tag_poly.comp (snd input encUnary)) (fst input encUnary).snd'
  have search := findWithInput
    (test := fun (p : Nat × Nat) j => decide (SignatureImage.coordinate 0 j = p.2)) keys test
  exact unary_to_binary.comp (optionGetDWithInput search (const 0))

private theorem mapVars_poly {ρ : Nat → Nat} (h : ComputableInPolyTime ρ encNat encNat) :
    ComputableInPolyTime (mapVars ρ) encSystem encSystem := by
  let vars := encAffineEquation_vars_polyTime encNat (id' (encIn := encEqn))
  let rhs := encAffineEquation_rhs_polyTime encNat (id' (encIn := encEqn))
  exact map (encAffineEquation_mk_polyTime encNat ((map h).comp vars) rhs)

private def remap (p : Nat × Equations) : Equations := mapVars (fun v => readIndex (p.1,v)) p.2

private theorem remap_poly : ComputableInPolyTime remap (encPair encUnary encSystem) encSystem := by
  let input := encPair encUnary encSystem
  let row := encPair input encEqn
  let e := snd input encEqn
  have newNames := mapWithInput (f := fun (p : (Nat × Equations) × Eqn) v => readIndex (p.1.1,v))
    (encAffineEquation_vars_polyTime encNat e) (readIndex_poly.comp ((fst row encNat).fst'.fst'.prod (snd row encNat)))
  have tagged := encAffineEquation_mk_polyTime encNat newNames (encAffineEquation_rhs_polyTime encNat e)
  unfold remap mapVars
  exact mapWithInput (f := fun (p : Nat × Equations) (e : Eqn) =>
      (⟨e.vars.map (fun v => readIndex (p.1,v)),e.rhs⟩ : Eqn))
    (snd encUnary encSystem) tagged

private theorem project_poly : ComputableInPolyTime
    (fun p : Equations × (List Nat × Equations) => project p.1 p.2.1 p.2.2) encProject encSystem := by
  let g := fst encSystem (encPair encNames encSystem)
  let p := snd encSystem (encPair encNames encSystem)
  let env := p.fst'.prod (const (encOut := encCover) ([] : Cover))
  have request := (g.prod ((const (encOut := encUnary) 0).prod env)).prod p.snd'
  have operation := remap_poly.comp (((length_list encEqn).comp g).prod (SignatureImage.image_poly.comp request))
  refine operation.of_enc_eq (fun ⟨G,ns,F⟩ => congrArg encSystem ?_)
  change mapVars index (SignatureImage.image G 0 (ns,[]) F) =
    mapVars (fun v => readIndex (G.length,v)) (SignatureImage.image G 0 (ns,[]) F)
  unfold mapVars
  apply List.map_congr_left
  intro e he
  have matchName (v : Nat) (hv : v ∈ e.vars) : index v = readIndex (G.length,v) := by
    have named := SignatureImage.factor_scoped G 0 (ns,[F]) _ (List.mem_map_of_mem List.mem_cons_self) e he v hv
    obtain ⟨j,inside,rfl⟩ := SignatureImage.names_exact.mp named
    rw [index_coordinate,readIndex_at _ _ inside]
  rw [List.map_congr_left matchName]

private theorem left_poly : ComputableInPolyTime left encNat encNat := binary_mul' (const 2) id'

private theorem right_poly : ComputableInPolyTime right encNat encNat := binary_add' left_poly (const 1)

private theorem lane_poly : ComputableInPolyTime (fun j => [left j,right j]) encUnary encNames :=
  cons' (left_poly.comp unary_to_binary) (cons' (right_poly.comp unary_to_binary) (const []))

private theorem lanes_poly : ComputableInPolyTime lanes encUnary encNames := by
  unfold lanes
  exact flatMapWithInput (f := fun (_ : Nat) j => [left j,right j]) (unary_range' id')
    (lane_poly.comp (snd encUnary encUnary))

private theorem interface_poly : ComputableInPolyTime interface encUnary encSystem := by
  unfold interface
  have row := encAffineEquation_mk_polyTime encNat lane_poly (const false)
  exact (map row).comp (unary_range' id')

attribute [local irreducible] project mapVars interface lanes

theorem sum_poly : ComputableInPolyTime (fun p : Nat × (Equations × Equations) => sum p.1 p.2.1 p.2.2)
    encSum encSystem := by
  let r := fst encUnary (encPair encSystem encSystem)
  let body := snd encUnary (encPair encSystem encSystem)
  have rows := listAppend' ((mapVars_poly left_poly).comp body.fst') ((mapVars_poly right_poly).comp body.snd')
  unfold sum
  exact (project_poly.comp ((interface_poly.comp r).prod ((lanes_poly.comp r).prod rows))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] sum

private theorem slice_poly : ComputableInPolyTime
    (fun p : (Nat × (Cover × Cover)) × Equations => p.1.2.2.map (sum p.1.1 p.2))
    (encPair encMerge encSystem) encCover := by
  let s := encPair encMerge encSystem
  let p := fst encMerge encSystem
  let ctx := fst s encSystem
  have key := ctx.fst'.fst'.prod (ctx.snd'.prod (snd s encSystem))
  exact mapWithInput (f := fun (p : (Nat × (Cover × Cover)) × Equations) F => sum p.1.1 p.2 F)
    p.snd'.snd' (sum_poly.comp key)

theorem merge_poly : ComputableInPolyTime (fun p : Nat × (Cover × Cover) => merge p.1 p.2.1 p.2.2)
    encMerge encCover := by
  unfold merge
  exact flatMapWithInput (f := fun (p : Nat × (Cover × Cover)) F => p.2.2.map (sum p.1 F))
    (snd encUnary (encPair encCover encCover)).fst' slice_poly

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.sum_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.merge_poly
