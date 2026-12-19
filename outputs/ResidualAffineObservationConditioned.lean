import ResidualAffineObservationComponents
import ResidualAffinePhaseMaskSeparatorSolver
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderCount

/-! Branch on independent readings of a candidate cut, then factor each affine phase. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineClauseVolume (Query Satisfiable)
open Cofactor (Assignment)
open ClosedComponentSqueeze (assignments assignments_of_fits assignments_count)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open CanonicalResidual.PinSummary.ExteriorScope

local notation "Pivots" => CanonicalResidual.AffineTriangularPivots.pivots
local notation "Interface" => CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.candidates

set_option maxHeartbeats 2000000
set_option maxRecDepth 12500

def cutBasis (F : Equations) (cut : List Nat) : List Nat :=
  Pivots (homogeneous F) cut.dedup

theorem cutBasis_sublist (F : Equations) (cut : List Nat) : (cutBasis F cut).Sublist cut.dedup :=
  AffineTriangularPivots.pivots_sublist .. 

theorem cutBasis_nodup (F : Equations) (cut : List Nat) : (cutBasis F cut).Nodup :=
  (cutBasis_sublist F cut).nodup (List.nodup_dedup _)

theorem cutBasis_bound (F : Equations) (cut : List Nat) : (cutBasis F cut).length ≤ cut.length :=
  (cutBasis_sublist F cut).length_le.trans (List.dedup_sublist _).length_le

private theorem homogeneous_zero (F : Equations) : AffineTriangularPivots.Homogeneous (homogeneous F) := by
  intro e he
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem cutBasis_realizes {F : Equations} (live : XORSAT.Satisfiable F)
    (cut : List Nat) (wanted : Assignment) :
    ∃ a, F.Holds a ∧ ∀ v ∈ cutBasis F cut,a v = wanted v := by
  obtain ⟨a,ha⟩ := live
  obtain ⟨d,hd,values⟩ := AffineTriangularPivots.models_match_pivots (homogeneous_zero F) cut.dedup
    (FlipNormalization.xor a wanted)
  have dir (e : AffineRows.Eqn) (he : e ∈ F) :
      ((e.vars.map d).sum : Bool) = false :=
    hd ⟨e.vars,false⟩ (List.mem_map_of_mem he)
  refine ⟨FlipNormalization.xor a d,AffineTriangularPivots.xor_board ha dir,?_⟩
  intro v hv
  change (a v ^^ d v) = wanted v
  have reply := values v hv
  change d v = (a v ^^ wanted v) at reply
  rw [reply]
  cases a v <;> cases wanted v <;> rfl

theorem cutBasis_determines {F : Equations} {cut : List Nat} {a b : Assignment}
    (ha : F.Holds a) (hb : F.Holds b) (same : ∀ v ∈ cutBasis F cut, a v = b v) :
    ∀ v ∈ cut, a v = b v := by
  let d := FlipNormalization.xor a b
  have hd : (homogeneous F).Holds d :=
    (AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Hardness.kernel_xor_exact ha b).mpr hb
  have agrees : AffineTriangularPivots.sameAt (cutBasis F cut) d (fun _ => false) := by
    intro v hv
    change (a v ^^ b v) = false
    rw [same v hv]
    cases b v <;> rfl
  have zero := AffineTriangularPivots.models_equal_on_names (homogeneous_zero F) cut.dedup
    hd (AffineTriangularPivots.zero_model (homogeneous_zero F)) agrees
  intro v hv
  have bit : (a v ^^ b v) = false := zero v (List.mem_dedup.mpr hv)
  have identifies (x y : Bool) : (x ^^ y) = false → x = y := by cases x <;> cases y <;> decide
  exact identifies _ _ bit

/-- Even a choice of Boolean coordinates outside the proposed cut needs at least this many bits. -/
theorem cutBasis_minimal {F : Equations} (live : XORSAT.Satisfiable F) (cut coords : List Nat)
    (determines : ∀ a b : Assignment, F.Holds a → F.Holds b →
      (∀ v ∈ coords,a v = b v) → ∀ v ∈ cut,a v = b v) :
    (cutBasis F cut).length ≤ coords.length := by
  classical
  let base := (cutBasis F cut).toFinset
  let visible := coords.toFinset
  have witnesses (x : ↑base → Bool) : ∃ a, F.Holds a ∧ ∀ v : ↑base,a v.val = x v := by
    let wanted : Assignment := fun v => if hv : v ∈ base then x ⟨v,hv⟩ else false
    obtain ⟨a,ha,onBits⟩ := cutBasis_realizes live cut wanted
    exact ⟨a,ha,fun v => (onBits v.val (List.mem_toFinset.mp v.property)).trans (dite_eq_left v.property)⟩
  let model (x : ↑base → Bool) : Assignment := Classical.choose (witnesses x)
  let reading (x : ↑base → Bool) (v : ↑visible) : Bool := model x v.val
  have injective : Function.Injective reading := by
    intro x y equal
    have hx := Classical.choose_spec (witnesses x)
    have hy := Classical.choose_spec (witnesses y)
    have agrees (v : Nat) (hv : v ∈ coords) : model x v = model y v :=
      congrFun equal ⟨v,List.mem_toFinset.mpr hv⟩
    have atCut := determines (model x) (model y) hx.1 hy.1 agrees
    funext j
    have inside := (cutBasis_sublist F cut).subset (List.mem_toFinset.mp j.property)
    exact (hx.2 j).symm.trans ((atCut j.val (List.mem_dedup.mp inside)).trans (hy.2 j))
  have count := Fintype.card_le_of_injective reading injective
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at count
  have rank : base.card ≤ visible.card := by
    by_contra! greater
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) greater)) count
  have left : base.card = (cutBasis F cut).length :=
    List.toFinset_card_of_nodup (cutBasis_nodup F cut)
  rw [← left]
  exact rank.trans (List.toFinset_card_le _)

/-- Every word of the compressed cut is feasible on a live affine board. -/
theorem phase_realizes {q : Query} (live : XORSAT.Satisfiable q.1) (cut : List Nat)
    {word : List Bool} (width : word.length = (cutBasis q.1 cut).length) :
    XORSAT.Satisfiable (phaseBoard q (cutBasis q.1 cut) word) := by
  let ns := cutBasis q.1 cut
  have widthNS : word.length = ns.length := width
  let wanted : Assignment := SameScopeTrim.value ns word
  obtain ⟨a,ha,on⟩ := cutBasis_realizes live cut wanted
  have fit : ns.map a = word := by
    apply List.ext_getElem? 
    intro i
    by_cases index : i < ns.length
    · have into : ns[i] ∈ ns := List.getElem_mem index
      have key : ns.idxOf ns[i] = i := (cutBasis_nodup q.1 cut).idxOf_getElem i index
      have insideWord : i < word.length := by rwa [widthNS]
      simp [index,on _ into,wanted,SameScopeTrim.value,key,insideWord]
    · have noWord : word.length ≤ i := by omega
      simp [List.getElem?_eq_none (show ns.length ≤ i by omega),List.getElem?_eq_none noWord]
  exact ⟨a,(holds_append ..).mpr ⟨(phasePins_exact width a).mpr fit,ha⟩⟩

def condition (q : Query) (ns : List Nat) (word : List Bool) : Query := (phaseBoard q ns word,q.2)

theorem phase_scope_exact {q : Query} {cut : List Nat} {word : List Bool}
    (width : word.length = (cutBasis q.1 cut).length) {a : Assignment}
    (on : (phaseBoard q (cutBasis q.1 cut) word).Holds a) (b : Assignment) :
    (phaseBoard q (cutBasis q.1 cut) word).Holds b ↔
      q.1.Holds b ∧ ∀ v ∈ cut,b v = a v := by
  obtain ⟨pinsA,baseA⟩ := (holds_append ..).mp on
  have mapA := (phasePins_exact width a).mp pinsA
  constructor
  · intro fit
    obtain ⟨pinsB,baseB⟩ := (holds_append ..).mp fit
    have equal := ((phasePins_exact width b).mp pinsB).trans mapA.symm
    refine ⟨baseB,cutBasis_determines baseB baseA (fun v hv => ?_)⟩
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp hv
    have same := congrArg (fun xs : List Bool => xs[i]?) equal
    simpa only [List.getElem?_map,slot,Option.map_some,Option.some.injEq] using same
  · rintro ⟨baseB,same⟩
    have writes : (cutBasis q.1 cut).map b = (cutBasis q.1 cut).map a :=
      List.map_congr_left fun v hv => same v (List.mem_dedup.mp ((cutBasis_sublist ..).subset hv))
    exact (holds_append ..).mpr ⟨(phasePins_exact width b).mpr (writes.trans mapA),baseB⟩

def atBasis (phaseCap localCap : Nat) (q : Query) (ns : List Nat) : Option Bool :=
  if ns.length ≤ phaseCap then
    Separator.somePhase ((assignments phaseCap ns).map fun word => Components.solve localCap (condition q ns word))
  else none

def inspect (phaseCap localCap : Nat) (q : Query) (cut : List Nat) : Option Bool :=
  atBasis phaseCap localCap q (cutBasis q.1 cut)

theorem phase_cases (q : Query) (ns : List Nat) {cap : Nat} (fits : ns.length ≤ cap) :
    Satisfiable q ↔ ∃ w ∈ assignments cap ns, Satisfiable (condition q ns w) := by
  constructor
  · rintro ⟨a,ha,model⟩
    let word := ns.map a
    have size : word.length = ns.length := List.length_map _
    have used : word ∈ assignments cap ns := by
      rw [assignments_of_fits fits]
      exact (mem_bitWords ns.length word).mpr size
    exact ⟨word,used,a,(holds_append ..).mpr ⟨(phasePins_exact size a).mpr rfl,ha⟩,model⟩
  · rintro ⟨w,_,a,ha,model⟩
    exact ⟨a,((holds_append ..).mp ha).2,model⟩

theorem atBasis_exact {phaseCap localCap : Nat} {q : Query} {ns : List Nat} {b : Bool}
    (hit : atBasis phaseCap localCap q ns = some b) : b = true ↔ Satisfiable q := by
  unfold atBasis at hit
  split at hit
  · rename_i fits
    let rs := (assignments phaseCap ns).map fun w => Components.solve localCap (condition q ns w)
    have result : Separator.somePhase rs = some b := hit
    unfold Separator.somePhase at result
    split at result
    · rename_i yes
      obtain rfl := Option.some.inj result
      obtain ⟨_,listed,done⟩ := List.any_eq_true.mp yes
      obtain ⟨w,used,rfl⟩ := List.mem_map.mp listed
      exact iff_of_true rfl ((phase_cases q ns fits).mpr
        ⟨w,used,(Components.solve_exact (beq_iff_eq.mp done)).mp rfl⟩)
    · split at result
      · rename_i no
        obtain rfl := Option.some.inj result
        exact iff_of_false Bool.false_ne_true fun sat => by
          obtain ⟨w,used,live⟩ := (phase_cases q ns fits).mp sat
          have reply := beq_iff_eq.mp (List.all_eq_true.mp no _ (List.mem_map_of_mem used))
          exact Bool.false_ne_true ((Components.solve_exact reply).mpr live)
      · contradiction
  · contradiction

theorem inspect_exact {phaseCap localCap : Nat} {q : Query} {cut : List Nat} {b : Bool}
    (hit : inspect phaseCap localCap q cut = some b) : b = true ↔ Satisfiable q :=
  atBasis_exact hit

theorem inspect_covered {phaseCap localCap : Nat} {q : Query} {cut : List Nat}
    (fits : (cutBasis q.1 cut).length ≤ phaseCap)
    (small : ∀ w ∈ assignments phaseCap (cutBasis q.1 cut),
      ∀ p ∈ Components.pieces (condition q (cutBasis q.1 cut) w),(coordinates p).length ≤ localCap) :
    (inspect phaseCap localCap q cut).isSome = true := by
  let rs := (assignments phaseCap (cutBasis q.1 cut)).map
    fun w => Components.solve localCap (condition q (cutBasis q.1 cut) w)
  by_cases yes : rs.any (· == some true) = true
  · simp [inspect,atBasis,fits,Separator.somePhase,rs,yes]
  · have no : rs.all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
      have available := Components.solve_available (small w hw)
      cases hit : Components.solve localCap (condition q (cutBasis q.1 cut) w) with
      | none => simp [hit] at available
      | some b =>
        cases b
        · rfl
        · exact (yes (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem hw,by simp [hit]⟩)).elim
    simp [inspect,atBasis,fits,Separator.somePhase,rs,yes,no]

def catalogue : Nat → List Nat → List (List Nat)
  | 0, names => Interface 0 names
  | k+1, names => catalogue k names ++ Interface (k+1) names

theorem catalogue_exact {depth : Nat} {ns cut : List Nat} :
    cut ∈ catalogue depth ns ↔ cut.length ≤ depth ∧ cut ⊆ ns ∧ cut.Pairwise (· < ·) := by
  induction depth with
  | zero => simp [catalogue,CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.candidates_spec]
  | succ k ih =>
    rw [catalogue,List.mem_append,ih,
      CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.candidates_spec]
    constructor
    · rintro (⟨smaller,inScope,order⟩ | ⟨exactSize,inScope,order⟩)
      · exact ⟨smaller.step,inScope,order⟩
      · exact ⟨exactSize.le,inScope,order⟩
    · rintro ⟨size,inScope,order⟩
      by_cases smaller : cut.length ≤ k
      · exact Or.inl ⟨smaller,inScope,order⟩
      · exact Or.inr ⟨by omega,inScope,order⟩

theorem catalogue_count {ns : List Nat} (dedup : ns.Nodup) (depth : Nat) :
    (catalogue depth ns).length = ((List.range (depth+1)).map (fun i => ns.length.choose i)).sum := by
  induction depth with
  | zero =>
    simp [catalogue,CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.candidates]
  | succ k ih =>
    rw [catalogue,List.length_append,ih,
      CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.candidates_length dedup (k+1)]
    have range : List.range (k+1+1) = List.range (k+1) ++ [k+1] := List.range_succ
    simp only [range,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero]

def search (width localCap : Nat) (q : Query) : Option Bool :=
  (catalogue width q.2.distinctVars).findSome? (inspect width localCap q)

theorem search_exact {width localCap : Nat} {q : Query} {b : Bool} (hit : search width localCap q = some b) :
    b = true ↔ Satisfiable q := by
  obtain ⟨cut,_,got⟩ := List.exists_of_findSome?_eq_some hit
  exact inspect_exact got

theorem search_covered {width localCap : Nat} {q : Query} {cut : List Nat}
    (legal : cut ∈ catalogue width q.2.distinctVars)
    (small : ∀ w ∈ assignments width (cutBasis q.1 cut),
      ∀ p ∈ Components.pieces (condition q (cutBasis q.1 cut) w),(coordinates p).length ≤ localCap) :
    (search width localCap q).isSome = true := by
  have fits := (cutBasis_bound q.1 cut).trans (catalogue_exact.mp legal).1
  have done := inspect_covered fits small
  cases h : search width localCap q with
  | some => rfl
  | none =>
    have absent := List.findSome?_eq_none_iff.mp h cut legal
    simp [absent] at done

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned
