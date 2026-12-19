import ResidualAffineObservationConditioned

/-! The loss of observation rank under conditioning is the rank of the cut. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineRelativeBasis (holds_append)
open AffineClauseVolume (Query)
open Cofactor (Assignment)

set_option maxHeartbeats 2400000
set_option maxRecDepth 12500

def rank (F : Equations) (ns : List Nat) : Nat := (cutBasis F ns).length

private theorem cutBasis_inside (F : Equations) (ns : List Nat) : cutBasis F ns ⊆ ns :=
  fun _ h => List.mem_dedup.mp ((cutBasis_sublist F ns).subset h)

/-- Arbitrary independent Boolean readings within a scope cannot outnumber its rank. -/
theorem free_length_le_rank {F : Equations} {scope names : List Nat}
    (unique : names.Nodup) (inside : names ⊆ scope)
    (free : ∀ wanted : Assignment, ∃ a, F.Holds a ∧ ∀ v ∈ names, a v = wanted v) :
    names.length ≤ rank F scope := by
  classical
  let freeNames := names.toFinset
  let base := (cutBasis F scope).toFinset
  have witnesses (x : ↑freeNames → Bool) :
      ∃ a, F.Holds a ∧ ∀ v : ↑freeNames, a v.val = x v := by
    let wanted : Assignment := fun v => if h : v ∈ freeNames then x ⟨v,h⟩ else false
    obtain ⟨a,ha,reads⟩ := free wanted
    exact ⟨a,ha,fun v => (reads v.val (List.mem_toFinset.mp v.property)).trans (dite_eq_left v.property)⟩
  let model (x : ↑freeNames → Bool) : Assignment := Classical.choose (witnesses x)
  let read (x : ↑freeNames → Bool) (v : ↑base) : Bool := model x v.val
  have injective : Function.Injective read := by
    intro x y h
    have hx := Classical.choose_spec (witnesses x)
    have hy := Classical.choose_spec (witnesses y)
    have equal (v : Nat) (hv : v ∈ cutBasis F scope) : model x v = model y v :=
      congrFun h ⟨v,List.mem_toFinset.mpr hv⟩
    have entire := cutBasis_determines hx.1 hy.1 equal
    funext v
    exact (hx.2 v).symm.trans ((entire v.val (inside (List.mem_toFinset.mp v.property))).trans (hy.2 v))
  have count := Fintype.card_le_of_injective read injective
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at count
  have order : freeNames.card ≤ base.card := by
    by_contra! greater
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) greater)) count
  simpa only [rank,freeNames,base,List.toFinset_card_of_nodup unique,
    List.toFinset_card_of_nodup (cutBasis_nodup F scope)] using order

theorem rank_mono_scope (F : Equations) {ns ms : List Nat} (live : XORSAT.Satisfiable F)
    (sub : ns ⊆ ms) : rank F ns ≤ rank F ms :=
  free_length_le_rank (cutBasis_nodup F ns) (fun _ h => sub (cutBasis_inside F ns h))
    (cutBasis_realizes live ns)

theorem rank_observation {q : Query} (live : XORSAT.Satisfiable q.1) :
    rank q.1 q.2.distinctVars = (coordinates q).length :=
  Nat.le_antisymm (cutBasis_minimal live _ _ (coordinates_determine q))
    (coordinates_minimal live (cutBasis_inside q.1 q.2.distinctVars) (by
      intro a b ha hb same
      exact cutBasis_determines (cut := q.2.distinctVars) ha hb same))

private theorem homogeneous_phase {q : Query} {ns : List Nat} {word : List Bool}
    (width : word.length = ns.length) :
    homogeneous (phaseBoard q ns word) = AffineTriangularPivots.cold ns ++ homogeneous q.1 := by
  have pins : homogeneous (phasePins ns word) = AffineTriangularPivots.cold ns := by
    induction ns generalizing word with
    | nil => simp [phasePins,homogeneous,AffineTriangularPivots.cold]
    | cons v vs ih =>
      cases word with
      | nil => simp at width
      | cons b bs =>
        have equal : bs.length = vs.length := Nat.succ.inj width
        have rest := ih equal
        change ⟨[v],false⟩ :: homogeneous (phasePins vs bs) =
          ⟨[v],false⟩ :: AffineTriangularPivots.cold vs
        rw [rest]
  show homogeneous (phasePins ns word ++ q.1) = _
  calc
    homogeneous (phasePins ns word ++ q.1) = homogeneous (phasePins ns word) ++ homogeneous q.1 :=
      List.map_append ..
    _ = _ := congrArg (· ++ homogeneous q.1) pins

/-- The same coordinate list measures the dimension in every branch, independent of its values. -/
theorem phase_basis_independent {q : Query} {ns obs : List Nat} {a b : List Bool}
    (wa : a.length = ns.length) (wb : b.length = ns.length) :
    cutBasis (phaseBoard q ns a) obs = cutBasis (phaseBoard q ns b) obs := by
  unfold cutBasis
  rw [homogeneous_phase wa,homogeneous_phase wb]

private theorem reads_iff_map (ns : List Nat) (a b : Assignment) :
    (∀ v ∈ ns, a v = b v) ↔ ns.map a = ns.map b := by
  constructor
  · exact List.map_congr_left
  · intro equal v hv
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
    have both := congrArg (fun xs : List Bool => xs[i]?) equal
    simpa only [List.getElem?_map,hi,Option.map_some,Option.some.injEq] using both

private theorem phase_reads {q : Query} {ns : List Nat} {a b : Assignment}
    (base : q.1.Holds a) (reads : ∀ v ∈ ns, a v = b v) :
    (phaseBoard q ns (ns.map b)).Holds a :=
  (holds_append ..).mpr ⟨(phasePins_exact (List.length_map _) a).mpr ((reads_iff_map ns a b).mp reads),base⟩

/-- Conditioning consumes precisely the number of independent cut coordinates.
    The ambient scope may include more coordinates than the clauses use. -/
theorem rank_phase_add {q : Query} (live : XORSAT.Satisfiable q.1)
    {cut scope : List Nat} (inside : cut ⊆ scope) {word : List Bool}
    (width : word.length = rank q.1 cut) :
    rank q.1 cut + rank (phaseBoard q (cutBasis q.1 cut) word) scope = rank q.1 scope := by
  let chosen := cutBasis q.1 cut
  let residual := cutBasis (phaseBoard q chosen word) scope
  have phaseLive : XORSAT.Satisfiable (phaseBoard q chosen word) := phase_realizes live cut width
  have equiv (b : Assignment) : cutBasis (phaseBoard q chosen (chosen.map b)) scope = residual :=
    phase_basis_independent (List.length_map _) width
  have combined : chosen ++ residual ⊆ scope := by
    intro v hv
    rcases List.mem_append.mp hv with here | later
    · exact inside (cutBasis_inside q.1 cut here)
    · exact cutBasis_inside (phaseBoard q chosen word) scope later
  have free (wanted : Assignment) :
      ∃ a, q.1.Holds a ∧ ∀ v ∈ chosen ++ residual, a v = wanted v := by
    have wSize : (chosen.map wanted).length = (cutBasis q.1 cut).length := List.length_map _
    obtain ⟨a,model,read⟩ := cutBasis_realizes (phase_realizes live cut wSize) scope wanted
    obtain ⟨pins,base⟩ := (holds_append ..).mp model
    refine ⟨a,base,fun v hv => ?_⟩
    rcases List.mem_append.mp hv with onCut | offCut
    · exact (reads_iff_map chosen a wanted).mpr ((phasePins_exact wSize a).mp pins) v onCut
    · exact read v (by rwa [equiv wanted])
  have unique : (chosen ++ residual).Nodup := by
    refine List.nodup_append.mpr ⟨cutBasis_nodup ..,cutBasis_nodup ..,?_⟩
    intro v left u right sameName
    subst u
    obtain ⟨a,ha,ha0⟩ := cutBasis_realizes phaseLive scope (fun _ => false)
    obtain ⟨b,hb,hb1⟩ := cutBasis_realizes phaseLive scope (fun _ => true)
    have same := ((phase_scope_exact width ha b).mp hb).2 v (cutBasis_inside q.1 cut left)
    exact Bool.false_ne_true ((ha0 v right).symm.trans (same.symm.trans (hb1 v right)))
  have low := free_length_le_rank unique combined free
  have high := cutBasis_minimal live scope (chosen ++ residual) (by
    intro a b ha hb same
    have bothA : (phaseBoard q chosen (chosen.map a)).Holds a := phase_reads ha (fun _ _ => rfl)
    have bothB : (phaseBoard q chosen (chosen.map a)).Holds b :=
      phase_reads hb (fun v hv => (same v (List.mem_append_left _ hv)).symm)
    apply cutBasis_determines (cut := scope) bothA bothB
    intro v hv
    rw [equiv a] at hv
    exact same v (List.mem_append_right _ hv))
  change chosen.length + residual.length = _
  rw [← List.length_append]
  exact Nat.le_antisymm low high

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned