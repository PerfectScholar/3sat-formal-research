import ResidualAffinePhaseMaskSeparatorRank
import ResidualGuardedLayerCut
import ResidualJointParityFixed

/-! Fixing the two halves by ordinary unit clauses realizes an exact equality
matrix of order two to the bridge rank. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations)
open Cofactor (Assignment)
open TwoTerminal (Names)
open AffineClauseVolume (Satisfiable)

abbrev BoardModel (F : Equations) := {a : Assignment // F.Holds a}

def fixNames (ns : Names) (a : Assignment) : CNF Nat :=
  GuardedLayerCut.unitRows (ns.map fun v => (v,a v))

theorem fixNames_exact (ns : Names) (a b : Assignment) :
    (fixNames ns a).eval b = true ↔ ∀ v ∈ ns, b v = a v := by
  rw [fixNames,GuardedLayerCut.unitRows_exact]
  simp only [List.forall_mem_map,Literal.eval,beq_iff_eq]

def leftUnits (F : Equations) (cut : Names) (a : Assignment) : CNF Nat :=
  fixNames ((XORSAT.labels F).filter cut.contains) a

def rightUnits (F : Equations) (cut : Names) (a : Assignment) : CNF Nat :=
  fixNames (outsideNames F cut) a

def unitQuery (F : Equations) (cut : Names) (a b : Assignment) : Query :=
  (F,leftUnits F cut a ++ rightUnits F cut b)

theorem unitQuery_exact (F : Equations) (cut : Names) (a b : Assignment) :
    Satisfiable (unitQuery F cut a b) ↔ F.Holds (merge cut b a) := by
  constructor
  · rintro ⟨m,onBoard,clauses⟩
    have both : (leftUnits F cut a).eval m = true ∧ (rightUnits F cut b).eval m = true := by
      simpa only [unitQuery,CNF.eval_append,Bool.and_eq_true] using clauses
    have agree (v : Nat) (named : v ∈ XORSAT.labels F) : m v = merge cut b a v := by
      by_cases inCut : v ∈ cut
      · have inLeft : v ∈ (XORSAT.labels F).filter cut.contains := by simp [named,inCut]
        simpa only [merge,inCut,ite_true] using (fixNames_exact _ _ _).mp both.1 v inLeft
      · have inRight : v ∈ outsideNames F cut := by simp [outsideNames,named,inCut]
        simpa only [merge,inCut,ite_false] using (fixNames_exact _ _ _).mp both.2 v inRight
    intro e he
    have same : e.vars.map m = e.vars.map (merge cut b a) :=
      List.map_congr_left fun v hv => agree v (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
    simpa only [AffineEquation.Holds,same] using onBoard e he
  · intro merged
    refine ⟨merge cut b a,merged,?_⟩
    have left : (leftUnits F cut a).eval (merge cut b a) = true := by
      apply (fixNames_exact ..).mpr
      intro v hv
      have inCut := List.contains_iff_mem.mp (List.mem_filter.mp hv).2
      simp [merge,inCut]
    have right : (rightUnits F cut b).eval (merge cut b a) = true := by
      apply (fixNames_exact ..).mpr
      intro v hv
      have outside : v ∉ cut := by simpa [outsideNames] using (List.mem_filter.mp hv).2
      simp [merge,outside]
    simpa only [unitQuery,CNF.eval_append,Bool.and_eq_true] using And.intro left right

theorem unit_diagonal {F : Equations} (cut : Names) (a b : BoardModel F) :
    Satisfiable (unitQuery F cut a.val b.val) ↔
      readWord cut (bridge F cut) a.val = readWord cut (bridge F cut) b.val :=
  (unitQuery_exact ..).trans ((merge_iff_signature cut a.property b.property).trans list_signature_eq)

theorem word_card (rows : Equations) : Nat.card (Word rows) = 2^rows.length := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem unit_signature_cover {F : Equations} (cut : Names) (a b : BoardModel F) :
    Satisfiable (unitQuery F cut a.val b.val) ↔ ∃ word : Word (bridge F cut),
      readWord cut (bridge F cut) a.val = word ∧ readWord cut (bridge F cut) b.val = word := by
  rw [unit_diagonal]
  exact ⟨fun eq => ⟨_,eq,rfl⟩,fun ⟨_,left,right⟩ => left.trans right.symm⟩

theorem unit_rectangles_attained (F : Equations) (cut : Names) :
    ∃ left right : Word (bridge F cut) → CNF Nat → Prop, ∀ a b : BoardModel F,
      Satisfiable (unitQuery F cut a.val b.val) ↔
        ∃ w, left w (leftUnits F cut a.val) ∧ right w (rightUnits F cut b.val) := by
  let read (a : BoardModel F) := readWord cut (bridge F cut) a.val
  refine ⟨fun w u => ∃ a : BoardModel F, leftUnits F cut a.val = u ∧ read a = w,
    fun w u => ∃ a : BoardModel F, rightUnits F cut a.val = u ∧ read a = w,fun a b => ?_⟩
  constructor
  · intro yes
    exact ⟨read b,⟨a,rfl,(unit_diagonal cut a b).mp yes⟩,⟨b,rfl,rfl⟩⟩
  · rintro ⟨_,⟨x,left,hx⟩,⟨y,right,hy⟩⟩
    have fits := (unit_diagonal cut x y).mpr (hx.trans hy.symm)
    change Satisfiable (F,leftUnits F cut x.val ++ rightUnits F cut y.val) at fits
    simpa only [unitQuery,left,right] using fits

/-- Each independently tested accepting case can contain at most one matched
pair of representative unit assignments. -/
theorem unit_rectangles_minimum {K : Type} [Finite K] {F : Equations} (cut : Names)
    (live : XORSAT.Satisfiable F) (left right : K → CNF Nat → Prop)
    (correct : ∀ a b : BoardModel F, Satisfiable (unitQuery F cut a.val b.val) ↔
      ∃ k, left k (leftUnits F cut a.val) ∧ right k (rightUnits F cut b.val)) :
    2^(bridge F cut).length ≤ Nat.card K := by
  classical
  let words := Word (bridge F cut)
  have models (w : words) : ∃ a : BoardModel F, readWord cut (bridge F cut) a.val = w := by
    obtain ⟨a,ha,signature⟩ := all_bridge_words cut live w
    exact ⟨⟨a,ha⟩,signature⟩
  choose model reads using models
  have hit (w : words) : ∃ k, left k (leftUnits F cut (model w).val) ∧
      right k (rightUnits F cut (model w).val) :=
    (correct _ _).mp ((unit_diagonal cut _ _).mpr rfl)
  choose index accepts using hit
  have injective : Function.Injective index := by
    intro x y equal
    have cross := (correct (model x) (model y)).mpr
      ⟨index x,(accepts x).1,equal.symm ▸ (accepts y).2⟩
    exact (reads x).symm.trans (((unit_diagonal cut _ _).mp cross).trans (reads y))
  exact (word_card (bridge F cut)) ▸ Nat.card_le_card_of_injective index injective

theorem unit_query_decides (q : Query) (allUnits : ∀ r ∈ q.2, r.length ≤ 1) :
    ∃ b, Cofactor.AffineHorn.JointParity.solve q = some b ∧ (b = true ↔ Satisfiable q) := by
  let b := XORSAT.solve (Cofactor.AffineHorn.JointParity.board q)
  have fit : Cofactor.AffineHorn.JointParity.fits q = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true_eq.mpr (allUnits r hr)
  have reply : Cofactor.AffineHorn.JointParity.solve q = some b := by
    simp [Cofactor.AffineHorn.JointParity.solve,fit,b]
  exact ⟨b,reply,Cofactor.AffineHorn.JointParity.solve_exact reply⟩

theorem unit_query_poly : ComputableInPolyTime Cofactor.AffineHorn.JointParity.solve
    encQuery (encOption encBool) :=
  Cofactor.AffineHorn.JointParity.solve_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator
