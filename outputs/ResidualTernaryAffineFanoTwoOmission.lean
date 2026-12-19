import ResidualTernaryAffineFanoPrivateStarTwoPin

/-! The Fano templates obtained by adding up to two points to a line. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar.DoubleOmission

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano fanoTriples)

def paint (s : Entry) : Assignment := fun v => if v ∈ s.1 then s.2 else !s.2

def outside (L : Names) : Names := activeNames.filter fun v => !L.contains v

def extensions (L : Names) : List Names :=
  (List.range 3).flatMap fun k => (outside L).sublistsLen k

def samples : List Entry :=
  entries.flatMap fun d => (extensions d.1).map fun tail => (d.1 ++ tail,!d.2)

def violations (s : Entry) : Form := fano.filter fun r => !(r.eval (paint s))

theorem sample_violations : samples.all (fun s => decide ((violations s).length ≤ 2)) = true := by
  decide +kernel

theorem sample_width {s : Entry} (source : s ∈ samples) : (violations s).length ≤ 2 :=
  of_decide_eq_true (List.all_eq_true.mp sample_violations s source)

theorem violations_exact {r : Clause Nat} {s : Entry} :
    r ∈ violations s ↔ r ∈ fano ∧ r.eval (paint s) = false := by simp [violations]

theorem points_agree_on_rows {a b : Assignment} (agree : ∀ v ∈ activeNames, a v = b v)
    {r : Clause Nat} (used : r ∈ fano) : r.eval a = r.eval b := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  apply exists_congr
  intro lit
  apply and_congr_right
  intro appears
  rw [agree _ (row_inside used (List.mem_map_of_mem appears))]

theorem a_violation (a : Assignment) : ∃ d ∈ entries, (clause d).eval a = false := by
  by_contra no
  apply Feedback.Pairwise.Fano.unsat_stalled.1
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  rw [← entries_rows] at hr
  obtain ⟨d,used,rfl⟩ := List.mem_map.mp hr
  by_contra good
  exact no ⟨d,used,Bool.eq_false_iff.mpr good⟩

def holes (a : Assignment) (b : Bool) : Names :=
  activeNames.filter fun v => a v != b

theorem mem_holes {a : Assignment} {b : Bool} {v : Nat} :
    v ∈ holes a b ↔ v ∈ activeNames ∧ a v ≠ b := by simp [holes]

private theorem holes_nodup (a : Assignment) (b : Bool) : (holes a b).Nodup :=
  (show activeNames.Nodup from by decide).filter _

private theorem outside_size : ∀ L ∈ fanoTriples, (outside L).length = 4 := by decide +kernel

/-- A violated line and at least two holes give one of the stored extensions. -/
theorem small_has_sample {a : Assignment} {d : Entry} (source : d ∈ entries)
    (bad : (clause d).eval a = false) (enough : 2 ≤ (holes a (!d.2)).length) :
    ∃ s ∈ samples, ∀ v ∈ activeNames, paint s v = a v := by
  let extra := (outside d.1).filter fun v => a v == !d.2
  have room := outside_size d.1 (entry_mem.mp source)
  have avail : holes a (!d.2) ⊆ (outside d.1).filter (fun v => !(a v == !d.2)) := by
    intro v seen
    obtain ⟨inScope,diff⟩ := mem_holes.mp seen
    have off : v ∉ d.1 := fun on => diff (false_row_color bad on)
    simp [outside,inScope,off,diff]
  have few := (holes_nodup a (!d.2)).length_le_of_subset avail
  have sizes : (outside d.1).length = extra.length +
      ((outside d.1).filter (fun v => !(a v == !d.2))).length :=
    List.length_eq_length_filter_add _
  have cap : extra.length < 3 := by omega
  have ext : extra ∈ extensions d.1 := List.mem_flatMap.mpr
    ⟨extra.length,List.mem_range.mpr cap,List.mem_sublistsLen_self List.filter_sublist⟩
  refine ⟨(d.1 ++ extra,!d.2),List.mem_flatMap.mpr
    ⟨d,source,List.mem_map_of_mem ext⟩,?_⟩
  intro v inScope
  by_cases on : v ∈ d.1
  · simpa [paint,on] using (false_row_color bad on).symm
  · have iff : v ∈ extra ↔ a v = !d.2 := by simp [extra,outside,inScope,on]
    by_cases same : a v = !d.2
    · simp [paint,on,iff,same]
    · have value : a v = d.2 := by
        rcases d with ⟨L,b⟩
        cases b <;> simpa using same
      simp [paint,on,iff,value]

theorem affine_xor_three {e : Eqn} {a b c x : Assignment}
    (read : ∀ v ∈ e.vars, x v = a v + b v + c v) (ha : e.Holds a) (hb : e.Holds b) (hc : e.Holds c) :
    e.Holds x := by
  have sum (ys : Names) (agree : ∀ v ∈ ys, x v = a v + b v + c v) :
      (ys.map x).sum = (ys.map a).sum + (ys.map b).sum + (ys.map c).sum := by
    induction ys with
    | nil => simp
    | cons v ys ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [agree v (by simp),ih (fun w hw => agree w (List.mem_cons_of_mem _ hw))]
      ac_rfl
  unfold AffineEquation.Holds at ha hb hc ⊢
  rw [sum _ read,ha,hb,hc]
  generalize e.rhs = z
  cases z <;> decide

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar.DoubleOmission
