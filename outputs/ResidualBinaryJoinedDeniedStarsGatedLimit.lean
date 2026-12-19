import ResidualBinaryJoinedDeniedStarsGatedBoundary
import ResidualTrailRestriction

namespace CanonicalResidual.BinaryJoinedDeniedStars.GatedImage

open Cslib.Logic.PL Cslib.Complexity
open BinaryOneHotShortening (base base_width)
open DistinctSupports (support support_mem)
open LinearTwoPinMinimum (restrict_view without_support support_length_of_residual)

set_option maxRecDepth 19500
set_option maxHeartbeats 1850000

private theorem no_old_head {f : Rows} {r : Row} (used : r ∈ payload f) (l : Lit) (early : l.1 < 2) :
    l ∉ r := by
  intro yes
  exact payload_fresh f early (CNF.mem_vars.mpr ⟨r,used,l.2,yes⟩)

private theorem no_group (f : Rows) (l : Lit) (early : l.1 < 2) :
    group (pieces (payload f)) l = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨old,hr,emitHit⟩ := List.mem_flatMap.mp (group_exact.mp used)
  have silent : Literal.eval (fun _ => !l.2) l = false := by
    obtain ⟨v,b⟩ := l
    cases b <;> rfl
  exact no_old_head hr l early (emit_eval emitHit silent).1

theorem image_packet_constant (f : Rows) :
    packet (gather (image f)) head = [[(1,true),(2,true)],[(0,true),(2,true)],[(0,false)],[(1,false)]] := by
  have noBase : base (image f) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    have len := ((image_linear f).1 r (List.mem_filter.mp used).1).1
    have thin := base_width _ r used
    omega
  have stars (l : Lit) (early : l.1 < 2) :
      read (cache (pieces (image f))) l = group (emit marker) l := by
    rw [read_exact]
    change group (emit marker ++ pieces (payload f)) l = group (emit marker) l
    have split : group (emit marker ++ pieces (payload f)) l =
        group (emit marker) l ++ group (pieces (payload f)) l := by
      simp only [group,List.filter_append,List.map_append]
    rw [split,no_group f l early,List.append_nil]
  simp only [packet,gather,noBase,stars head.1 (by decide),stars head.2 (by decide)]
  rfl

def deniedForm (f : Rows) : Rows := restrictFalse (restrictFalse (image f) head.1) head.2

def afterUnit (f : Rows) : Rows := (deniedForm f).restrict 2 true

theorem denied_form (f : Rows) : deniedForm f = [(2,true)] :: payload f := by
  have atX := CNF.restrict_eq_self_of_notMem_vars (b := false) (payload_fresh f (v := 0) (by decide))
  have atY := CNF.restrict_eq_self_of_notMem_vars (b := false) (payload_fresh f (v := 1) (by decide))
  change CNF.restrict (CNF.restrict ([marker] ++ payload f) 0 false) 1 false = _
  rw [TrailRestriction.restrict_append,atX,TrailRestriction.restrict_append,atY]
  rfl

theorem after_unit (f : Rows) : afterUnit f = (payload f).restrict 2 true := by
  rw [afterUnit,denied_form]
  change CNF.restrict ([[(2,true)]] ++ payload f) 2 true = _
  rw [TrailRestriction.restrict_append]
  rfl

theorem after_unit_sat_iff (f : Rows) : (afterUnit f).Satisfiable ↔ f ∈ ThreeSAT := by
  constructor
  · rintro ⟨a,model⟩
    rw [after_unit,CNF.eval_restrict] at model
    have phase := (payload_phase f true).mp ⟨Function.update a 2 true,Function.update_self ..,model⟩
    simpa using phase
  · intro sat
    obtain ⟨a,value,model⟩ := (payload_phase f true).mpr (.inr sat)
    exact ⟨a,by rwa [after_unit,CNF.eval_restrict_of_eq value]⟩

theorem after_unit_no_more_units (f : Rows) : ∀ r ∈ afterUnit f,2 ≤ r.length := by
  intro r hr
  rw [after_unit] at hr
  have kept : r ∈ (payload f).restrictList [(2,true)] := hr
  obtain ⟨source,hs,desc⟩ := restrict_view kept
  have names : ([(2,true)].map (Prod.fst : Lit → Nat)).toFinset = {2} := by decide
  have orig := ((payload_linear f).1 source hs).2
  have diff := Finset.card_sdiff_add_card_inter (support source) ({2} : Finset Nat)
  have bound : (support source ∩ ({2} : Finset Nat)).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have cnt := support_length_of_residual (payload_linear f) kept
  have remaining : support r = support source \ ({2} : Finset Nat) := by
    rw [desc,without_support,names]
  rw [remaining] at cnt
  omega

theorem after_unit_binary_sat (f : Rows) :
    TwoSAT.solve (base (afterUnit f)) = true := by
  rw [after_unit]
  exact LinearTwoPinMinimum.BinaryFrame.check_at_most_two (payload_linear f)
    (pins := [(2,true)]) (by decide)

theorem image_missed (f : Rows) :
    refuses (gather (image f)) head = false ∧ sweep (image f) = image f :=
  ⟨linear_refuses_false (image_linear f) (by decide),linear_sweep_fixed (image_linear f)⟩

#print axioms image_packet_constant
#print axioms denied_form
#print axioms after_unit_sat_iff
#print axioms after_unit_no_more_units
#print axioms after_unit_binary_sat
#print axioms image_missed

end CanonicalResidual.BinaryJoinedDeniedStars.GatedImage
