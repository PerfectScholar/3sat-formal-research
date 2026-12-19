import ResidualUnitBankAdaptiveSharedGateRelaxationClosure
import ResidualUnitBankAdaptiveSharedGateBinaryRelaxationControls

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.Controls

open Cslib.Logic.PL
open BinaryTorsoPath.TwoCut (Bits Pins Query valueAt value_tabulate)
open TwoTerminal (bits_complete forbidden)
open BinaryRelaxation (Record Snapshot records grow reply core)

set_option maxHeartbeats 500000
set_option maxRecDepth 2400

def tail : CNF Nat :=
  [[(6,true),(0,false),(8,true)],[(7,true),(0,false),(8,false)],
   [(6,true),(1,false),(9,true)],[(7,true),(1,false),(9,false)]]

abbrev original := BinaryRelaxation.Controls.source
def source : CNF Nat := original ++ tail
def seedBase := (BinaryCells.snapshot source).1
def one := (BinaryRelaxation.snapshot source).1

private theorem seed_eq : seedBase = (BinaryCells.snapshot source).1 := rfl
private theorem one_eq : one = (BinaryRelaxation.snapshot source).1 := rfl
attribute [local irreducible] seedBase one

private def vals (xs : List Nat) (v : Nat) : Bool := xs.contains v

private theorem modelA : source.eval (vals [1,6]) = true := by decide +kernel
private theorem modelAW : source.eval (vals [0,4,6]) = true := by decide +kernel
private theorem modelAUV : source.eval (vals [0,2,3,6]) = true := by decide +kernel
private theorem modelB : source.eval (vals [1,7,9]) = true := by decide +kernel
private theorem modelBW : source.eval (vals [0,4,7,8]) = true := by decide +kernel

private theorem zero_extends {l h : Nat} (order : l < h) (not01 : (l,h) ≠ (0,1)) (not67 : (l,h) ≠ (6,7)) :
    ∃ a : Nat → Bool,source.eval a = true ∧ a l = false ∧ a h = false := by
  by_cases has6 : l = 6 ∨ h = 6
  · have l7 : l ≠ 7 := by omega
    have h7 : h ≠ 7 := by
      intro h7
      rcases has6 with lo | hi
      · exact not67 (Prod.ext lo h7)
      · omega
    by_cases has19 : l = 1 ∨ h = 1 ∨ l = 9 ∨ h = 9
    · have l0 : l ≠ 0 := by omega
      have h0 : h ≠ 0 := by omega
      have l4 : l ≠ 4 := by omega
      have h4 : h ≠ 4 := by omega
      have l8 : l ≠ 8 := by omega
      have h8 : h ≠ 8 := by omega
      exact ⟨vals [0,4,7,8],modelBW,by simp [vals,l0,l4,l7,l8],by simp [vals,h0,h4,h7,h8]⟩
    · have l1 : l ≠ 1 := by omega
      have h1 : h ≠ 1 := by omega
      have l9 : l ≠ 9 := by omega
      have h9 : h ≠ 9 := by omega
      exact ⟨vals [1,7,9],modelB,by simp [vals,l1,l7,l9],by simp [vals,h1,h7,h9]⟩
  · have l6 : l ≠ 6 := by omega
    have h6 : h ≠ 6 := by omega
    by_cases has1 : l = 1 ∨ h = 1
    · have l0 : l ≠ 0 := by
        intro l0
        rcases has1 with lo | hi
        · omega
        · exact not01 (Prod.ext l0 hi)
      have h0 : h ≠ 0 := by omega
      by_cases has4 : l = 4 ∨ h = 4
      · have l2 : l ≠ 2 := by omega
        have h2 : h ≠ 2 := by omega
        have l3 : l ≠ 3 := by omega
        have h3 : h ≠ 3 := by omega
        exact ⟨vals [0,2,3,6],modelAUV,by simp [vals,l0,l2,l3,l6],by simp [vals,h0,h2,h3,h6]⟩
      · have l4 : l ≠ 4 := by omega
        have h4 : h ≠ 4 := by omega
        exact ⟨vals [0,4,6],modelAW,by simp [vals,l0,l4,l6],by simp [vals,h0,h4,h6]⟩
    · have l1 : l ≠ 1 := by omega
      have h1 : h ≠ 1 := by omega
      exact ⟨vals [1,6],modelA,by simp [vals,l1,l6],by simp [vals,h1,h6]⟩

private theorem phantom_extends {l h : Nat} (order : l < h) (not67 : (l,h) ≠ (6,7)) :
    ∃ a : Nat → Bool,source.eval a = true ∧ a l = vals [1] l ∧ a h = vals [1] h := by
  by_cases has6 : l = 6 ∨ h = 6
  · have l7 : l ≠ 7 := by omega
    have h7 : h ≠ 7 := by
      intro h7
      rcases has6 with lo | hi
      · exact not67 (Prod.ext lo h7)
      · omega
    by_cases has9 : l = 9 ∨ h = 9
    · have lo : l = 6 ∧ h = 9 := by omega
      rcases lo with ⟨rfl,rfl⟩
      exact ⟨vals [0,4,7,8],modelBW,rfl,rfl⟩
    · have l9 : l ≠ 9 := by omega
      have h9 : h ≠ 9 := by omega
      exact ⟨vals [1,7,9],modelB,by simp [vals,l7,l9],by simp [vals,h7,h9]⟩
  · have l6 : l ≠ 6 := by omega
    have h6 : h ≠ 6 := by omega
    exact ⟨vals [1,6],modelA,by simp [vals,l6],by simp [vals,h6]⟩

private theorem unlearned01 : BinaryCells.denied (BinaryCells.seen (source,(0,1))) (false,false) = false := by
  decide +kernel

private theorem unlearned67 : BinaryCells.denied (BinaryCells.seen (source,(6,7))) (false,false) = false := by
  decide +kernel

private theorem seed_permits_zero {p : Pins} (listed : p ∈ CrossDenials.pairs source) :
    (BinaryCells.learned (BinaryCells.record source p)).eval (fun _ => false) = true := by
  apply (PairPart.emit_eval p _ _).mpr
  intro conflict
  by_cases eq01 : p = (0,1)
  · subst p
    have bad := (BinaryCells.fused_cell ..).mp conflict
    rw [unlearned01] at bad
    contradiction
  · by_cases eq67 : p = (6,7)
    · subst p
      have bad := (BinaryCells.fused_cell ..).mp conflict
      rw [unlearned67] at bad
      contradiction
    · obtain ⟨a,model,left,right⟩ := zero_extends (CrossDenials.pairs_spec listed).2.2
        (show (p.1,p.2) ≠ (0,1) from eq01) (show (p.1,p.2) ≠ (6,7) from eq67)
      have has := (PairPart.emit_eval p _ a).mp (BinaryCells.learned_entailed (p := p) model)
      rw [left,right] at has
      exact has conflict

private theorem no_short_rows : CrossDenials.smallRows source = [] := by decide +kernel

private theorem seed_zero : seedBase.eval (fun _ => false) = true := by
  rw [seed_eq]
  change CNF.eval (fun _ => false) (BinaryCells.background source (BinaryCells.records source)) = true
  rw [BinaryCells.background,no_short_rows,WidthThreeProjection.dedup_eval,List.nil_append]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨r,there,learnt⟩ := List.mem_flatMap.mp hc
  obtain ⟨p,listed,rfl⟩ := List.mem_map.mp there
  exact (CNF.eval_eq_true_iff ..).mp (seed_permits_zero listed) c learnt

private theorem core_append (f g : CNF Nat) (p : Pins) (b : Bits) :
    core (f ++ g,p) b = core (f,p) b ++ core (g,p) b := by
  simp [core,SharedDenials.restrictAt,TrailRestriction.restrict_append,CrossDenials.smallRows,List.filter_append]

private theorem initial_reply_open : reply (source ++ seedBase,(6,7)) (false,false) ≠ some false := by
  intro bad
  apply (BinaryRelaxation.reply_refutes ..).mp bad
  refine ⟨fun _ => false,?_⟩
  rw [core_append,CNF.eval_append,Bool.and_eq_true]
  refine ⟨by decide +kernel,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c hc
  have all : (SharedDenials.restrictAt (seedBase,(6,7)) (false,false)).eval (fun _ => false) = true := by
    rw [SharedDenials.restrictAt,CNF.eval_restrict,CNF.eval_restrict,Function.update_eq_self,Function.update_eq_self]
    exact seed_zero
  exact (CNF.eval_eq_true_iff ..).mp all c (List.mem_filter.mp hc).1

private theorem previous_permits_phantom {p : Pins} (listed : p ∈ CrossDenials.pairs source) :
    (BinaryCells.learned (BinaryCells.record source p)).eval (vals [1]) = true := by
  by_cases target : p = (6,7)
  · subst p
    apply (PairPart.emit_eval (6,7) _ _).mpr
    intro conflict
    have bad : BinaryCells.denied (BinaryCells.seen (source,(6,7))) (false,false) = true :=
      (BinaryCells.fused_cell ..).mp conflict
    rw [unlearned67] at bad
    contradiction
  · obtain ⟨a,model,left,right⟩ := phantom_extends (CrossDenials.pairs_spec listed).2.2
      (show (p.1,p.2) ≠ (6,7) from target)
    have permitted := (PairPart.emit_eval p _ a).mp (BinaryCells.learned_entailed (p := p) model)
    rw [left,right] at permitted
    exact (PairPart.emit_eval p _ _).mpr permitted

private theorem initial_permits_phantom {p : Pins} (listed : p ∈ CrossDenials.pairs source) :
    (BinaryRelaxation.learned (source ++ seedBase,p)).eval (vals [1]) = true := by
  by_cases target : p = (6,7)
  · subst p
    apply (PairPart.emit_eval (6,7) _ _).mpr
    rw [value_tabulate]
    exact initial_reply_open
  · obtain ⟨a,model,left,right⟩ := phantom_extends (CrossDenials.pairs_spec listed).2.2
      (show (p.1,p.2) ≠ (6,7) from target)
    have joint : (source ++ seedBase).eval a = true := by
      rw [seed_eq,CNF.eval_append,Bool.and_eq_true]
      exact ⟨model,BinaryCells.background_entails model⟩
    have permitted := (PairPart.emit_eval p _ a).mp (BinaryRelaxation.learned_sound (q := (source ++ seedBase,p)) joint)
    rw [left,right] at permitted
    exact (PairPart.emit_eval p _ _).mpr permitted

private theorem eval_grow {f : CNF Nat} {s : Snapshot} {a : Nat → Bool} (original : s.1.eval a = true)
    (new : ∀ r ∈ s.2,(BinaryRelaxation.learned (f ++ s.1,r.1)).eval a = true) :
    (grow f s).1.eval a = true := by
  change CNF.eval a (s.1 ++ BinaryRelaxation.additions f s).dedup = true
  rw [WidthThreeProjection.dedup_eval,CNF.eval_append,Bool.and_eq_true]
  refine ⟨original,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c hc
  obtain ⟨r,there,learnt⟩ := List.mem_flatMap.mp hc
  exact (CNF.eval_eq_true_iff ..).mp (new r there) c learnt

private theorem one_phantom : one.eval (vals [1]) = true := by
  have old : seedBase.eval (vals [1]) = true := by
    rw [seed_eq]
    change CNF.eval (vals [1]) (BinaryCells.background source (BinaryCells.records source)) = true
    rw [BinaryCells.background,no_short_rows,WidthThreeProjection.dedup_eval,List.nil_append]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨r,there,learnt⟩ := List.mem_flatMap.mp hc
    obtain ⟨p,listed,rfl⟩ := List.mem_map.mp there
    exact (CNF.eval_eq_true_iff ..).mp (previous_permits_phantom listed) c learnt
  rw [one_eq,BinaryRelaxation.snapshot]
  apply eval_grow (f := source) (s := BinaryCells.snapshot source)
  · rw [← seed_eq]
    exact old
  · intro r there
    obtain ⟨p,listed,rfl⟩ := List.mem_map.mp there
    rw [← seed_eq]
    exact initial_permits_phantom listed

theorem first_keeps_target : valueAt (false,false) (CrossDenials.mask (one,(6,7))) ≠ some false := by
  have small : ∀ c ∈ one,c.length ≤ 2 := by rw [one_eq]; exact BinaryRelaxation.background_width source
  exact (BinaryRelaxation.mask_admits small (false,false)).mpr ⟨vals [1],one_phantom,rfl,rfl⟩

private def eqRows : CNF Nat := [[(2,false),(3,true)],[(2,true),(3,false)]]

private theorem eqInSeed : eqRows ⊆ seedBase := by
  have appears : (2,3) ∈ CrossDenials.pairs source := by decide +kernel
  have entry (b : Bits) (bad : BinaryCells.denied (BinaryCells.seen (source,(2,3))) b = true) :
      forbidden (2,3) b ∈ seedBase := by
    have yes := (BinaryCells.fused_cell ..).mpr bad
    rw [seed_eq]
    exact List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨BinaryCells.record source (2,3),List.mem_map_of_mem appears,
        List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete _ _,beq_iff_eq.mpr yes⟩)⟩))
  intro c hc
  change c ∈ [[(2,false),(3,true)],[(2,true),(3,false)]] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact entry (true,false) (by decide +kernel)
  · exact entry (false,true) (by decide +kernel)

private theorem learned_in_grow (f : CNF Nat) (s : Snapshot) {r : Record} (listed : r ∈ s.2) (b : Bits)
    (no : reply (f ++ s.1,r.1) b = some false) : forbidden r.1 b ∈ (grow f s).1 :=
  List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,listed,
    List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete _ _,beq_iff_eq.mpr
      ((value_tabulate _ _).trans no)⟩)⟩))

theorem first_learns_relay : ([(0,true),(1,true)] : Clause Nat) ∈ one := by
  have cut : (0,1) ∈ CrossDenials.pairs source := by decide +kernel
  have listed : BinaryCells.record source (0,1) ∈ (BinaryCells.snapshot source).2 := List.mem_map_of_mem cut
  have rejectSmall : reply (original ++ eqRows,(0,1)) (false,false) = some false := by decide +kernel
  have included : original ++ eqRows ⊆ source ++ seedBase := by
    intro c hc
    exact (List.mem_append.mp hc).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
      (fun h => List.mem_append_right _ (eqInSeed h))
  have learnt := BinaryRelaxation.reply_monotone included (0,1) (false,false) rejectSmall
  rw [one_eq]
  exact learned_in_grow source (BinaryCells.snapshot source) listed (false,false) (seed_eq ▸ learnt)

theorem second_learns_target : ([(6,true),(7,true)] : Clause Nat) ∈
    (grow source (one,BinaryCells.records source)).1 := by
  have cut : (6,7) ∈ CrossDenials.pairs source := by decide +kernel
  have listed : BinaryCells.record source (6,7) ∈ BinaryCells.records source := List.mem_map_of_mem cut
  have rejectSmall : reply ([(0,true),(1,true)] :: tail,(6,7)) (false,false) = some false := by decide +kernel
  have included : [(0,true),(1,true)] :: tail ⊆ source ++ one := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | rest
    · exact List.mem_append_right _ first_learns_relay
    · exact List.mem_append_left _ (List.mem_append_right _ rest)
  have learnt := BinaryRelaxation.reply_monotone included (6,7) (false,false) rejectSmall
  exact learned_in_grow source (one,BinaryCells.records source) listed (false,false) learnt

private theorem remembers_second (f : CNF Nat) (s : Snapshot) (enough : 2 ≤ fuel s) {c : Clause Nat}
    (afterGrow : c ∈ (grow f (grow f s)).1) : c ∈ (close f s).1 := by
  have afterTwo : c ∈ ((expand f)^[2] s).1 := by
    apply (expand_grow_rows f (expand f s) c).mpr
    exact grow_monotone f (s := grow f s) (t := expand f s) rfl
      (fun d h => (expand_grow_rows f s d).mpr h) afterGrow
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le enough
  rw [close,eq,Nat.add_comm 2,Function.iterate_add_apply]
  exact rounds_extensive f ((expand f)^[2] s) k afterTwo

theorem closure_learns_target : ([(6,true),(7,true)] : Clause Nat) ∈ (snapshot source).1 := by
  have cut : (6,7) ∈ CrossDenials.pairs source := by decide +kernel
  have listed : BinaryCells.record source (6,7) ∈ (BinaryCells.snapshot source).2 := List.mem_map_of_mem cut
  have pos : 0 < (BinaryCells.snapshot source).2.length := List.length_pos_of_mem listed
  have enough : 2 ≤ fuel (BinaryCells.snapshot source) := by unfold fuel; omega
  have firstState : grow source (BinaryCells.snapshot source) = (one,BinaryCells.records source) :=
    Prod.ext one_eq.symm rfl
  unfold snapshot
  apply remembers_second source (BinaryCells.snapshot source) enough
  rw [firstState]
  exact second_learns_target

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.Controls
