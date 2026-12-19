import ResidualAffinePhaseMaskGramAlternationGuarded
import ResidualAffinePhaseMaskGramAlternationImplicationCycle
import ResidualAffinePhaseMaskGramAlternationImplicationControls
import ResidualGuardCycle

/-! A shared guard can expose either an affine cycle or a contradiction.
The first gives a genuinely two-cell relation. The second combines to one. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Cycles

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PinSummary.ExteriorScope
open Implication.Cycle (ring edge)

set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

def tagged (f : CNF Nat) (v : Nat) (b : Bool) : CNF Nat := f.map ((v,b) :: ·)

theorem tagged_eval (f : CNF Nat) (v : Nat) (b : Bool) (a : Assignment) :
    (tagged f v b).eval a = true ↔ a v = b ∨ f.eval a = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [tagged,List.forall_mem_map,Clause.eval_cons,Bool.or_eq_true,Literal.eval_eq_true_iff]
  by_cases same : a v = b <;> simp [same]

theorem restrict_satisfied (f : CNF Nat) (v : Nat) (b : Bool) :
    (tagged f v b).restrict v b = [] := by
  unfold CNF.restrict
  have empty : (tagged f v b).filter (fun r => Decidable.decide ((v,b) ∉ r)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r mem
    obtain ⟨used,h⟩ := List.mem_filter.mp mem
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp used
    simp at h
  rw [empty]
  rfl

theorem restrict_active {f : CNF Nat} {v : Nat} (away : v ∉ f.vars) (b : Bool) :
    (tagged f v b).restrict v (!b) = f := by
  have avoids (c : Row) (used : c ∈ f) (s : Bool) : (v,s) ∉ c :=
    fun h => away (CNF.mem_vars.mpr ⟨c,used,s,h⟩)
  unfold CNF.restrict
  have keep : (tagged f v b).filter (fun r => Decidable.decide ((v,!b) ∉ r)) =
      tagged f v b := by
    apply List.filter_eq_self.mpr
    intro r used
    obtain ⟨c,h,rfl⟩ := List.mem_map.mp used
    have apart := avoids c h (!b)
    cases b <;> simp_all only [Bool.not_false,Bool.not_true,List.mem_cons,Prod.mk.injEq,
      Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,and_false,false_or,
      decide_eq_true_eq]
  rw [keep]
  simp only [tagged,List.map_map,Function.comp_def,Bool.not_not]
  calc
    _ = f.map id := by
      apply List.map_congr_left
      intro c used
      have keepAll : c.filter (fun l => Decidable.decide (l ≠ (v,b))) = c :=
        List.filter_eq_self.mpr fun l mem =>
          decide_eq_true_eq.mpr (fun eq => avoids c used b (eq ▸ mem))
      change ((v,b)::c).filter (fun l => Decidable.decide (l ≠ (v,b))) = c
      have skip : Decidable.decide ((v,b) ≠ (v,b)) = false := by simp
      rw [List.filter_cons,skip]
      exact keepAll
    _ = f := List.map_id _

theorem guard_present {f : CNF Nat} (nonempty : f ≠ []) (v : Nat) (b : Bool) :
    v ∈ (tagged f v b).distinctVars := by
  obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨(v,b)::r,List.mem_cons_self,b,List.mem_cons_self⟩)

theorem tagged_infer {f : CNF Nat} {v : Nat} (away : v ∉ f.vars) (notEmpty : f ≠ [])
    (learned : ∀ a : Assignment, (Implication.learn f).Holds a → f.eval a = true)
    (b : Bool) (F : Equations) : ∃ out, infer (F,tagged f v b) = some out := by
  have satisfies : ∃ G, phase (F,tagged f v b) v b = some G := by
    apply phase_of_implied
    intro a _
    change ((tagged f v b).restrict v b).eval a = true
    rw [restrict_satisfied]
    rfl
  have activates : ∃ G, phase (F,tagged f v b) v (!b) = some G := by
    apply phase_of_implied
    intro a holds
    have learnedBoard := ((holds_append ..).mp holds).1
    change (Implication.learn ((tagged f v b).restrict v (!b))).Holds a at learnedBoard
    change ((tagged f v b).restrict v (!b)).eval a = true
    rw [restrict_active away] at learnedBoard ⊢
    exact learned a learnedBoard
  apply infer_of_guard (q := (F,tagged f v b)) (guard_present notEmpty v b)
  · cases b
    · exact satisfies
    · exact activates
  · cases b
    · exact activates
    · exact satisfies

theorem coherent_ring_recovers {n : Nat} (positive : 0 < n) {f : CNF Nat}
    (order : f.Perm (ring n)) (b : Bool) (F : Equations) :
    ∃ ts, infer (F,tagged f n b) = some ts := by
  have away : n ∉ f.vars := by
    intro used
    obtain ⟨r,mem,s,entry⟩ := CNF.mem_vars.mp used
    exact (Nat.lt_irrefl n) (Implication.Cycle.ring_names.mp (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,order.mem_iff.mp mem,s,entry⟩)))
  have length := order.length_eq.trans (Implication.Cycle.ring_size n)
  have notEmpty : f ≠ [] := fun e => by simp [e] at length; omega
  exact tagged_infer away notEmpty (fun a => (Implication.Cycle.learned_ring_perm_exact positive order a).mp) b F

theorem coherent_ring_no_single_affine {n : Nat} (large : 2 ≤ n) :
    ¬ ∃ F : Equations, ∀ a : Assignment,
      F.Holds a ↔ (Implication.Controls.guarded n).eval a = true := by
  rintro ⟨F,law⟩
  let x : Assignment := fun _ => false
  let y : Assignment := fun i => i == n
  let z : Assignment := fun i => (i == n) || (i == 0)
  have value (a : Assignment) :
      (Implication.Controls.guarded n).eval a = true ↔ a n = true ∨ (ring n).eval a = true :=
    tagged_eval (ring n) n true a
  have hx := (law x).mpr ((value x).mpr (Or.inr (Implication.Cycle.ring_constant fun _ _ _ _ => rfl)))
  have hy := (law y).mpr ((value y).mpr (Or.inl (by simp [y])))
  have hz := (law z).mpr ((value z).mpr (Or.inl (by simp [z])))
  let m := Support.twist x y z
  have sat := (value m).mp ((law m).mp (Support.twist_holds hx hy hz))
  have guardBit : m n = false := by simp [m,Support.twist,x,y,z,Bool.add_eq_xor]
  have zeroBit : m 0 = true := by
    simp [m,Support.twist,x,y,z,Bool.add_eq_xor,show 0 ≠ n by omega]
  have oneBit : m 1 = false := by
    simp [m,Support.twist,x,y,z,Bool.add_eq_xor]
  have ringModel := sat.resolve_left (by simp [guardBit])
  have yes := (CNF.eval_eq_true_iff ..).mp ringModel (edge n 0)
    (Implication.Cycle.edge_mem (by omega))
  have bad := (Implication.Cycle.edge_eval n 0 m).mp yes zeroBit
  rw [Implication.Cycle.next_nowrap (by omega : 0+1 < n)] at bad
  simp [oneBit] at bad

theorem coherent_ring_requires_two {n : Nat} (large : 2 ≤ n) :
    ∃ ts, infer (([] : Equations),Implication.Controls.guarded n) = some ts ∧ ts.length = 2 := by
  obtain ⟨ts,hit⟩ := coherent_ring_recovers (by omega : 0 < n) (List.Perm.refl (ring n)) true []
  have size := infer_size hit
  have two : ¬ ts.length ≤ 1 := by
    intro one
    obtain ⟨F,rep⟩ := (infer_size_le_one_iff hit).mp one
    apply coherent_ring_no_single_affine large
    exact ⟨F,fun a => by
      simpa [AffineUnitPropagation.Holds,AffineSystem.Holds,Implication.Controls.guarded,tagged] using rep a⟩
  exact ⟨ts,hit,by omega⟩

private theorem odd_cycle_tagged (n : Nat) :
    GuardCycle.cycle n = tagged (GuardCycle.bare n) 0 false := by
  rw [GuardCycle.cycle,tagged,GuardCycle.bare,List.map_flatMap]
  rfl

theorem odd_cycle_combines {n : Nat} (large : 3 ≤ n) :
    ∃ ts, infer (([] : Equations),GuardCycle.cycle n) = some ts ∧ ts.length = 1 := by
  have away : 0 ∉ (GuardCycle.bare n).vars := by
    intro used
    obtain ⟨r,hr,s,atLit⟩ := CNF.mem_vars.mp used
    obtain ⟨u,w,p,q,rfl,un,wn,_⟩ := GuardCycle.bare_row large hr
    simp [Ne.symm un,Ne.symm wn] at atLit
  have notEmpty : GuardCycle.bare n ≠ [] := by
    intro h
    have length := GuardCycle.bare_length n
    simp [h] at length
    omega
  have width : ∀ r ∈ GuardCycle.bare n, r.length ≤ 2 := by
    intro r used
    obtain ⟨u,w,p,q,rfl,_,_,_⟩ := GuardCycle.bare_row large used
    simp
  have binaryEq : Implication.binary (GuardCycle.bare n) = GuardCycle.bare n :=
    List.filter_eq_self.mpr fun r used => decide_eq_true_eq.mpr (width r used)
  have conflict : (GuardImplicationTable.build (GuardCycle.bare n)).1 = true :=
    (GuardImplicationTable.conflict_exact width).mpr (GuardCycle.bare_unsat large)
  have learned : Implication.learn (GuardCycle.bare n) = ([⟨[],true⟩] : Equations) := by
    simp [Implication.learn,binaryEq,Implication.chart,conflict]
  have finish (a : Assignment) (fit : (Implication.learn (GuardCycle.bare n)).Holds a) :
      (GuardCycle.bare n).eval a = true := by
    simp [learned,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false] at fit
  obtain ⟨ts,hit⟩ := tagged_infer away notEmpty finish false ([] : Equations)
  rw [← odd_cycle_tagged] at hit
  have model (a : Assignment) : AffineSystem.Holds ([⟨[0],false⟩] : Equations) a ↔
      AffineUnitPropagation.Holds (([] : Equations),GuardCycle.cycle n) a := by
    simpa [AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false,AffineUnitPropagation.Holds]
      using (GuardCycle.full_summary large a).symm
  have upper := (infer_size_le_one_iff hit).mpr ⟨[⟨[0],false⟩],model⟩
  have lower : ts ≠ [] := by
    intro empty
    let a : Assignment := fun _ => false
    have yes := (GuardCycle.full_summary large a).mpr rfl
    have nonzero := (run_nonzero [] (GuardCycle.cycle n) a).mpr ⟨by simp [AffineSystem.Holds],yes⟩
    exact nonzero (by simpa [empty,value] using (infer_value hit a).symm)
  exact ⟨ts,hit,Nat.le_antisymm upper (List.length_pos_iff.mpr lower)⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Cycles
