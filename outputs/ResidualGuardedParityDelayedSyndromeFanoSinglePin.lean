import ResidualGuardedParityDelayedSyndromeConditionalFano
import ResidualGuardedParityDelayedSyndromeFanoDirectionalScan
import ResidualGuardedParityDelayedSyndromePairedFano

/-! The three-factor Fano obstruction at one pinned value. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open AffineCoordinateSpan (setBit)
open CanonicalResidual.NAE (fano)
open Cslib.Logic.PL
open MaskedCycle (splice_guard splice_clusters splice_original splice_mix)

private theorem three_cover {todo : CNF Nat} (sub : todo ⊆ fano) (few : todo.length ≤ 3) :
    ∃ i j k : Fin 15, ∀ c ∈ todo, c = row i ∨ c = row j ∨ c = row k := by
  obtain ⟨z,_⟩ := row_index (List.mem_append_right _ List.mem_cons_self)
  cases todo with
  | nil => exact ⟨z,z,z,by simp⟩
  | cons c tail =>
    obtain ⟨i,rfl⟩ := row_index (List.mem_append_left _ (sub List.mem_cons_self))
    cases tail with
    | nil => exact ⟨i,z,z,by simp⟩
    | cons d rest =>
      obtain ⟨j,rfl⟩ := row_index (List.mem_append_left _
        (sub (List.mem_cons_of_mem _ List.mem_cons_self)))
      cases rest with
      | nil => exact ⟨i,j,z,by simp⟩
      | cons e extra =>
        have empty : extra = [] := List.length_eq_zero_iff.mp
          (by simp only [List.length_cons] at few; omega)
        subst extra
        obtain ⟨k,rfl⟩ := row_index (List.mem_append_left _
          (sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        exact ⟨i,j,k,by simp⟩

private theorem spans_three {todo : CNF Nat} (sub : todo ⊆ fano) (few : todo.length ≤ 3)
    (p : Fin 8) (target : Assignment) {P : Assignment → Prop}
    (closed : ∀ a b c : Assignment, P a → P b → P c → P (fun v => a v + b v + c v))
    (localModel : ∀ a, todo.eval a = true → a p = target p → P a) : P target := by
  obtain ⟨i,j,k,cover⟩ := three_cover sub few
  have direction (u : Fin 8) (different : p ≠ u) :
      ∃ a : Assignment, (∀ v, 8 ≤ v → a v = target v) ∧ a p = target p ∧
        ∀ b : Bool, P (setBit a u b) := by
    obtain ⟨w,pinBit,models⟩ := direction_for_three p u different (target p) i j k
    have separate : p.val ≠ u.val := fun eq => different (Fin.ext eq)
    refine ⟨scatter w target,fun v out => by simp [scatter,show ¬ v < 8 by omega],
      by simp [scatter,p.isLt,pinBit],?_⟩
    intro b
    obtain ⟨first,second,third⟩ := models b
    apply localModel
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      have rowModel : c.eval (setBit (bits w) u b) = true := by
        rcases cover c hc with same | same | same
        · exact same ▸ first
        · exact same ▸ second
        · exact same ▸ third
      obtain ⟨l,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp rowModel
      have inside := row_bounded c (List.mem_append_left _ (sub hc)) l seen
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,by simpa [setBit,scatter,inside] using yes⟩
    · simp [setBit,scatter,p.isLt,pinBit,separate]
  let alternate : Fin 8 := ⟨(p.val + 1) % 8, by omega⟩
  have distinct : p ≠ alternate := by
    intro same
    have value := congrArg Fin.val same
    have lt := p.isLt
    dsimp [alternate] at value
    omega
  obtain ⟨origin,outside,pinBit,model⟩ := direction alternate distinct
  let names := (List.range 8).filter (fun v => v != p.val)
  apply AffineCoordinateSpan.reaches closed names (setBit origin alternate false) target (model false)
  · intro v absent
    by_cases pinned : v = p.val
    · subst v
      have separate : p.val ≠ alternate.val := fun eq => distinct (Fin.ext eq)
      simpa [setBit,separate] using pinBit
    · have out : ¬ v < 8 := fun inside => absent (by simp [names,pinned,inside])
      have separate : v ≠ alternate.val := fun eq => out (eq ▸ alternate.isLt)
      exact (ite_eq_right separate).trans (outside v (by omega))
  · intro v used
    have member : v < 8 ∧ v ≠ p.val := by simpa [names] using used
    let u : Fin 8 := ⟨v,member.1⟩
    have different : p ≠ u := fun eq => member.2 (congrArg Fin.val eq.symm)
    obtain ⟨a,_,_,model⟩ := direction u different
    exact ⟨a,model false,model true⟩

theorem three_affine_under_pin {cs : Body} (sub : cs ⊆ (encode fano).2) (few : cs.length ≤ 3)
    (v : Nat) (b : Bool) (e : Eqn)
    (learn : ∀ a : Assignment, AffineSystem.Holds (pin (v,b)::(encode fano).1) a →
      Holds cs a → e.Holds a) (wanted : Assignment)
    (legal : AffineSystem.Holds (pin (v,b)::(encode fano).1) wanted) : e.Holds wanted := by
  have original : (encode fano).1.Holds wanted := fun r hr => legal r (List.mem_cons_of_mem _ hr)
  obtain ⟨todo,inFano,cap,model⟩ := cluster_subformula fano cs sub
  obtain ⟨p,valid⟩ := condition_coordinate wanted original v
  let P : Assignment → Prop := fun a => AffineSystem.Holds [e] (MaskedCycle.splice fano wanted a)
  have closed (a b c : Assignment) (A : P a) (B : P b) (C : P c) :
      P (fun x => a x + b x + c x) := by
    have both := AffineWidthTwo.mix3 A B C
    change AffineSystem.Holds [e] (MaskedCycle.mix (MaskedCycle.splice fano wanted a)
      (MaskedCycle.splice fano wanted b) (MaskedCycle.splice fano wanted c)) at both
    rwa [splice_mix] at both
  have localModel (a : Assignment) (sat : todo.eval a = true) (agrees : a p = (wanted ∘ master) p) :
      P a := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    have pinBit : (pin (v,b)).Holds (MaskedCycle.splice fano wanted a) := by
      apply (AffineClauseVolume.pin_holds ..).mpr
      exact (valid a agrees).trans ((AffineClauseVolume.pin_holds ..).mp (legal _ List.mem_cons_self))
    have shared := splice_guard fano wanted a
    exact learn _ (by simpa only [AffineSystem.Holds,List.forall_mem_cons] using And.intro pinBit shared)
      (splice_clusters fano wanted a sub (model a sat))
  have result := spans_three inFano (cap.trans few) p (wanted ∘ master) closed localModel
  have single : AffineSystem.Holds [e] wanted := by
    simpa only [P,splice_original fano wanted original] using result
  exact single _ List.mem_cons_self

private theorem no_denial_three (v : Nat) (b : Bool) :
    Conditional.denies 3 (encode fano).1 (encode fano).2 (pin (v,b)) = false := by
  let p := encode fano
  let H : Equations := pin (v,b)::p.1
  let w := lift (fun _ => b)
  have fixed (a : Assignment) : (Learning.guard 3 H p.2).Holds a ↔ H.Holds a :=
    Conditional.redundant_guard 3 H p.2
      (fun cs len sub e h a ha => three_affine_under_pin sub (by omega) v b e h a ha) a
  have base : H.Holds w := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact (AffineClauseVolume.pin_holds ..).mpr (by simp [w,lift])
    · exact lift_guard fano (fun _ => b) r old
  exact Bool.eq_false_iff.mpr (fun h => (Conditional.denies_exact ..).mp h ⟨w,(fixed w).mpr base⟩)

theorem fano_single_pin_three_none : Conditional.probe 3 (encode fano).1 (encode fano).2 = none := by
  have empty : ((Conditional.phases (encode fano).1 (encode fano).2).filter
      (Conditional.denies 3 (encode fano).1 (encode fano).2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨v,b,rfl⟩ := Conditional.phase_unary he
    exact fun applies => Bool.false_ne_true ((no_denial_three v b).symm.trans applies)
  have same : Conditional.guard 3 (encode fano).1 (encode fano).2 = (encode fano).1 := by
    unfold Conditional.guard Conditional.deductions
    rw [empty]
    exact List.append_nil _
  rw [Conditional.probe,same]
  exact fano_target_none _ (fun _ => Iff.rfl)

theorem fano_pin_separation_at_three :
    Conditional.probe 3 (encode fano).1 (encode fano).2 = none ∧
      Paired.probe 3 (encode fano).1 (encode fano).2 = some false :=
  ⟨fano_single_pin_three_none, FanoPaired.fano_pair_rejects⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional.three_affine_under_pin
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional.fano_pin_separation_at_three
