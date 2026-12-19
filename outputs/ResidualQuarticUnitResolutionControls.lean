import ResidualQuarticUnitResolutionFeedback
import ResidualQuarticUnitSimulationControls
import CslibFrontier.Logics.Propositional.Resolution.PigeonholeSpace

namespace CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls

open Cslib.Logic.PL
open CanonicalResidual.NAE (fano)

set_option maxHeartbeats 440000

private theorem width_of_relabel {V W : Type*} [DecidableEq V] [DecidableEq W] {enc : V → W}
    (injective : Function.Injective enc) (r : Clause V) : (r.relabel enc).width = r.width := by
  let signed : Literal V ↪ Literal W := ⟨Prod.map enc id,by
    intro x y eq
    have first : enc x.1 = enc y.1 := congrArg (fun l : Literal W => l.1) eq
    have second : x.2 = y.2 := congrArg (fun l : Literal W => l.2) eq
    exact Prod.ext (injective first) second⟩
  have transport : (r.relabel enc).toFinset = r.toFinset.map signed := by
    ext l
    simp only [List.mem_toFinset,Clause.relabel,List.mem_map,Finset.mem_map]
    rfl
  simp only [Clause.width,transport,Finset.card_map]

private theorem lift_bounded {V W : Type*} [DecidableEq V] [DecidableEq W] {enc : V → W}
    (injective : Function.Injective enc) {w : Nat} {f : CNF V} {q : Clause W}
    (proof : UnitCutWidth.Bounded w (f.relabel enc) q) : ∃ r, UnitCutWidth.Bounded w f r ∧ r.relabel enc = q := by
  induction proof with
  | input used small =>
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    exact ⟨c,.input hc ((width_of_relabel injective c).symm.trans_le small),rfl⟩
  | @resolve c d v _ _ pos neg small ih₁ ih₂ =>
    obtain ⟨left,hl,rfl⟩ := ih₁
    obtain ⟨right,hr,rfl⟩ := ih₂
    obtain ⟨⟨u,b⟩,hu,forward⟩ := List.mem_map.mp pos
    obtain ⟨⟨t,a⟩,ht,reverse⟩ := List.mem_map.mp neg
    simp only [Prod.map,id,Prod.mk.injEq] at forward reverse
    obtain ⟨rfl,rfl⟩ := forward
    obtain ⟨same,rfl⟩ := reverse
    have eqName : t = u := injective same
    subst t
    have mapped : (left.resolvent right u).relabel enc =
        (left.relabel enc).resolvent (right.relabel enc) (enc u) :=
      Clause.relabel_resolvent injective _ _ _
    have width : (left.resolvent right u).width ≤ w := by
      rw [← width_of_relabel injective,mapped]
      exact small
    exact ⟨_,.resolve u hl hr hu ht width,mapped⟩

private theorem line_bounded {V : Type*} [DecidableEq V] {w : Nat} {f : CNF V} {ls : List (Clause V)}
    (proof : f.IsProof ls) (small : ∀ r ∈ ls,r.width ≤ w) : ∀ r ∈ ls,UnitCutWidth.Bounded w f r := by
  induction proof with
  | nil => intro r hr; exact (List.not_mem_nil hr).elim
  | mem _ used ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact .input used (small r List.mem_cons_self)
    · exact ih (fun c hc => small c (List.mem_cons_of_mem _ hc)) r old
  | resolvent v _ hp hn pos neg ih =>
    have old := ih (fun c hc => small c (List.mem_cons_of_mem _ hc))
    intro r hr
    rcases List.mem_cons.mp hr with rfl | existing
    · exact .resolve v (old _ hp) (old _ hn) pos neg (small _ List.mem_cons_self)
    · exact old r existing

theorem refutable_of_relabel {V W : Type*} [DecidableEq V] [DecidableEq W] {enc : V → W}
    (injective : Function.Injective enc) {f : CNF V} {w : Nat}
    (proof : (f.relabel enc).RefutableInWidth w) : f.RefutableInWidth w := by
  obtain ⟨lines,valid,ends,small⟩ := proof
  obtain ⟨r,derivation,equal⟩ := lift_bounded injective (line_bounded valid small [] ends)
  have nil : r = [] := List.map_eq_nil_iff.mp equal
  exact UnitCutWidth.Bounded.isProof (nil ▸ derivation)

theorem width_four_of_relabel {V W : Type*} [DecidableEq V] [DecidableEq W] {enc : V → W}
    (injective : Function.Injective enc) {f : CNF V}
    (proof : (f.relabel enc).RefutableInWidth 4) : f.RefutableInWidth 4 :=
  refutable_of_relabel injective proof

def pigeonhole (m n : Nat) : CNF Nat := (CNF.pigeonholeExt m n).relabel Encodable.encode

theorem pigeonhole_width (m n : Nat) : ∀ r ∈ pigeonhole m n,r.length ≤ 3 := by
  intro r hr
  obtain ⟨source,used,rfl⟩ := List.mem_map.mp hr
  exact (List.length_map _).trans_le (CNF.length_le_three_of_mem_pigeonholeExt used)

theorem pigeonhole_unsat {m n : Nat} (crowded : n < m) : ¬ (pigeonhole m n).Satisfiable := by
  intro sat
  exact (Nat.not_le.mpr crowded) (CNF.satisfiable_pigeonholeExt_iff.mp
    ((CNF.satisfiable_relabel Encodable.encode_injective _).mp sat))

theorem pigeonhole_width_barrier {m n : Nat} (wide : 4 < n) :
    ¬ (pigeonhole m n).RefutableInWidth 4 := by
  intro proof
  have earlier : (CNF.pigeonholeExt m n).RefutableInWidth 4 := width_four_of_relabel Encodable.encode_injective proof
  exact (Nat.not_le.mpr wide) (CNF.le_of_refutableInWidth_pigeonholeExt earlier)

theorem pigeonhole_feedback_barrier {m n : Nat} (wide : 4 < n) (k : Nat) :
    unitReject (rounds (pigeonhole m n) k) = false :=
  no_round_reject (pigeonhole_width m n) (pigeonhole_width_barrier wide) k

theorem six_pigeons_five_holes :
    ¬ (pigeonhole 6 5).Satisfiable ∧ ∀ k,unitReject (rounds (pigeonhole 6 5) k) = false :=
  ⟨pigeonhole_unsat (by decide),pigeonhole_feedback_barrier (by decide)⟩

theorem fano_width_is_sharp : unitReject fano = true ∧ ¬ fano.RefutableInWidth 3 := by
  exact ⟨unitReject_dominates LiteralSelector.NAEGuardQuotient.Closure.Resolution.Controls.fano_width
      BinaryReturn.Controls.fano_rejected,
    LiteralSelector.NAEGuardQuotient.Closure.Resolution.Controls.fano_not_width_three⟩

end CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls
