import ModThreeResidueHullInterface
import CslibFrontier.Logics.Propositional.CNF.ExactOne.Gadgets

/-! A constant-size positive exterior realizing an unrestricted two-input
Boolean product, with the designated output separated from the input names. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Interface

open Cslib.Logic.PL Cslib.Complexity
open CNF.ExactOneGadget (One forceFalseClauses evalOne_forceFalseClauses_iff evalOne_triple_iff)

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def productCore : CNF (Fin 12) :=
  [[(0,true),(7,true),(3,true)],
   [(1,true),(8,true),(3,true)],
   [(2,true),(7,true),(9,true)],
   [(2,true),(8,true),(10,true)],
   [(9,true),(10,true),(11,true)]]

private def productTemplate : CNF (Fin 12) :=
  forceFalseClauses 3 4 5 6 ++ productCore

private theorem core_scalar : ∀ x y nx ny o s t v : Bool,
    One x nx false → One y ny false → One o nx s → One o ny t → One s t v →
      o = (x && y) := by
  decide +kernel

private theorem template_reads (a : Fin 12 → Bool) (model : productTemplate.evalOne a = true) :
    a 2 = (a 0 && a 1) := by
  unfold productTemplate at model
  rw [CNF.evalOne_append,Bool.and_eq_true] at model
  have fixed := (evalOne_forceFalseClauses_iff a 3 4 5 6).mp model.1
  have core : One (a 0) (a 7) false ∧ One (a 1) (a 8) false ∧
      One (a 2) (a 7) (a 9) ∧ One (a 2) (a 8) (a 10) ∧ One (a 9) (a 10) (a 11) := by
    simpa only [productCore,CNF.evalOne_cons,CNF.evalOne, List.all_cons,List.all_nil,
      Bool.and_eq_true,evalOne_triple_iff,Literal.eval_mk,beq_true,fixed.1,and_true] using model.2
  exact core_scalar _ _ _ _ _ _ _ _ core.1 core.2.1 core.2.2.1 core.2.2.2.1 core.2.2.2.2

private def productValues (p q : Bool) : Fin 12 → Bool :=
  ![p,q,p && q,false,false,true,false,!p,!q,p && !q,!p && q,!(p ^^ q)]

private theorem template_total :
    ∀ p q : Bool,productTemplate.evalOne (productValues p q) = true := by
  decide +kernel

private def routes (u v start : Nat) (i : Fin 12) : Nat :=
  if i.val = 0 then u else if i.val = 1 then v else start + (i.val - 2)

private theorem routes_inj {u v start : Nat} (hu : u < start) (hv : v < start) (ne : u ≠ v) :
    Function.Injective (routes u v start) := by
  intro i j h
  apply Fin.ext
  by_cases x : i.val = 0 <;> by_cases y : i.val = 1 <;>
    by_cases s : j.val = 0 <;> by_cases t : j.val = 1 <;>
    simp [routes,x,y,s,t] at h <;> omega

def productPacket (u v start : Nat) : CNF Nat :=
  productTemplate.relabel (routes u v start)

theorem product_packet_reads (u v start : Nat) : ReadsProduct (productPacket u v start) u v start := by
  intro a sat
  rw [productPacket,CNF.evalOne_relabel] at sat
  exact template_reads (a ∘ routes u v start) sat

theorem product_packet_witness {u v start : Nat} (hu : u < start) (hv : v < start) (ne : u ≠ v)
    (x y : Bool) :
    ∃ a : Nat → Bool,(productPacket u v start).evalOne a = true ∧ a u = x ∧ a v = y := by
  classical
  let f := routes u v start
  let witness := Function.extend f (productValues x y) (fun _ => false)
  have comp : witness ∘ f = productValues x y := Function.extend_comp (routes_inj hu hv ne) ..
  refine ⟨witness,?_,congrFun comp (0 : Fin 12),congrFun comp (1 : Fin 12)⟩
  rw [productPacket,CNF.evalOne_relabel,show witness ∘ routes u v start = productValues x y from comp]
  exact template_total x y

theorem product_packet_vars {u v start i : Nat} (used : i ∈ (productPacket u v start).vars) :
    i = u ∨ i = v ∨ start ≤ i := by
  rw [productPacket,CNF.vars_relabel] at used
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
  unfold routes
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by omega))

theorem product_packet_inputs_live (u v start : Nat) :
    u ∈ (productPacket u v start).vars ∧ v ∈ (productPacket u v start).vars := by
  rw [productPacket,CNF.vars_relabel]
  exact ⟨List.mem_map.mpr ⟨(0 : Fin 12),by decide +kernel,rfl⟩,
    List.mem_map.mpr ⟨(1 : Fin 12),by decide +kernel,rfl⟩⟩

theorem product_packet_output_live (u v start : Nat) : start ∈ (productPacket u v start).vars := by
  rw [productPacket,CNF.vars_relabel]
  exact List.mem_map.mpr ⟨(2 : Fin 12),by decide +kernel,rfl⟩

theorem product_packet_preserves (f : CNF Nat) {u v start : Nat}
    (hu : u < start) (hv : v < start) (ne : u ≠ v) (scope : ∀ i ∈ f.vars,i < start)
    {a : Nat → Bool} (ma : f.evalOne a = true) :
    ∃ b : Nat → Bool,(f ++ productPacket u v start).evalOne b = true ∧ ∀ i ∈ f.vars,b i = a i := by
  obtain ⟨b,mb,bu,bv⟩ := product_packet_witness hu hv ne (a u) (a v)
  have agree (i : Nat) (left : i ∈ f.vars) (right : i ∈ (productPacket u v start).vars) :
      a i = b i := by
    rcases product_packet_vars right with rfl | rfl | high
    · exact bu.symm
    · exact bv.symm
    · exact False.elim ((Nat.not_le_of_gt (scope i left)) high)
  exact ⟨stitch f a b,stitch_model ma mb agree,stitch_left f a b⟩

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Interface
