import ResidualColourBalancedPortStackBound
import ResidualColourBalancedPortStackNative
import ResidualColourPortPhaseJoinBridge

namespace CanonicalResidual.ColourApexFold.BalancedPort

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev H := EncGraph
private abbrev D := EncVerdict
private abbrev S := EncState
private abbrev B := encBool

set_option maxHeartbeats 1200000

theorem root_poly : ComputableInPolyTime root H H :=
  PairQuotient.normalize_poly.comp CutFactor.prepare_poly

theorem state_bound_poly : PolyBounded (fun g : Graph => (H g).length)
    (fun g => stateBits (EncNames g.1).length (fuel (root g))) := by
  have n := (fst EncNames (encList EncPorts)).polyBounded_length
  have count := (fuel_poly.comp root_poly).polyBounded_length
  simp only [Function.comp_apply,encUnary_apply,List.length_replicate] at count
  have names := n.mul (((PolyBounded.const 2).mul n).add (.const 1))
  have ports := ((PolyBounded.const 3).mul n).add (.const 1)
  have edges := (n.mul n).mul (((PolyBounded.const 2).mul ports).add (.const 1))
  have graph := (((PolyBounded.const 2).mul names).add edges).add (.const 1)
  have region := (((PolyBounded.const 2).mul ports).add names).add (.const 1)
  have job := (((PolyBounded.const 2).mul graph).add region).add (.const 1)
  have frame := ((PolyBounded.const 2).mul job).add (.const 3)
  have head := (PolyBounded.const 2).mul (graph.add (.const 3))
  have stack := count.mul (((PolyBounded.const 2).mul frame).add (.const 1))
  exact (head.add stack).add (.const 1)

theorem execute_root_poly {base : Oracle} (cert : ComputableInPolyTime base H D) :
    ComputableInPolyTime (fun g => execute base (root g)) H S := by
  let init := ask_poly.comp (root_poly.prod (const (encOut := EncStack) []))
  let step := (tick_poly cert).comp (snd H S)
  let counter := fuel_poly.comp root_poly
  let invariant := fun (g : Graph) (i : Nat) (s : State) =>
    s = (tick base)^[i] (ask (root g) [])
  have advance : ∀ g i s, i < fuel (root g) → invariant g i s → invariant g (i+1) (tick base s) := by
    intro g i s _ h
    unfold invariant at h ⊢
    rw [h,Function.iterate_succ_apply']
  have size : ∀ g i s,i ≤ fuel (root g) → invariant g i s →
      (S s).length ≤ stateBits (EncNames g.1).length (fuel (root g)) := by
    intro g i s steps h
    unfold invariant at h
    subst s
    obtain ⟨safe,depth⟩ := iterate_state_bound base g i
    exact state_bits_le safe (depth.trans steps)
  exact (iterateWith_spec (step := fun _ s => tick base s) (id' (encIn := H)) counter init step
    invariant (fun _ => rfl) advance state_bound_poly size).1

def read (s : State) : Verdict := s.1.elim (fun _ => none) id

theorem read_poly : ComputableInPolyTime read S D :=
  (sumElim (const (encIn := H) (encOut := D) none) id').comp (fst EncCommand EncStack)

theorem visit_root_poly {base : Oracle} (cert : ComputableInPolyTime base H D) :
    ComputableInPolyTime (fun g => (visit base (root g)).1) H D := by
  exact (read_poly.comp (execute_root_poly cert)).of_enc_eq (fun g => by
    change D ((visit base (root g)).1) = D (read (execute base (root g)))
    rw [execute_agrees]
    rfl)

private theorem or_else_poly {A : Type} {enc : A ↪ List Bool} {f g : A → Verdict}
    (first : ComputableInPolyTime f enc D) (second : ComputableInPolyTime g enc D) :
    ComputableInPolyTime (fun x => (f x).orElse fun _ => g x) enc D :=
  (optionElimWithInput (body := fun (_ : A) value => some value) first second
    ((optionSome B).comp (snd enc B))).of_enc_eq (fun x => by cases f x <;> rfl)

theorem baseline_poly : ComputableInPolyTime baseline H D :=
  or_else_poly PortPhaseJoin.solve_graph_poly PortPhaseForce.solve_graph_poly

theorem evaluate_poly : ComputableInPolyTime evaluate H D := visit_root_poly baseline_poly

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF D :=
  or_else_poly (evaluate_poly.comp OrientationFeedback.compile_poly) (PortPhaseJoin.solve_cnf_poly cap)

end CanonicalResidual.ColourApexFold.BalancedPort
