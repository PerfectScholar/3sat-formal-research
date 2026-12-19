import ResidualConditionalHornGroupedAffineQuotient

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 65000
set_option maxHeartbeats 34000000

/- Each lane has five candidate equalities gated by one selector.
   The two gates are forced by opposite values of the same switch. -/
def raw : Rows := [
  [(0,true),(5,true),(20,true)],
  [(0,false),(5,false),(20,true)],
  [(0,false),(5,true),(20,false)],
  [(0,true),(5,false),(20,false)],
  [(0,true),(5,true),(1,true)],
  [(0,false),(5,false),(1,false)],
  [(1,true),(6,true),(20,true)],
  [(1,false),(6,false),(20,true)],
  [(1,false),(6,true),(20,false)],
  [(1,true),(6,false),(20,false)],
  [(1,true),(6,true),(2,true)],
  [(1,false),(6,false),(2,false)],
  [(2,true),(7,true),(20,true)],
  [(2,false),(7,false),(20,true)],
  [(2,false),(7,true),(20,false)],
  [(2,true),(7,false),(20,false)],
  [(2,true),(7,true),(3,true)],
  [(2,false),(7,false),(3,false)],
  [(3,true),(8,true),(20,true)],
  [(3,false),(8,false),(20,true)],
  [(3,false),(8,true),(20,false)],
  [(3,true),(8,false),(20,false)],
  [(3,true),(8,true),(4,true)],
  [(3,false),(8,false),(4,false)],
  [(4,true),(9,true),(20,true)],
  [(4,false),(9,false),(20,true)],
  [(4,false),(9,true),(20,false)],
  [(4,true),(9,false),(20,false)],
  [(4,true),(9,true),(0,true)],
  [(4,false),(9,false),(0,false)],
  [(10,true),(15,true),(21,true)],
  [(10,false),(15,false),(21,true)],
  [(10,false),(15,true),(21,false)],
  [(10,true),(15,false),(21,false)],
  [(10,true),(15,true),(11,true)],
  [(10,false),(15,false),(11,false)],
  [(11,true),(16,true),(21,true)],
  [(11,false),(16,false),(21,true)],
  [(11,false),(16,true),(21,false)],
  [(11,true),(16,false),(21,false)],
  [(11,true),(16,true),(12,true)],
  [(11,false),(16,false),(12,false)],
  [(12,true),(17,true),(21,true)],
  [(12,false),(17,false),(21,true)],
  [(12,false),(17,true),(21,false)],
  [(12,true),(17,false),(21,false)],
  [(12,true),(17,true),(13,true)],
  [(12,false),(17,false),(13,false)],
  [(13,true),(18,true),(21,true)],
  [(13,false),(18,false),(21,true)],
  [(13,false),(18,true),(21,false)],
  [(13,true),(18,false),(21,false)],
  [(13,true),(18,true),(14,true)],
  [(13,false),(18,false),(14,false)],
  [(14,true),(19,true),(21,true)],
  [(14,false),(19,false),(21,true)],
  [(14,false),(19,true),(21,false)],
  [(14,true),(19,false),(21,false)],
  [(14,true),(19,true),(10,true)],
  [(14,false),(19,false),(10,false)],
  [(22,true),(23,true),(20,true)],
  [(22,false),(24,true),(21,true)],
  [(23,false)],
  [(24,false)]]

def west : Row := [(22,true),(23,true)]
def east : Row := [(22,false),(24,true)]

def body (h : Row) : Rows := full raw (layouts raw) h ++ binary raw

theorem west_offered : west ∈ heads (layouts raw) :=
  head_offered (a := (22,true)) (b := (23,true))
    (l := (20,true)) (by decide +kernel)

theorem east_offered : east ∈ heads (layouts raw) :=
  head_offered (a := (22,false)) (b := (24,true))
    (l := (21,true)) (by decide +kernel)

theorem west_joint_live : XORSAT.solve (work (AffineCertificate.extract raw) (body west)) = true := by
  decide +kernel

theorem east_joint_live : XORSAT.solve (work (AffineCertificate.extract raw) (body east)) = true := by
  decide +kernel

theorem west_blocked : blocked (AffineCertificate.extract raw) (body west) = true := by
  decide +kernel

theorem east_blocked : blocked (AffineCertificate.extract raw) (body east) = true := by
  decide +kernel

private def frame : Rows := [west,east,[(23,false)],[(24,false)]]

private theorem append_seed {f : Rows} {r : Row} (used : r ∈ binary f) :
    r ∈ updated (setup f) := List.mem_append_left _ used

attribute [local irreducible] setup updated in
private theorem frame_lift : frame ⊆ updated (setup raw) := by
  have left : west ∈ updated (setup raw) := adds_head (f := raw) west_offered west_blocked
  have right : east ∈ updated (setup raw) := adds_head (f := raw) east_offered east_blocked
  have unit₁ : [(23,false)] ∈ updated (setup raw) :=
    append_seed (f := raw) (show [(23,false)] ∈ binary raw by decide +kernel)
  have unit₂ : [(24,false)] ∈ updated (setup raw) :=
    append_seed (f := raw) (show [(24,false)] ∈ binary raw by decide +kernel)
  intro r used
  simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  · exact left
  · exact right
  · exact unit₁
  · exact unit₂

private theorem finish_rejects_of_small {f large sub : Rows} (includes : sub ⊆ large)
    (shape : ∀ r ∈ sub,r.length ≤ 2) (rejected : TwoSAT.solve sub = false) :
    finish f large = some false := by
  have no : TwoSAT.solve large ≠ true := by
    intro yes
    obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff _).mp yes
    have subModel : sub.eval a = true := (CNF.eval_eq_true_iff ..).mpr
      (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (includes hr))
    exact Bool.false_ne_true (rejected.symm.trans
      ((TwoSAT.solve_eq_true_iff _).mpr ⟨shape,⟨a,subModel⟩⟩))
  exact ite_eq_right no

attribute [local irreducible] setup updated finish in
theorem raw_rejected : solve raw = some false := by
  have width : raw.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  have done : finish raw (updated (setup raw)) = some false :=
    finish_rejects_of_small frame_lift (by decide +kernel) (by decide +kernel)
  have stop : attempt raw = some false := (ite_eq_left width).trans done
  exact (congrArg (fun r : Option Bool => r.orElse (fun _ => Compact.solve raw)) stop)

#print axioms west_joint_live
#print axioms east_joint_live
#print axioms west_blocked
#print axioms east_blocked
#print axioms raw_rejected

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.Controls
