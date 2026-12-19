
import K33Coverage

namespace CanonicalResidual.Coverage.K33.Relay

open Cslib.Logic.PL ConflictTransversal ConflictTransversal.ClassRelaxation

def port (r c : Nat) : Nat := 3*r+c
def gate (c k : Nat) : Nat := 18+4*c+k

def lane (c : Nat) : CNF Nat :=
  [[(port 0 c,false),(gate c 0,true)], [(port 1 c,false),(gate c 0,true)],
   [(gate c 0,false),(gate c 1,true)], [(port 2 c,false),(gate c 1,true)],
   [(gate c 1,false),(gate c 2,true)], [(gate c 2,false),(port 3 c,false)],
   [(gate c 2,false),(gate c 3,true)], [(gate c 3,false),(port 4 c,false)],
   [(gate c 3,false),(port 5 c,false)]]

def network : CNF Nat := (List.range 3).flatMap lane
def rewritten : CNF Nat := rows ++ network

private def edgeRows : CNF Nat :=
  (List.range 3).flatMap fun i => (List.range 3).flatMap fun j =>
    (List.range 3).map fun c => [(port i c,false),(port (3+j) c,false)]

private theorem core_edgeRows : core = edgeRows := by decide +kernel

private def SeparatedAt (a : Nat → Bool) (c : Nat) : Prop :=
  (a (port 0 c) = true ∨ a (port 1 c) = true ∨ a (port 2 c) = true) →
    a (port 3 c) = false ∧ a (port 4 c) = false ∧ a (port 5 c) = false

private theorem lane_sound (a : Nat → Bool) (c : Nat) (h : (lane c).eval a = true) :
    SeparatedAt a c := by
  simp only [lane, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval, beq_iff_eq, Bool.or_false, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.eq_false_iff] at h
  simp only [SeparatedAt, Bool.eq_false_iff]
  tauto

private theorem core_exact (a : Nat → Bool) :
    core.eval a = true ↔ ∀ c < 3, SeparatedAt a c := by
  rw [core_edgeRows, CNF.eval_eq_true_iff]
  simp only [edgeRows, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range,
    Clause.eval_cons, Clause.eval_nil, Literal.eval, beq_iff_eq, Bool.or_false, Bool.or_eq_true]
  constructor
  · intro h c hc
    simp only [SeparatedAt, Bool.eq_false_iff] at *
    have h00 := h 0 (by decide) 0 (by decide) c hc
    have h01 := h 0 (by decide) 1 (by decide) c hc
    have h02 := h 0 (by decide) 2 (by decide) c hc
    have h10 := h 1 (by decide) 0 (by decide) c hc
    have h11 := h 1 (by decide) 1 (by decide) c hc
    have h12 := h 1 (by decide) 2 (by decide) c hc
    have h20 := h 2 (by decide) 0 (by decide) c hc
    have h21 := h 2 (by decide) 1 (by decide) c hc
    have h22 := h 2 (by decide) 2 (by decide) c hc
    tauto
  · intro h i hi j hj c hc
    have pass := h c hc
    have left : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have right : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    simp only [SeparatedAt, Bool.eq_false_iff] at pass ⊢
    rcases left with rfl | rfl | rfl <;>
      rcases right with rfl | rfl | rfl <;> tauto

private def active (a : Nat → Bool) (c : Nat) : Bool :=
  a (port 0 c) || a (port 1 c) || a (port 2 c)

def extend (a : Nat → Bool) (v : Nat) : Bool :=
  if v < 18 then a v else active a ((v-18)/4)

private theorem extend_port (a : Nat → Bool) {r c : Nat} (hr : r < 6) (hc : c < 3) :
    extend a (port r c) = a (port r c) := by
  unfold extend port
  rw [ite_eq_left (by omega)]

private theorem extend_gate (a : Nat → Bool) (c : Nat) {k : Nat} (hk : k < 4) :
    extend a (gate c k) = active a c := by
  unfold extend gate
  rw [ite_eq_right (by omega), show (18+4*c+k-18)/4 = c by omega]

private theorem core_projection {a b : Nat → Bool} (agree : ∀ v < 18, b v = a v)
    (model : network.eval b = true) : core.eval a = true := by
  apply (core_exact a).mpr
  intro c hc
  have laneModel : (lane c).eval b = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q hq
    exact (CNF.eval_eq_true_iff ..).mp model q
      (List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,hq⟩)
  have cert := lane_sound b c laneModel
  have same (r : Nat) (hr : r < 6) : b (port r c) = a (port r c) :=
    agree _ (by unfold port; omega)
  simpa only [SeparatedAt,same 0 (by decide),same 1 (by decide),same 2 (by decide),
    same 3 (by decide),same 4 (by decide),same 5 (by decide)] using cert

private theorem rows_vars : rows.vars.all (· < 18) = true := by decide +kernel

private theorem agree_rows {a b : Nat → Bool} (agree : ∀ v < 18, b v = a v) :
    rows.eval b = rows.eval a :=
  CNF.eval_congr (fun v used => agree v (of_decide_eq_true (List.all_eq_true.mp rows_vars v used)))

private theorem lane_extend (a : Nat → Bool) (c : Nat) (hc : c < 3) (safe : SeparatedAt a c) :
    (lane c).eval (extend a) = true := by
  simp only [lane,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
    beq_iff_eq,Bool.or_false,Bool.and_true,Bool.or_eq_true,Bool.and_eq_true,
    extend_gate a c (by decide : 0 < 4),extend_gate a c (by decide : 1 < 4),
    extend_gate a c (by decide : 2 < 4),extend_gate a c (by decide : 3 < 4),
    extend_port a (by decide : 0 < 6) hc,extend_port a (by decide : 1 < 6) hc,
    extend_port a (by decide : 2 < 6) hc,extend_port a (by decide : 3 < 6) hc,
    extend_port a (by decide : 4 < 6) hc,extend_port a (by decide : 5 < 6) hc,
    active, Bool.or_eq_true, Bool.eq_false_iff, ne_eq]
  simp only [SeparatedAt,Bool.eq_false_iff] at safe
  tauto

/-- Every original assignment, not just satisfiability, survives projection onto the old ports. -/
theorem projection_exact (a : Nat → Bool) : formula.eval a = true ↔
    ∃ b : Nat → Bool, (∀ v < 18, b v = a v) ∧ rewritten.eval b = true := by
  constructor
  · intro hit
    have h := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans hit)
    have agree : ∀ v < 18, extend a v = a v := fun _ hv => ite_eq_left hv
    refine ⟨extend a,agree,?_⟩
    rw [rewritten,CNF.eval_append,Bool.and_eq_true,agree_rows agree]
    refine ⟨h.2,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro q hq
    obtain ⟨c,hc,used⟩ := List.mem_flatMap.mp hq
    have bound := List.mem_range.mp hc
    exact (CNF.eval_eq_true_iff ..).mp (lane_extend a c bound ((core_exact a).mp h.1 c bound)) q used
  · rintro ⟨b,agree,hit⟩
    rw [rewritten,CNF.eval_append,Bool.and_eq_true] at hit
    rw [formula,CNF.eval_append,Bool.and_eq_true]
    exact ⟨core_projection agree hit.2,(agree_rows agree).symm ▸ hit.1⟩

theorem sizes : rewritten.take 6 = rows ∧ network.length = 27 ∧ rewritten.length = 33 := by decide +kernel

private theorem width : ∀ r ∈ rewritten, r.length ≤ 3 := by
  have audit : rewritten.all (fun r => r.length ≤ 3) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp audit r hr)

private theorem occurrences : ∀ v, rewritten.vars.count v ≤ 3 := by
  have audit : rewritten.vars.all (fun v => rewritten.vars.count v ≤ 3) = true := by decide +kernel
  intro v
  by_cases h : v ∈ rewritten.vars
  · exact of_decide_eq_true (List.all_eq_true.mp audit v h)
  · simp [List.count_eq_zero.mpr h]

theorem relay_shape : Shape (labeled rewritten) := labeled_shape rewritten width occurrences

theorem relay_exact : HasTransversal (labeled rewritten).1 ↔ formula.Satisfiable := by
  change HasTransversal (ConflictTransversal.encode rewritten) ↔ formula.Satisfiable
  rw [encode_exact]
  constructor
  · rintro ⟨b,hit⟩
    exact ⟨b,(projection_exact b).mpr ⟨b,fun _ _ => rfl,hit⟩⟩
  · rintro ⟨a,hit⟩
    obtain ⟨b,_,model⟩ := (projection_exact a).mp hit
    exact ⟨b,model⟩

end CanonicalResidual.Coverage.K33.Relay

#print axioms CanonicalResidual.Coverage.K33.Relay.projection_exact
#print axioms CanonicalResidual.Coverage.K33.Relay.relay_shape

