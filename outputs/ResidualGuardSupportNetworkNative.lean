import ResidualGuardSupportNative
import ResidualGuardSupportNetwork

namespace CanonicalResidual.GuardSupport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Signal := Literal Nat
abbrev NetworkInput := CNF (Wire Signal) × Nat
private abbrev encSignal := encPair encNat encBool
private abbrev encIndex := encSum encUnary encUnary
private abbrev encWire := encSum encSignal encIndex
private abbrev encGateRow := encList (encPair encWire encBool)
private abbrev encNetwork := encList encGateRow
abbrev encNetworkInput : NetworkInput ↪ List Bool := encPair encNetwork encNat

private theorem pin_poly : ComputableInPolyTime (pin (α := Signal)) encSignal encWire :=
  sumInl encSignal encIndex

private theorem ready_poly : ComputableInPolyTime (ready (α := Signal)) encUnary encWire :=
  (sumInr encSignal encIndex).comp (sumInl encUnary encUnary)

private theorem carry_poly : ComputableInPolyTime (carry (α := Signal)) encUnary encWire :=
  (sumInr encSignal encIndex).comp (sumInr encUnary encUnary)

private abbrev IndexedRow := List Signal × Nat
private abbrev encIndexedRow := encPair encPorts encUnary

private theorem gateRows_poly : ComputableInPolyTime (fun q : IndexedRow => gateRows q.1 q.2)
    encIndexedRow encNetwork := by
  let ctx := encPair encIndexedRow encSignal
  let pos := snd encPorts encUnary
  have row : ComputableInPolyTime (fun x : IndexedRow × Signal =>
      ([(pin x.2, false), (ready x.1.2, true)] : Clause (Wire Signal))) ctx encGateRow := by
    exact cons' ((pin_poly.comp (snd encIndexedRow encSignal)).prod (const false))
      (cons' ((ready_poly.comp (fst encIndexedRow encSignal).snd').prod (const true)) (const []))
  have head := mapWithInput (f := fun (q : IndexedRow) p => [(pin p, false), (ready q.2, true)])
    (fst encPorts encUnary) row
  have merge : ComputableInPolyTime (fun x : IndexedRow =>
      ([(ready x.2, false), (carry x.2, false), (carry (x.2 + 1), true)] : Clause (Wire Signal)))
      encIndexedRow encGateRow := by
    exact cons' ((ready_poly.comp pos).prod (const false))
      (cons' ((carry_poly.comp pos).prod (const false))
        (cons' ((carry_poly.comp (unary_succ.comp pos)).prod (const true)) (const [])))
  exact listAppend' head (cons' merge (const []))

theorem network_poly : ComputableInPolyTime (network (α := Signal)) encCNF encNetwork := by
  have tail : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.flatMap (fun (r,i) => gateRows r i))
      encCNF encNetwork :=
    flatMapWithInput (zipIdx encPorts) (gateRows_poly.comp (snd encCNF encIndexedRow))
  have endpoints : ComputableInPolyTime (fun f : CNF Nat =>
      ([[(carry 0, true)], [(carry f.length, false)]] : CNF (Wire Signal))) encCNF encNetwork := by
    have lastWire := carry_poly.comp (length_list encPorts)
    exact cons' (const [(carry 0, true)]) (cons' (cons' (lastWire.prod (const false)) (const [])) (const []))
  exact listAppend' endpoints tail

def networkInput (q : Packet) : NetworkInput := (network q.1, q.2)

def SparseConflict : Set NetworkInput := {q | ∃ s : Finset Signal, s.card ≤ q.2 ∧
  ¬ ∃ a : Wire Signal → Bool, q.1.eval a = true ∧ ∀ p ∈ s, a (pin p) = true}

theorem networkInput_exact (q : Packet) : q ∈ SmallSupport ↔ networkInput q ∈ SparseConflict := by
  change (∃ s : Finset Signal, Covers q.1 s ∧ s.card ≤ q.2) ↔
    ∃ s : Finset Signal, s.card ≤ q.2 ∧ ForcesConflict q.1 s
  simp only [forcesConflict_iff_covers, and_comm]

theorem networkInput_poly : ComputableInPolyTime networkInput encPacket encNetworkInput :=
  (network_poly.comp (fst encCNF encNat)).prod (snd encCNF encNat)

theorem sparseConflict_hard : NPHard encNetworkInput SparseConflict :=
  smallSupport_hard.trans ⟨networkInput, networkInput_poly, networkInput_exact⟩

def HornThree (formula : CNF (Wire Signal)) : Prop :=
  ∀ c ∈ formula, c.length ≤ 3 ∧ c.countP Prod.snd ≤ 1

theorem network_hornThree (rows : CNF Nat) : HornThree (network rows) := by
  intro c used
  refine ⟨network_width rows c used, ?_⟩
  rcases List.mem_append.mp used with endPoint | fromGate
  · rcases List.mem_cons.mp endPoint with rfl | second
    · simp
    · obtain rfl := List.mem_singleton.mp second
      simp
  · obtain ⟨⟨r, i⟩, _, shape⟩ := List.mem_flatMap.mp fromGate
    rcases List.mem_append.mp shape with input | merge
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp input
      simp
    · obtain rfl := List.mem_singleton.mp merge
      simp

def HornSparseConflict : Set NetworkInput := {q | HornThree q.1 ∧ q ∈ SparseConflict}

theorem hornSparseConflict_hard : NPHard encNetworkInput HornSparseConflict := by
  apply smallSupport_hard.trans ⟨networkInput, networkInput_poly, ?_⟩
  intro q
  exact (networkInput_exact q).trans (and_iff_right (network_hornThree q.1)).symm

theorem P_eq_NP_of_fast_sparse_conflict
    (solve : NetworkInput → Bool) (poly : ComputableInPolyTime solve encNetworkInput encBool)
    (ok : ∀ q, solve q = true ↔ q ∈ SparseConflict) {I : Type} (enc : I ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_fast_support (solve ∘ networkInput) (poly.comp networkInput_poly)
    (fun q => (ok _).trans (networkInput_exact q).symm) enc

private def sourceClash : CNF Nat := [[(0, false)], [(0, true)]]

theorem sourceClash_budget_one : networkInput (prepare sourceClash) ∉ SparseConflict := by
  intro small
  obtain ⟨a, consistent⟩ := (prepare_exact _).mpr ((networkInput_exact _).mpr small)
  have both := (CNF.eval_eq_true_iff ..).mp consistent
  have one : a 0 = false := by
    simpa [Clause.eval_cons, Literal.eval] using both [(0, false)] (by simp [sourceClash])
  have other : a 0 = true := by
    simpa [Clause.eval_cons, Literal.eval] using both [(0, true)] (by simp [sourceClash])
  rw [one] at other
  contradiction

theorem sourceClash_budget_two : networkInput ((prepare sourceClash).1, 2) ∈ SparseConflict := by
  apply (networkInput_exact _).mp
  refine ⟨{(0, false), (0, true)}, ?_, by decide⟩
  exact (scan_exact (prepare sourceClash).1 [(0, false), (0, true)]).mp (by decide)

end CanonicalResidual.GuardSupport

#print axioms CanonicalResidual.GuardSupport.network_poly
#print axioms CanonicalResidual.GuardSupport.sparseConflict_hard
#print axioms CanonicalResidual.GuardSupport.hornSparseConflict_hard
#print axioms CanonicalResidual.GuardSupport.P_eq_NP_of_fast_sparse_conflict
