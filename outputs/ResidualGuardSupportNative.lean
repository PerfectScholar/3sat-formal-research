import ResidualGuardSupport

namespace CanonicalResidual.GuardSupport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Packet := CNF Nat × Nat
abbrev encPacket : Packet ↪ List Bool := encPair encCNF encNat
abbrev encPorts : List (Literal Nat) ↪ List Bool := encList (encPair encNat encBool)

def SmallSupport : Set Packet := { q | ∃ s : Finset (Literal Nat), Covers q.1 s ∧ s.card ≤ q.2 }

def alternatives (v : Nat) : Clause Nat := [(v, false), (v, true)]

def prepare (f : CNF Nat) : Packet := (f.distinctVars.map alternatives ++ f, f.distinctVars.length)

private def selected (f : CNF Nat) (a : Nat → Bool) : Finset (Literal Nat) :=
  f.distinctVars.toFinset.image (fun v => (v, a v))

private theorem selected_card (f : CNF Nat) (a : Nat → Bool) : (selected f a).card = f.distinctVars.length := by
  rw [selected, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    List.toFinset_card_of_nodup f.nodup_distinctVars]

private theorem mem_selected {f : CNF Nat} {a : Nat → Bool} {v : Nat} {b : Bool} :
    (v, b) ∈ selected f a ↔ v ∈ f.distinctVars ∧ a v = b := by
  simp [selected, Finset.mem_image]

theorem prepare_exact (f : CNF Nat) : f.Satisfiable ↔ prepare f ∈ SmallSupport := by
  change f.Satisfiable ↔ ∃ s : Finset (Literal Nat), Covers (f.distinctVars.map alternatives ++ f) s ∧
    s.card ≤ f.distinctVars.length
  constructor
  · rintro ⟨a, model⟩
    refine ⟨selected f a, ?_, (selected_card f a).le⟩
    intro r used
    rcases List.mem_append.mp used with guard | clause
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp guard
      exact ⟨(v, a v), by cases a v <;> simp [alternatives], mem_selected.mpr ⟨hv, rfl⟩⟩
    · obtain ⟨⟨v, bit⟩, hp, value⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp model r clause)
      have hv := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r, clause, bit, hp⟩)
      exact ⟨(v, bit), hp, mem_selected.mpr ⟨hv, by simpa [Literal.eval] using value⟩⟩
  · rintro ⟨s, covers, small⟩
    let a : Nat → Bool := fun v => decide ((v, true) ∈ s)
    have sub : selected f a ⊆ s := by
      rintro ⟨v, b⟩ picked
      obtain ⟨hv, eq⟩ := mem_selected.mp picked
      obtain ⟨p, pair, used⟩ := covers (alternatives v)
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v, hv, rfl⟩)))
      cases b
      · have absent : (v, true) ∉ s := by simpa [a] using eq
        rcases List.mem_cons.mp pair with first | second
        · exact first ▸ used
        · exact (absent (List.mem_singleton.mp second ▸ used)).elim
      · simpa [a] using eq
    have same : selected f a = s := Finset.eq_of_subset_of_card_le sub (by simpa [selected_card] using small)
    refine ⟨a, (CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨⟨v, b⟩, seen, hit⟩ := covers r (List.mem_append.mpr (.inr used))
    rw [← same] at hit
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(v, b), seen, by simpa [Literal.eval] using (mem_selected.mp hit).2⟩

theorem scan_poly : ComputableInPolyTime (scan (α := Literal Nat)) (encPair encCNF encPorts) encBool := by
  let arg := encPair encCNF encPorts
  let ctx := encPair arg encPorts
  have containsSeed : ComputableInPolyTime (fun p : (CNF Nat × List (Literal Nat)) × Clause Nat =>
      p.2.any (fun l => decide (l ∈ p.1.2))) ctx encBool := by
    let lit := encPair encNat encBool
    apply anyWithInput (snd arg encPorts)
    exact contains (fst ctx lit).fst'.snd' (snd ctx lit)
  exact allWithInput (fst encCNF encPorts) containsSeed

theorem prepare_poly : ComputableInPolyTime prepare encCNF encPacket := by
  have vars := CNF.computableInPolyTime_distinctVars encNat
  have row : ComputableInPolyTime alternatives encNat encPorts := by
    unfold alternatives
    exact cons' (id'.prod (const false)) (cons' (id'.prod (const true)) (const []))
  exact (listAppend' ((ComputableInPolyTime.map row).comp vars) id').prod
    (unary_to_binary.comp ((length_list encNat).comp vars))

def prepareThree (f : CNF Nat) : Packet :=
  if f.all (fun r => decide (r.length ≤ 3)) then prepare f else ([[]], 0)

theorem prepareThree_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ prepareThree f ∈ SmallSupport := by
  have test : f.all (fun r => decide (r.length ≤ 3)) = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [List.all_eq_true]
  by_cases valid : f.all (fun r => decide (r.length ≤ 3)) = true
  · rw [prepareThree, ite_eq_left valid]
    change ((∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable) ↔ prepare f ∈ SmallSupport
    exact (and_iff_right (test.mp valid)).trans (prepare_exact f)
  · rw [prepareThree, ite_eq_right valid]
    constructor
    · intro h
      exact (valid (test.mpr h.1)).elim
    · intro h
      obtain ⟨s, h, _⟩ := h
      simpa using h [] (by simp)

theorem prepareThree_poly : ComputableInPolyTime prepareThree encCNF encPacket := by
  have check : ComputableInPolyTime (fun f : CNF Nat => f.all (fun r => decide (r.length ≤ 3))) encCNF encBool := by
    exact allWithInput id' (unary_le' ((length_list (encPair encNat encBool)).comp (snd encCNF encPorts)) (const 3))
  exact check.ite prepare_poly (const ([[]], 0))

theorem smallSupport_hard : NPHard encPacket SmallSupport :=
  ThreeSAT_npHard.trans ⟨prepareThree, prepareThree_poly, prepareThree_exact⟩

theorem P_eq_NP_of_fast_support
    (solve : Packet → Bool) (poly : ComputableInPolyTime solve encPacket encBool)
    (ok : ∀ q, solve q = true ↔ q ∈ SmallSupport) {I : Type} (enc : I ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solve ∘ prepareThree) (poly.comp prepareThree_poly)
    (fun f => (ok _).trans (prepareThree_exact f).symm) enc

end CanonicalResidual.GuardSupport

#print axioms CanonicalResidual.GuardSupport.scan_poly
#print axioms CanonicalResidual.GuardSupport.smallSupport_hard
#print axioms CanonicalResidual.GuardSupport.P_eq_NP_of_fast_support
