import ResidualConsequenceTwoRounds

/-! A learned consequence can be reused after strengthening the input. -/
namespace CanonicalResidual.ConsequenceClosure

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (certifies)

theorem names_mono {f g : CNF Nat} (sub : f ⊆ g) : f.distinctVars ⊆ g.distinctVars := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,sub hr,b,hl⟩)

private theorem words_mono {A : Type} {ls rs : List A} (sub : ls ⊆ rs) (d : Nat) :
    shortWords ls d ⊆ shortWords rs d := by
  intro w used
  obtain ⟨small,names⟩ := mem_shortWords.mp used
  exact mem_shortWords.mpr ⟨small,fun l hl => sub (names hl)⟩

private theorem prepare_rows_mono {f g : CNF Nat} (sub : f ⊆ g) :
    (prepare f).2.1 ⊆ (prepare g).2.1 := by
  apply words_mono _ 3
  intro l used
  obtain ⟨v,b⟩ := l
  exact signedNames_mem.mpr (names_mono sub (signedNames_mem.mp used))

private theorem prepare_equations_mono {f g : CNF Nat} (sub : f ⊆ g) :
    (prepare f).2.2 ⊆ (prepare g).2.2 := by
  intro e he
  obtain ⟨w,offer,choice⟩ := List.mem_flatMap.mp he
  exact List.mem_flatMap.mpr ⟨w,words_mono (names_mono sub) 3 offer,choice⟩

private theorem inferred_mono {p q : XORSAT.System} (pools : p ⊆ q)
    {f g : CNF Nat} (context : f ⊆ g) :
    inferred p f ⊆ inferred q g := by
  intro e he
  obtain ⟨offer,passed⟩ := List.mem_filter.mp he
  obtain ⟨small,rows⟩ := AffineScopes.checked_iff.mp passed
  exact List.mem_filter.mpr ⟨pools offer,
    AffineScopes.checked_iff.mpr ⟨small,fun r hr => certifies_mono context (rows r hr)⟩⟩

theorem step_mono {p q : Input} (base : p.1 ⊆ q.1) (rows : p.2.1 ⊆ q.2.1)
    (equations : p.2.2 ⊆ q.2.2) {s t : CNF Nat} (known : s ⊆ t) :
    step p s ⊆ step q t := by
  have context : p.1 ++ s ⊆ q.1 ++ t := fun _ hr =>
    (List.mem_append.mp hr).elim (fun h => List.mem_append_left _ (base h))
      (fun h => List.mem_append_right _ (known h))
  intro r hr
  obtain ⟨offer,proof⟩ := List.mem_filter.mp hr
  apply List.mem_filter.mpr ⟨rows offer,?_⟩
  change keepRow (p.1 ++ s) s (inferred p.2.2 (p.1 ++ s)) r = true at proof
  simp only [keepRow, Bool.or_eq_true, List.contains_iff_mem] at proof ⊢
  rcases proof with (old | probe) | affine
  · exact .inl (.inl (known old))
  · exact .inl (.inr (certifies_mono context probe))
  · exact .inr (affineImplies_mono (inferred_mono equations context) affine)

set_option maxHeartbeats 800000 in
theorem atRound_input_mono {f g : CNF Nat} (sub : f ⊆ g) (i : Nat) :
    atRound (prepare f) i ⊆ atRound (prepare g) i := by
  induction i with
  | zero => exact fun _ h => False.elim (List.not_mem_nil h)
  | succ i ih =>
    rw [atRound_succ,atRound_succ]
    exact step_mono (p := prepare f) (q := prepare g)
      sub (prepare_rows_mono sub) (prepare_equations_mono sub) ih

private theorem conflicting_units (v : Nat) : certifies [[(v,true)],[(v,false)]] [] = true := by
  apply Probe.trace_scan 2
  change Probe.Trace 2 [[(v,true)],[(v,false)]]
  apply Probe.Trace.unit (v,true) (by simp)
  apply Probe.Trace.empty
  simp [CNF.restrict]

def forbidUnit (f : CNF Nat) (v : Nat) : CNF Nat := f ++ [[(v,false)]]

theorem refute_with_learned_unit {f : CNF Nat} {v i : Nat}
    (learned : [(v,true)] ∈ atRound (prepare f) i) :
    [] ∈ atRound (prepare (forbidUnit f v)) (i+1) := by
  let g := forbidUnit f v
  have source : f ⊆ g := fun _ hr => List.mem_append_left _ hr
  have new : [(v,true)] ∈ atRound (prepare g) i :=
    atRound_input_mono source i learned
  have opposite : [(v,false)] ∈ g := List.mem_append_right _ (by simp)
  have localRows : [[(v,true)],[(v,false)]] ⊆ g ++ atRound (prepare g) i := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact List.mem_append_right _ new
    · exact List.mem_append_left _ opposite
  rw [atRound_succ]
  exact step_probed (row_offered (by simp) (by simp))
    (certifies_mono localRows (conflicting_units v))

private theorem universe_has_three {f : CNF Nat} {v : Nat} (known : v ∈ f.distinctVars) :
    3 ≤ (prepare f).2.1.length := by
  let rows : Finset (Clause Nat) := {[],[(v,true)],[(v,false)]}
  have count : rows.card = 3 := by simp [rows]
  have contained : rows ⊆ (prepare f).2.1.toFinset := by
    intro r hr
    simp only [rows,Finset.mem_insert,Finset.mem_singleton] at hr
    apply List.mem_toFinset.mpr
    rcases hr with rfl | rfl | rfl
    · exact row_offered (by simp) (by simp)
    · exact row_offered (by simp) (by simp [known])
    · exact row_offered (by simp) (by simp [known])
  exact count ▸ (Finset.card_le_card contained).trans (List.toFinset_card_le _)

theorem rejects_forbidden_network_output : reject (forbidUnit fourNetworks 46) = true := by
  let f := forbidUnit fourNetworks 46
  have source : [(46,true)] ∈ atRound (prepare fourNetworks) 2 := output_present_second
  have reached : ([] : Clause Nat) ∈ atRound (prepare f) 3 := refute_with_learned_unit source
  have occurs : 46 ∈ f.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨[(46,false)],List.mem_append_right _ (by simp),false,by simp⟩)
  have included := (atRound_mono (prepare f) (universe_has_three occurs)).subset reached
  exact (Probe.emptyRow_iff _).mpr included

end CanonicalResidual.ConsequenceClosure

#print axioms CanonicalResidual.ConsequenceClosure.atRound_input_mono
#print axioms CanonicalResidual.ConsequenceClosure.rejects_forbidden_network_output
