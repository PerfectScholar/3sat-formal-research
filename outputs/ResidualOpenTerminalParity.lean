import ResidualAffineExpanderChain

/-! The single parity relation on a set of open vertex terminals. -/
namespace CanonicalResidual.OpenTerminalParity

open Cslib Cslib.Logic.PL Cslib.Complexity Finset BitString SemanticSupport
open AffineExpanderChain (Name)
open AffineExpanderChain.SharedTerminal (terminal terminal_injective)
open AffineExpanderChain.VertexCircuit (edgeValues read)
open AffineCertificate (Gate rows equation)

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def charges (ports : Finset V) (closed values : V → Bool) : V → Bool :=
  fun v => if v ∈ ports then values v else closed v

theorem charges_even (ports : Finset V) (closed values : V → Bool) :
    parityOn univ (charges ports closed values) = false ↔ parityOn ports values = parityOn portsᶜ closed := by
  have openEq : parityOn ports (charges ports closed values) = parityOn ports values :=
    parityOn_congr fun _ h => ite_eq_left h
  have closedEq : parityOn portsᶜ (charges ports closed values) = parityOn portsᶜ closed :=
    parityOn_congr fun _ h => ite_eq_right (mem_compl.mp h)
  rw [← union_compl ports,parityOn_union disjoint_compl_right,openEq,closedEq]
  cases parityOn ports values <;> cases parityOn portsᶜ closed <;> decide

private def finalBit (ports : Finset V) (closed : V → Bool) (v : V) : Option Bool :=
  if v ∈ ports then none else some (closed v)

def gates (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V) (closed : V → Bool) : List Gate :=
  (univ : Finset V).toList.flatMap (fun v => AffineExpanderChain.VertexCircuit.gates enc ends v (finalBit ports closed v))

def body (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V) (closed : V → Bool) : CNF Nat :=
  (gates enc ends ports closed).flatMap rows

def boundaryNames (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V) : List Nat :=
  ports.toList.map (terminal enc ends)

omit [Fintype V] [DecidableEq E] in
theorem boundary_nodup (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V) :
    (boundaryNames enc ends ports).Nodup := ports.nodup_toList.map (terminal_injective enc ends)

omit [DecidableEq E] in
private theorem model_iff (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V) (closed : V → Bool)
    (a : Nat → Bool) : (body enc ends ports closed).eval a = true ↔
      ∀ v g, g ∈ AffineExpanderChain.VertexCircuit.gates enc ends v (finalBit ports closed v) → (equation g).Holds a := by
  rw [body,gates,CNF.eval_flatMap_eq_true_iff]
  simp only [AffineCertificate.rows_equation,List.mem_flatMap]
  constructor
  · intro model v g used
    exact model g ⟨v,mem_toList.mpr (mem_univ _),used⟩
  · rintro model g ⟨v,_,used⟩
    exact model v g used

omit [DecidableEq E] in
private theorem demand_of_model {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {ports : Finset V} {closed : V → Bool}
    {a : Nat → Bool} (model : (body enc ends ports closed).eval a = true) :
    ∀ v, parityOn (Multigraph.incidence ends v) (edgeValues enc a) =
      charges ports closed (a ∘ terminal enc ends) v := by
  intro v
  have ⟨parity,last⟩ := AffineExpanderChain.VertexCircuit.project enc ends v (finalBit ports closed v) a
    ((model_iff enc ends ports closed a).mp model v)
  by_cases open_ : v ∈ ports
  · simpa only [charges,ite_eq_left open_,Function.comp_apply] using parity
  · simpa only [charges,ite_eq_right open_] using parity.trans (last _ (ite_eq_right open_))

private theorem lifted_model {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {ports : Finset V} {closed values : V → Bool}
    {a : E → Bool} (model : ∀ v, parityOn (Multigraph.incidence ends v) a = charges ports closed values v) :
    (body enc ends ports closed).eval (readAssignment (read enc ends) a) = true := by
  apply (model_iff ..).mpr
  intro v g live
  apply AffineExpanderChain.VertexCircuit.lift enc ends v (finalBit ports closed v) a _ live
  intro b pin
  by_cases open_ : v ∈ ports
  · simp [finalBit,open_] at pin
  · have localLaw : parityOn (Multigraph.incidence ends v) a = closed v :=
      by simpa only [charges,ite_eq_right open_] using model v
    exact localLaw.trans (Option.some.inj (by simpa only [finalBit,ite_eq_right open_] using pin))

theorem project_exact {enc : Name V E ↪ Nat} {ends : E → Sym2 V} (connected : (Multigraph.toSimpleGraph ends).Connected)
    (ports : Finset V) (closed values : V → Bool) :
    (∃ a, (body enc ends ports closed).eval a = true ∧ ∀ v ∈ ports, a (terminal enc ends v) = values v) ↔
      parityOn ports values = parityOn portsᶜ closed := by
  constructor
  · rintro ⟨a,model,boundary⟩
    have even := Tseitin.parityOn_univ_eq_false_of_forall (demand_of_model model)
    exact (parityOn_congr boundary).symm.trans ((charges_even ..).mp even)
  · intro allowed
    obtain ⟨a,model⟩ := (CNF.satisfiable_tseitinFormula_iff connected).mpr ((charges_even ..).mpr allowed)
    have law := (CNF.eval_tseitinFormula_eq_true_iff a).mp model
    refine ⟨readAssignment (read enc ends) a,lifted_model law,fun v used => ?_⟩
    exact (AffineExpanderChain.VertexCircuit.read_terminal enc ends v a).trans ((law v).trans (ite_eq_left used))

theorem proper_ports_full {enc : Name V E ↪ Nat} {ends : E → Sym2 V}
    (connected : (Multigraph.toSimpleGraph ends).Connected) (ports : Finset V) (closed : V → Bool)
    {observed : Finset V} (proper : observed ⊂ ports) (bits : V → Bool) :
    ∃ a, (body enc ends ports closed).eval a = true ∧ ∀ v ∈ observed, a (terminal enc ends v) = bits v := by
  obtain ⟨v,hv,unused⟩ := exists_of_ssubset proper
  by_cases already : parityOn ports bits = parityOn portsᶜ closed
  · obtain ⟨a,model,agree⟩ := (project_exact connected ports closed bits).mpr already
    exact ⟨a,model,fun w hw => agree w (proper.le hw)⟩
  let next := Function.update bits v (!bits v)
  have repaired : parityOn ports next = parityOn portsᶜ closed := by
    rw [parityOn_update_not hv]
    cases a : parityOn ports bits <;> cases b : parityOn portsᶜ closed <;> simp_all
  obtain ⟨a,model,agree⟩ := (project_exact connected ports closed next).mpr repaired
  refine ⟨a,model,fun w hw => (agree w (proper.le hw)).trans ?_⟩
  exact Function.update_of_ne (ne_of_mem_of_not_mem hw unused) _ _

omit [DecidableEq E] in
theorem body_width (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V) (closed : V → Bool) :
    ∀ r ∈ body enc ends ports closed, r.length = 3 := by
  intro r hr
  obtain ⟨⟨x,y,z,b⟩,_,h⟩ := List.mem_flatMap.mp hr
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

omit [DecidableEq E] in
theorem body_length (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V) (closed : V → Bool)
    {degree : Nat} (degrees : ∀ v, (Multigraph.incidence ends v).card ≤ degree) :
    (body enc ends ports closed).length ≤ 4*(degree+2)*Fintype.card V := by
  have each (v : V) : (AffineExpanderChain.VertexCircuit.gates enc ends v (finalBit ports closed v)).length ≤ degree+2 :=
    (AffineExpanderChain.VertexCircuit.count_gates ..).trans (Nat.add_le_add_right (degrees v) _)
  have count : (gates enc ends ports closed).length ≤ Fintype.card V*(degree+2) := by
    rw [gates,List.length_flatMap]
    have bound := List.sum_le_length_nsmul ((univ : Finset V).toList.map fun v =>
      (AffineExpanderChain.VertexCircuit.gates enc ends v (finalBit ports closed v)).length) (degree+2) (by
      intro m hm
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
      exact each v)
    simpa only [List.length_map,length_toList,card_univ,nsmul_eq_mul,Nat.cast_id] using bound
  have four (gs : List Gate) : (gs.flatMap rows).length = 4*gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      obtain ⟨x,y,z,b⟩ := g
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 4+4*gs.length = 4*(gs.length+1)
      omega
  have bound := Nat.mul_le_mul_left 4 count
  rw [body,four]
  exact bound.trans_eq (by ring)

end

end CanonicalResidual.OpenTerminalParity
