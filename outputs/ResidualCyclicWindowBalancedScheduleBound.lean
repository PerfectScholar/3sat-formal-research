import ResidualCyclicWindowBalancedSchedule

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit.Schedule

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

abbrev encReply : Reply ↪ List Bool := encOption encBool
abbrev encGate : Gate ↪ List Bool := encOption encUnary
abbrev encOp : (Reply ⊕ Gate) ↪ List Bool := encSum encReply encGate
abbrev encInstruction : Instruction ↪ List Bool := encSum encCNF encOp
abbrev encCode : Code ↪ List Bool := encList encInstruction

def weight : Instruction → Nat
  | .inl f => 4 * max 1 (f.numVars^2)
  | .inr _ => 1

def mass (c : Code) : Nat := (c.map weight).sum

private def bills (fs : List Formula) : Nat := (fs.map (fun f => weight (visit f))).sum

private theorem mass_append (a b : Code) : mass (a ++ b) = mass a + mass b := by
  simp only [mass,List.map_append,List.sum_append]

private theorem phase_mass_code (p : Phase) : mass (emitPhase p) = 1 + bills (p.getD []) := by
  cases p <;> simp [emitPhase,mass,gather,result,weight,bills,List.map_map,Function.comp_def]

private theorem plan_mass_code (p : Plan) : mass (emitPlan p) = 3 + bills (children p) := by
  change 1 + mass (emitPhase p.1 ++ emitPhase p.2) = _
  rw [mass_append,phase_mass_code,phase_mass_code]
  simp only [children,bills,List.map_append,List.sum_append]
  omega

private theorem bills_eq {fs : List Formula} (positive : ∀ g ∈ fs, 0 < g.numVars) :
    bills fs = 4 * (fs.map fun g => g.numVars^2).sum := by
  induction fs with
  | nil => rfl
  | cons g fs ih =>
    simp only [bills,List.map_cons,List.sum_cons,Nat.mul_add]
    rw [show weight (visit g) = 4 * g.numVars^2 from
        congrArg (4 * ·) (max_eq_right (Nat.one_le_pow _ _ (positive g List.mem_cons_self))),
      ← bills,ih (fun f hf => positive f (List.mem_cons_of_mem _ hf))]

private theorem expand_mass (d : Nat) (t : Instruction) : mass (expand d t) ≤ weight t := by
  cases t with
  | inr op => simp [expand,mass,weight]
  | inl f =>
    cases h : step d f with
    | inl reply =>
      simp only [expand,h,Sum.elim_inl,mass,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,result,weight,Nat.add_zero]
      have positive := le_max_left 1 (f.numVars^2)
      omega
    | inr plan =>
      obtain ⟨positive,budget⟩ := balanced_budget (step_children h)
      simp only [expand,h,Sum.elim_inr,plan_mass_code,bills_eq (fun g hg => (positive g hg).1),weight]
      have upper := le_max_right 1 (f.numVars^2)
      omega

theorem round_mass (d : Nat) (c : Code) : mass (round d c) ≤ mass c := by
  induction c with
  | nil => rfl
  | cons t ts ih =>
    change mass (expand d t ++ round d ts) ≤ weight t + mass ts
    rw [mass_append]
    exact Nat.add_le_add (expand_mass d t) ih

private theorem mass_length (c : Code) : c.length ≤ mass c := by
  induction c with
  | nil => rfl
  | cons t ts ih =>
    have one : 1 ≤ weight t := by
      cases t with
      | inr _ => exact le_rfl
      | inl f =>
        change 1 ≤ 4 * max 1 (f.numVars^2)
        have h := le_max_left 1 (f.numVars^2)
        omega
    change ts.length + 1 ≤ weight t + mass ts
    omega

private theorem squares_le (ns : List Nat) : (ns.map (· ^ 2)).sum ≤ ns.sum^2 := by
  induction ns with
  | nil => decide
  | cons n tail ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (Nat.add_le_add_left ih (n^2)).trans (by nlinarith [Nat.zero_le (n * tail.sum)])

theorem init_mass (f : Formula) : mass (emitPhase (phase f)) ≤ 1 + 4 * f.numVars^2 := by
  rw [phase_mass_code,bills_eq (fun _ => phase_positive)]
  have small := (squares_le (((phase f).getD []).map CNF.numVars)).trans
    (Nat.pow_le_pow_left (phase_mass f) 2)
  simp only [List.map_map,Function.comp_def] at small
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 small) 1

def boundedToken (limit : Nat) : Instruction → Prop
  | .inl f => (encCNF f).length ≤ limit
  | .inr (.inl _) => True
  | .inr (.inr op) => op.getD 0 ≤ limit

private theorem phase_length_le (f : Formula) : ((phase f).getD []).length ≤ f.numVars := by
  let nums := ((phase f).getD []).map CNF.numVars
  have count := List.length_le_sum_of_one_le nums (fun i hi => by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi
    exact phase_positive hg)
  simpa only [nums,List.length_map] using count.trans (phase_mass f)

private theorem numVars_le_bits (f : Formula) : f.numVars ≤ (encCNF f).length :=
  (CNF.numVars_le_length_vars f).trans (SAT.length_vars_le f)

private theorem boundedPhase {p : Phase} {limit : Nat}
    (count : (p.getD []).length ≤ limit)
    (fits : ∀ g ∈ p.getD [], (encCNF g).length ≤ limit) :
    ∀ t ∈ emitPhase p, boundedToken limit t := by
  cases p with
  | none =>
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    trivial
  | some fs =>
    intro t ht
    rcases List.mem_cons.mp ht with eq | tail
    · subst t
      exact count
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp tail
      exact fits f hf

theorem init_tokens (f : Formula) :
    ∀ t ∈ emitPhase (phase f), boundedToken (encCNF f).length t :=
  boundedPhase ((phase_length_le f).trans (numVars_le_bits f)) (fun _ => phase_bits_le)

private theorem expand_tokens {d limit : Nat} {t u : Instruction} (fit : boundedToken limit t)
    (used : u ∈ expand d t) : boundedToken limit u := by
  cases t with
  | inr op =>
    have eq : u = .inr op := List.mem_singleton.mp used
    exact eq ▸ fit
  | inl f =>
    cases h : step d f with
    | inl reply =>
      have eq : u = result reply := List.mem_singleton.mp (by simpa only [expand,h,Sum.elim_inl] using used)
      subst u
      trivial
    | inr plan =>
      have found := step_children h
      have used' : u ∈ emitPlan plan := by simpa only [expand,h,Sum.elim_inr] using used
      obtain ⟨⟨v,_,hv⟩,_⟩ := locate_spec found
      subst plan
      have count (b : Bool) : ((phase (f.restrict v b)).getD []).length ≤ limit :=
        (phase_length_le _).trans ((CNF.numVars_restrict_le ..).trans ((numVars_le_bits f).trans fit))
      rcases List.mem_cons.mp used' with eq | more
      · subst u
        exact Nat.zero_le _
      · rcases List.mem_append.mp more with hl | hr
        · exact boundedPhase (count false)
            (fun _ hg => (child_bits_le found (List.mem_append_left _ hg)).trans fit) u hl
        · exact boundedPhase (count true)
            (fun _ hg => (child_bits_le found (List.mem_append_right _ hg)).trans fit) u hr

theorem round_tokens {d limit : Nat} {c : Code} (fits : ∀ t ∈ c, boundedToken limit t) :
    ∀ t ∈ round d c, boundedToken limit t := by
  intro t used
  obtain ⟨u,hu,hit⟩ := List.mem_flatMap.mp used
  exact expand_tokens (fits u hu) hit

private theorem bounded_token_bits {limit : Nat} {t : Instruction} (fit : boundedToken limit t) :
    (encInstruction t).length ≤ limit + 4 := by
  rcases t with f | (r | g)
  · change (encCNF f).length + 1 ≤ limit + 4
    change (encCNF f).length ≤ limit at fit
    omega
  · cases r with
    | none => change 2 ≤ limit + 4; omega
    | some b => cases b <;> (change 4 ≤ limit + 4; omega)
  · cases g with
    | none => change 2 ≤ limit + 4; omega
    | some n =>
      change n ≤ limit at fit
      simp only [encInstruction,encOp,encGate,encSum_inr,encOption_some,List.length_cons,encUnary_apply,
        List.length_replicate]
      omega

def stateBudget (bits : Nat) : Nat := (1 + 4 * bits^2) * (2*(bits+4)+1)

theorem round_bits {f : Formula} {c : Code} (size : mass c ≤ 1 + 4*f.numVars^2)
    (fits : ∀ t ∈ c, boundedToken (encCNF f).length t) :
    (encCode c).length ≤ stateBudget (encCNF f).length := by
  have count := (mass_length c).trans size
  have bound := Nat.pow_le_pow_left (numVars_le_bits f) 2
  have count' : c.length ≤ 1 + 4*(encCNF f).length^2 := by omega
  exact (length_encList_le encInstruction c (fun t ht => bounded_token_bits (fits t ht))).trans
    (Nat.mul_le_mul_right _ count')

#print axioms init_mass
#print axioms round_mass
#print axioms round_tokens
#print axioms round_bits

end CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit.Schedule
