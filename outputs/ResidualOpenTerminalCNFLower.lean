import ResidualOpenTerminalParity

/-! Exact CNF projection onto the boundary must explicitly exclude exponentially many words. -/
namespace CanonicalResidual.OpenTerminalParity

open Cslib Cslib.Logic.PL Finset BitString
open AffineExpanderChain (Name)
open AffineExpanderChain.SharedTerminal (terminal)

private theorem literal_false {A : Type*} {r : Clause A} {a : A → Bool} (no : r.eval a = false)
    {l : Literal A} (hl : l ∈ r) : a l.1 ≠ l.2 := by
  intro yes
  rw [((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,yes⟩)] at no
  contradiction

private theorem contains_every_name {m : Nat} {f : CNF (Fin (m+1))} {rhs : Bool}
    (exact_ : ∀ a, f.eval a = true ↔ parityOn univ a = rhs)
    {r : Clause (Fin (m+1))} (used : r ∈ f) {a : Fin (m+1) → Bool} (no : r.eval a = false) :
    ∀ v, ∃ b, (v,b) ∈ r := by
  intro v
  by_contra missing
  have fails : f.eval a ≠ true := fun model => Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp model r used))
  have wrong := fun eq => fails ((exact_ a).mpr eq)
  let repaired := Function.update a v (!a v)
  have parity : parityOn univ repaired = rhs := by
    rw [parityOn_update_not (mem_univ v)]
    cases p : parityOn univ a <;> cases rhs <;> simp_all
  have repairedModel := (exact_ repaired).mpr parity
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp repairedModel r used)
  have absent : l.1 ≠ v := fun eq => missing ⟨l.2,eq ▸ (by simpa only [Prod.eta] using hl)⟩
  exact literal_false no hl ((Function.update_of_ne absent _ _).symm.trans yes)

private theorem one_excluded_word {m : Nat} {f : CNF (Fin (m+1))} {rhs : Bool}
    (exact_ : ∀ a, f.eval a = true ↔ parityOn univ a = rhs)
    {r : Clause (Fin (m+1))} (used : r ∈ f) {a b : Fin (m+1) → Bool}
    (na : r.eval a = false) (nb : r.eval b = false) : a = b := by
  funext v
  obtain ⟨sign,live⟩ := contains_every_name exact_ used na v
  have offA := literal_false na live
  have offB := literal_false nb live
  cases ha : a v <;> cases hb : b v <;> cases sign <;> simp_all

private def excluded (m : Nat) (rhs : Bool) (bits : Fin m → Bool) : Fin (m+1) → Bool :=
  Fin.cons ((!rhs) + parityOn univ bits) bits

private theorem excluded_parity (m : Nat) (rhs : Bool) (bits : Fin m → Bool) :
    parityOn univ (excluded m rhs bits) = !rhs := by
  rw [parityOn_eq_sum,Fin.sum_univ_succ]
  simp only [excluded,Fin.cons_zero,Fin.cons_succ,← parityOn_eq_sum,add_assoc,BooleanRing.add_self,add_zero]

private theorem excluded_injective (m : Nat) (rhs : Bool) : Function.Injective (excluded m rhs) := by
  intro a b equal
  funext v
  exact congrFun equal v.succ

theorem exact_parity_cnf_lower (m : Nat) (rhs : Bool) (f : CNF (Fin (m+1)))
    (exact_ : ∀ a, f.eval a = true ↔ parityOn univ a = rhs) : 2^m ≤ f.length := by
  classical
  have missed (bits : Fin m → Bool) : ∃ r ∈ f, r.eval (excluded m rhs bits) = false := by
    have wrong : f.eval (excluded m rhs bits) ≠ true := by
      intro yes
      have p := (exact_ _).mp yes
      rw [excluded_parity] at p
      cases rhs <;> contradiction
    have missedRows : ¬∀ r ∈ f, r.eval (excluded m rhs bits) = true :=
      fun h => wrong ((CNF.eval_eq_true_iff ..).mpr h)
    push Not at missedRows
    obtain ⟨r,hr,failed⟩ := missedRows
    exact ⟨r,hr,Bool.eq_false_iff.mpr failed⟩
  choose row member bad using missed
  let pick (a : Fin m → Bool) : f.toFinset := ⟨row a,List.mem_toFinset.mpr (member a)⟩
  have injective : Function.Injective pick := by
    intro a b equal
    have same : row a = row b := congrArg Subtype.val equal
    apply excluded_injective m rhs
    exact one_excluded_word exact_ (member a) (bad a) (same.symm ▸ bad b)
  have count := Fintype.card_le_of_injective pick injective
  have lower : 2^m ≤ f.toFinset.card := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe] using count
  exact lower.trans (List.toFinset_card_le f)

section Terminals

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private noncomputable def values {m : Nat} {ports : Finset V} (idx : Fin (m+1) ≃ ports) (bits : Fin (m+1) → Bool)
    (v : V) : Bool := if h : v∈ports then bits (idx.symm ⟨v,h⟩) else false

omit [Fintype V] in
private theorem values_parity {m : Nat} {ports : Finset V} (idx : Fin (m+1) ≃ ports) (bits : Fin (m+1) → Bool) :
    parityOn ports (values idx bits) = parityOn univ bits := by
  rw [parityOn_eq_sum,parityOn_eq_sum]
  apply Finset.sum_bij (fun v hv => idx.symm ⟨v,hv⟩)
  · simp
  · intro v hv w hw eq
    exact congrArg Subtype.val (idx.symm.injective eq)
  · intro i _
    exact ⟨(idx i).val,(idx i).property,idx.symm_apply_apply i⟩
  · intro v hv
    simp [values,hv]

theorem projection_cnf_lower {m : Nat} (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V)
    (idx : Fin (m+1) ≃ ports) (closed : V → Bool) (connected : (Multigraph.toSimpleGraph ends).Connected)
    (f : CNF (Fin (m+1)))
    (represents : ∀ bits, f.eval bits = true ↔ ∃ a, (body enc ends ports closed).eval a = true ∧
      ∀ i, a (terminal enc ends (idx i).val) = bits i) :
    2^m ≤ f.length := by
  apply exact_parity_cnf_lower m (parityOn portsᶜ closed) f
  intro bits
  rw [represents,← values_parity idx bits,← project_exact (enc := enc) connected]
  apply exists_congr
  intro a
  apply and_congr_right'
  constructor
  · intro named v hv
    have := named (idx.symm ⟨v,hv⟩)
    simpa only [Equiv.apply_symm_apply,values,dite_eq_left hv] using this
  · intro named i
    have value : values idx bits (idx i).val = bits i := by
      rw [values,dite_eq_left (idx i).property]
      change bits (idx.symm (idx i)) = bits i
      rw [idx.symm_apply_apply]
    exact (named (idx i).val (idx i).property).trans value

end Terminals

end CanonicalResidual.OpenTerminalParity
