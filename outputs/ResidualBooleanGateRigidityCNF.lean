import ResidualBooleanGateRigidity

namespace CanonicalResidual.BooleanGateRigidity

open Cslib.Logic.PL
open AutarkyWidth (Autarky)

set_option maxRecDepth 4500
set_option maxHeartbeats 1450000

def FullRows {n : Nat} (f : CNF (Fin n)) : Prop :=
  ∀ c ∈ f,(c.map Prod.fst).Nodup ∧ ∀ i : Fin n,i ∈ c.map Prod.fst

def Cylinder {n : Nat} (f : CNF (Fin n)) (keys : Finset (Fin n)) (a : Vector n) : Prop :=
  ∀ b : Vector n,(∀ i ∈ keys,b i = a i) → f.eval b = true

def NoProperAutarky {n : Nat} (f : CNF (Fin n)) : Prop :=
  ∀ (keys : Finset (Fin n)) (a : Vector n),keys.Nonempty → Autarky f keys a → keys = Finset.univ

private theorem unique_literal {n : Nat} {r : Clause (Fin n)} (norepeat : (r.map Prod.fst).Nodup)
    {p q : Literal (Fin n)} (hp : p ∈ r) (hq : q ∈ r) (same : p.1 = q.1) : p = q := by
  have slots : r.Pairwise (fun (p q : Literal (Fin n)) => p.1 ≠ q.1) := List.pairwise_map.mp norepeat
  let : Std.Symm (fun (p q : Literal (Fin n)) => p.1 ≠ q.1) := ⟨fun _ _ h => Ne.symm h⟩
  by_contra apart
  exact slots.forall hp hq apart same

theorem autarky_iff_cylinder {n : Nat} {f : CNF (Fin n)} (full : FullRows f)
    {keys : Finset (Fin n)} (touched : keys.Nonempty) (a : Vector n) :
    Autarky f keys a ↔ Cylinder f keys a := by
  classical
  constructor
  · intro safe b agree
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,hi⟩ := touched
    obtain ⟨p,hp,atI⟩ := List.mem_map.mp ((full r hr).2 i)
    obtain ⟨q,hq,used,value⟩ := safe _ hr ⟨p,hp,atI.symm ▸ hi⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨q,hq,(agree _ used).trans value⟩
  · intro all r hr _
    by_contra fail
    let a' (i : Fin n) : Bool := if i ∈ keys then a i else decide ((i,false) ∈ r)
    have h := (CNF.eval_eq_true_iff ..).mp (all a' (fun i hi => by simp [a',hi])) r hr
    obtain ⟨p,hp,good⟩ := (Clause.eval_eq_true_iff ..).mp h
    by_cases present : p.1 ∈ keys
    · exact fail ⟨p,hp,present,by simpa [a',present] using good⟩
    · have hValue : decide ((p.1,false) ∈ r) = p.2 := by simpa [a',present] using good
      obtain ⟨i,b⟩ := p
      cases b
      · have notYet : (i,false) ∉ r := of_decide_eq_false hValue
        exact notYet hp
      · have negative : (i,false) ∈ r := of_decide_eq_true hValue
        have eq := unique_literal (full r hr).1 negative hp rfl
        exact Bool.noConfusion (congrArg Prod.snd eq)

private theorem available_key {n : Nat} (wide : 2 ≤ n) (i : Fin n) :
    (Finset.univ.erase i).Nonempty := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have apart : a ≠ b := by
    intro eq
    have := congrArg Fin.val eq
    simp [a,b] at this
  by_cases same : a = i
  · exact ⟨b,Finset.mem_erase.mpr ⟨by simpa only [← same] using apart.symm,Finset.mem_univ _⟩⟩
  · exact ⟨a,Finset.mem_erase.mpr ⟨same,Finset.mem_univ _⟩⟩

private theorem erased_cylinder {n : Nat} {f : CNF (Fin n)} {x y : Vector n} {i : Fin n}
    (edge : Adjacent x y i) (vx : f.eval x = true) (vy : f.eval y = true) :
    Cylinder f (Finset.univ.erase i) x := by
  intro z agree
  by_cases bit : z i = x i
  · have eq : z = x := by
      funext j
      by_cases same : j = i
      · exact same.symm ▸ bit
      · exact agree j (Finset.mem_erase.mpr ⟨same,Finset.mem_univ _⟩)
    exact eq.symm ▸ vx
  · have value := (bool_neg_at bit).trans edge.1.symm
    have eq : z = y := by
      funext j
      by_cases same : j = i
      · exact same.symm ▸ value
      · exact (agree j (Finset.mem_erase.mpr ⟨same,Finset.mem_univ _⟩)).trans (edge.2 _ same).symm
    exact eq.symm ▸ vy
where
  bool_neg_at {b c : Bool} (h : b ≠ c) : b = !c := by cases b <;> cases c <;> simp_all

theorem autarky_rigidity_iff_edge_free {n : Nat} (wide : 2 ≤ n) {f : CNF (Fin n)} (full : FullRows f) :
    NoProperAutarky f ↔ EdgeFree (fun x => f.eval x = true) := by
  classical
  constructor
  · intro rigid x y i edge vx vy
    have safe := (autarky_iff_cylinder full (available_key wide i) x).mpr (erased_cylinder edge vx vy)
    have eq := rigid _ _ (available_key wide i) safe
    have bad : i ∉ Finset.univ.erase i := by simp
    exact bad (eq.symm ▸ Finset.mem_univ _)
  · intro independent keys a nonempty safe
    by_contra proper
    have existsGap : ∃ i, i ∉ keys := by
      by_contra all
      push Not at all
      exact proper (Finset.eq_univ_of_forall all)
    obtain ⟨i,gap⟩ := existsGap
    let b (j : Fin n) : Bool := if j = i then !a j else a j
    have edge : Adjacent a b i := ⟨by simp [b],fun j hj => by simp [b,hj]⟩
    have extension := (autarky_iff_cylinder full nonempty a).mp safe
    have similar (j : Fin n) (inKeys : j ∈ keys) : b j = a j := by
      have apart : j ≠ i := fun same => gap (same ▸ inKeys)
      simp [b,apart]
    exact independent a b i edge (extension a (fun _ _ => rfl)) (extension b similar)

def TotalExtension {n : Nat} (f : CNF (Fin (n+1))) : Prop :=
  ∀ x : Vector n,∃ b,f.eval (prepend b x) = true

theorem total_cnf_rigidity {n : Nat} (nonzero : 1 ≤ n) {f : CNF (Fin (n+1))}
    (full : FullRows f) (ext : TotalExtension f) :
    NoProperAutarky f ↔ ∃ k : Bool,∀ x : Vector n,∀ b,
      f.eval (prepend b x) = true ↔ b = (parity n x ^^ k) := by
  let r (x : Vector n) (b : Bool) := f.eval (prepend b x) = true
  have same : GateEdgeFree r ↔ EdgeFree (fun x => f.eval x = true) := by
    have func : (fun x => r (tail x) (x 0)) = fun x => f.eval x = true := by
      funext x
      simp only [r,prepend_rebuild]
    unfold GateEdgeFree
    rw [func]
  exact (autarky_rigidity_iff_edge_free (by omega) full).trans
    (same.symm.trans (total_gate_iff_parity r ext))

end CanonicalResidual.BooleanGateRigidity
