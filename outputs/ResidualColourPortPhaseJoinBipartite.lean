import ResidualColourPortPhaseForceRun
import ResidualColourPortPhaseJoin

/-! Bipartite inputs leave every non-edge available in both phase orbits. -/
namespace CanonicalResidual.ColourApexFold.PortPhaseJoin.Bipartite

open PortPhaseForce (Realizes)

private theorem recolour {g : Graph} {base : Nat → Fin 2} (fit : Proper g base)
    (chosen : Nat → Bool) (independent : ∀ x ∈ g.1,∀ y ∈ g.1,adjacent g x y = true →
      ¬ (chosen x = true ∧ chosen y = true)) :
    Proper g (fun v => if chosen v then (2 : Fin 3) else (base v).castLE (by decide)) := by
  intro x hx y hy edge
  have hxlt : (base x).val < 2 := (base x).isLt
  have hylt : (base y).val < 2 := (base y).isLt
  cases a : chosen x <;> cases b : chosen y
  · simp only [a,b,Bool.false_eq_true,ite_false]
    intro same
    have values := congrArg (fun z : Fin 3 => z.val) same
    exact fit x hx y hy edge (Fin.ext values)
  · simp only [a,b,Bool.false_eq_true,ite_false,ite_true]
    intro same
    have eq := congrArg Fin.val same
    change (base x).val = 2 at eq
    omega
  · simp only [a,b,Bool.false_eq_true,ite_false,ite_true]
    intro same
    have eq := congrArg Fin.val same
    change 2 = (base y).val at eq
    omega
  · exact (independent x hx y hy edge ⟨a,b⟩).elim

theorem nonedge_realizes {g : Graph} {e : Edge} (paint : Colourable g 2)
    (apart : e.1 ≠ e.2) (missing : adjacent g e.1 e.2 = false) (same : Bool) :
    Realizes g e same := by
  obtain ⟨base,fit⟩ := paint
  let chosen (x : Nat) := (x == e.1) || (same && x == e.2)
  let f (x : Nat) : Fin 3 := if chosen x then 2 else (base x).castLE (by decide)
  have independent (x : Nat) (hx : x ∈ g.1) (y : Nat) (hy : y ∈ g.1)
      (edge : adjacent g x y = true) : ¬ (chosen x = true ∧ chosen y = true) := by
    rintro ⟨left,right⟩
    have marked {v : Nat} (h : chosen v = true) : v = e.1 ∨ v = e.2 := by
      rcases Bool.or_eq_true_iff.mp h with one | two
      · exact .inl (beq_iff_eq.mp one)
      · exact .inr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp two).2)
    rcases marked left with eq | eq <;> subst x <;> rcases marked right with eq | eq <;> subst y
    · exact fit _ hx _ hy edge rfl
    · exact Bool.false_ne_true (missing.symm.trans edge)
    · exact Bool.false_ne_true (missing.symm.trans ((adjacent_symm g _ _).trans edge))
    · exact fit _ hx _ hy edge rfl
  refine ⟨f,recolour fit chosen independent,?_⟩
  cases same
  · have first : f e.1 = 2 := by simp [f,chosen]
    have last : f e.2 = (base e.2).castLE (by decide) := by simp [f,chosen,apart.symm]
    rw [first,last]
    apply decide_eq_false_iff_not.mpr
    intro eq
    have v := congrArg Fin.val eq
    change 2 = (base e.2).val at v
    have valid := (base e.2).isLt
    omega
  · simp [f,chosen]

theorem previous_scan_none {g : Graph} (two : Colourable g 2) : PortPhaseForce.scan g = none := by
  cases h : PortPhaseForce.scan g with
  | none => rfl
  | some vote =>
    obtain ⟨used,decided⟩ := PortPhaseForce.scan_read h
    obtain ⟨_,_,lt,off⟩ := PairQuotient.mem_candidates.mp used
    exact (PortPhaseForce.at_pair_sound used decided (nonedge_realizes two lt.ne off vote.2)).elim

theorem previous_run_normalize {g : Graph} (two : Colourable g 2) :
    PortPhaseForce.run g = PairQuotient.normalize g := by
  have h := previous_scan_none ((PairQuotient.normalize_exact g 2).mpr two)
  have fixed : PortPhaseForce.step (PairQuotient.normalize g) = PairQuotient.normalize g := by
    simp [PortPhaseForce.step,h]
  exact Function.iterate_fixed fixed _

end CanonicalResidual.ColourApexFold.PortPhaseJoin.Bipartite
