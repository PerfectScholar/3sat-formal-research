import ResidualConditionalHornGroupedAffineFixtureData
import ResidualConditionalHornGroupedParityControl
import ResidualConditionalHornGroupedAffineComparison

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (pin_holds)
open PhaseJoin.AffineClauseLearning (pin)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

private abbrev plan := Grouped.prepare raw
private abbrev facts := Grouped.close plan

private def offset (s : Bool) : Nat := if s then 0 else 9

private theorem source_gate {o : Nat} (which : o = 0 ∨ o = 9) {g : AffineCertificate.Gate}
    (present : g ∈ gates o) : AffineCertificate.equation g ∈ AffineCertificate.extract raw := by
  apply AffineCertificate.offered_of_rows
  intro r hr
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨g,?_ ,hr⟩
  rcases which with rfl | rfl
  · exact List.mem_append_left _ present
  · exact List.mem_append_right _ present

private theorem sum_gates {o : Nat} {a : Nat → Bool}
    (which : o = 0 ∨ o = 9) (valid : (AffineCertificate.extract raw).Holds a)
    (same : a (o+3) = a (o+6)) : a (o+8) = false := by
  let x (n : Nat) := a (o+n)
  have h0 : x 0 + x 1 + x 7 = false := by
    simpa [x,AffineCertificate.equation,AffineEquation.Holds,add_assoc] using
      valid _ (source_gate which (g := (o,o+1,o+7,false)) List.mem_cons_self)
  have h1 : x 7 + x 2 + x 8 = false := by
    simpa [x,AffineCertificate.equation,AffineEquation.Holds,add_assoc] using
      valid _ (source_gate which (g := (o+7,o+2,o+8,false)) (by simp [gates]))
  have h2 : x 0 + x 3 + x 4 = false := by
    simpa [x,AffineCertificate.equation,AffineEquation.Holds,add_assoc] using
      valid _ (source_gate which (g := (o,o+3,o+4,false)) (by simp [gates]))
  have h3 : x 1 + x 6 + x 5 = false := by
    simpa [x,AffineCertificate.equation,AffineEquation.Holds,add_assoc] using
      valid _ (source_gate which (g := (o+1,o+6,o+5,false)) (by simp [gates]))
  have h4 : x 2 + x 4 + x 5 = false := by
    simpa [x,AffineCertificate.equation,AffineEquation.Holds,add_assoc] using
      valid _ (source_gate which (g := (o+2,o+4,o+5,false)) (by simp [gates]))
  have cancellation (b : Bool) : b + b = false := by cases b <;> rfl
  have zeroPlus (b : Bool) : false + b = b := by cases b <;> rfl
  have same' : x 3 = x 6 := same
  have together : x 3 + x 6 + x 8 = false := calc
    x 3 + x 6 + x 8 =
      (x 0+x 0) + ((x 1+x 1) + ((x 2+x 2) + ((x 4+x 4) + ((x 5+x 5) + ((x 7+x 7) +
        (x 3+x 6+x 8)))))) := by simp only [cancellation,zeroPlus]
    _ = (x 0+x 1+x 7) + (x 7+x 2+x 8) + (x 0+x 3+x 4) + (x 1+x 6+x 5) + (x 2+x 4+x 5) := by ac_rfl
    _ = false := by simp only [h0,h1,h2,h3,h4,zeroPlus]
  rwa [← same',cancellation,zeroPlus] at together

private theorem contains_var {f : Rows} {r : Row} {l : Lit} (hr : r ∈ f) (hl : l ∈ r) : l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩

private theorem alias_in_hull {f : Rows} {u v : Nat} (shape : ∀ r ∈ f,r.length ≤ 2)
    (left : [(u,false),(v,true)] ∈ f) (right : [(u,true),(v,false)] ∈ f) :
    (⟨[u,v],false⟩ : AffineEquation Nat) ∈ AffineFrameConsequences.hull f := by
  apply (AffineFrameConsequences.hull_iff shape _).mpr
  refine ⟨by simp,?_,?_⟩
  · have hu := contains_var left (show (u,false) ∈ [(u,false),(v,true)] from by simp)
    have hv := contains_var left (show (v,true) ∈ [(u,false),(v,true)] from by simp)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    exact ht.elim (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hv)
  · intro a model
    have all := (CNF.eval_eq_true_iff ..).mp model
    have yes : a u = false ∨ a v = true := by
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using all _ left
    have also : a u = true ∨ a v = false := by
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using all _ right
    cases x : a u <;> cases y : a v <;>
      simp [AffineEquation.Holds,Bool.add_eq_xor,x,y] at yes also ⊢

private theorem pin_in_hull {f : Rows} {l : Lit} (shape : ∀ r ∈ f,r.length ≤ 2) (unit : [l] ∈ f) :
    pin l ∈ AffineFrameConsequences.hull f := by
  apply (AffineFrameConsequences.hull_iff shape _).mpr
  refine ⟨by simp [pin],?_,?_⟩
  · intro v used
    have same : v = l.1 := by simpa [pin] using used
    exact same.symm ▸ contains_var unit List.mem_cons_self
  · intro a model
    apply (pin_holds ..).mpr
    obtain ⟨p,hp,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model [l] unit)
    obtain rfl := List.mem_singleton.mp hp
    exact on

private theorem head_present (s : Bool) : head s ∈ heads (layouts raw) := by
  have used : head s ++ [port s] ∈ raw := by cases s <;> simp [raw,head,port]
  exact head_offered used

private theorem port_forced (s : Bool) : port s ∈ pins (layouts raw) (head s) := by
  have used : head s ++ [port s] ∈ raw := by cases s <;> simp [raw,head,port]
  exact tail_offered used

private theorem binary_seed {r : Row} (used : r ∈ seeds) (narrow : r.length ≤ 2) : r ∈ facts :=
  Grouped.seed_in_close (List.mem_filter.mpr ⟨List.mem_append_right _ used,decide_eq_true narrow⟩)

private theorem facts_width : ∀ r ∈ facts,r.length ≤ 2 :=
  Grouped.after_width raw plan.2.2.length

attribute [local irreducible] Grouped.close Grouped.prepare AffineCertificate.extract AffineFrameConsequences.hull in
theorem mixed_group_rejects (s : Bool) :
    checks ((assemble raw).1,(assemble raw).2.1) (group raw (layouts raw) (head s)) = true := by
  let g := group raw (layouts raw) (head s)
  let body := g.2 ++ facts
  have shape : ∀ r ∈ body,r.length ≤ 2 := fun r used =>
    (List.mem_append.mp used).elim (cofactor_width raw _ r) (facts_width r)
  let o := offset s
  have side : o = 0 ∨ o = 9 := by cases s <;> simp [o,offset]
  have left : [(o+3,false),(o+6,true)] ∈ body := by
    apply List.mem_append_right
    exact binary_seed (by cases s <;> simp [o,offset,seeds,link]) (by simp)
  have right : [(o+3,true),(o+6,false)] ∈ body := by
    apply List.mem_append_right
    exact binary_seed (by cases s <;> simp [o,offset,seeds,link]) (by simp)
  have unit : [port s] ∈ body :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (port_forced s)))
  change !XORSAT.solve (joint (AffineCertificate.extract raw,body)) = true
  rw [Bool.not_eq_true']
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨a,models⟩ := (XORSAT.solve_eq_true_iff _).mp yes
  have jointModels : ((AffineCertificate.extract raw) ++ AffineFrameConsequences.hull body).Holds a := models
  obtain ⟨aff,info⟩ := (holds_append (AffineCertificate.extract raw) (AffineFrameConsequences.hull body) a).mp jointModels
  have eqn := info _ (alias_in_hull (f := body) shape left right)
  have equalBits : a (o+3) = a (o+6) := by
    have packed : a (o+3) + a (o+6) = false := by simpa [AffineEquation.Holds] using eqn
    cases h₁ : a (o+3) <;> cases h₂ : a (o+6) <;>
      simp [h₁,h₂,Bool.add_eq_xor] at packed ⊢
  have off := sum_gates side aff equalBits
  have on := (pin_holds ..).mp (info _ (pin_in_hull (f := body) shape unit))
  have value : port s = (o+8,true) := by cases s <;> rfl
  rw [value] at on
  exact Bool.false_ne_true (off.symm.trans on)

theorem both_heads_learned (s : Bool) : head s ∈ learn (assemble raw) :=
  inserts (head_present s) (mixed_group_rejects s)

theorem mixed_refutes : attempt raw = some false := by
  have width : raw.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  have no : TwoSAT.solve (updated (assemble raw)) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    have all := (CNF.eval_eq_true_iff ..).mp model
    have short0 : [(19,false)] ∈ (assemble raw).2.1 := binary_seed (by decide) (by decide)
    have short1 : [(20,false)] ∈ (assemble raw).2.1 := binary_seed (by decide) (by decide)
    have pos := all _ (List.mem_append_right _ (both_heads_learned true))
    have neg := all _ (List.mem_append_right _ (both_heads_learned false))
    have no0 := all _ (List.mem_append_left _ short0)
    have no1 := all _ (List.mem_append_left _ short1)
    have h₀ : a 19 = false := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using no0
    have h₁ : a 20 = false := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using no1
    have one : a 18 = true := by simpa [head,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀] using pos
    have zero : a 18 = false := by simpa [head,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₁] using neg
    exact Bool.false_ne_true (zero.symm.trans one)
  unfold attempt report
  rw [ite_eq_left width,ite_eq_left global_affine_still_consistent]
  unfold finish
  rw [ite_eq_right (fun yes => Bool.false_ne_true (no.symm.trans yes))]

theorem closes_k33 :
    attempt Grouped.ParityControl.formula = some false := by
  have width : Grouped.ParityControl.formula.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  have decoded (g : AffineCertificate.Gate) :
      AffineCertificate.rows g = ProjectionWidth.K33Parity.rows g := by
    rcases g with ⟨x,y,z,b⟩
    cases b <;> rfl
  have no : AffineCertificate.reject Grouped.ParityControl.formula = true := by
    apply AffineCertificate.reject_of_rows (gs := ProjectionWidth.K33Parity.vertices)
    · intro g present row used
      rw [decoded g] at used
      exact List.mem_flatMap.mpr ⟨g,present,used⟩
    · rintro ⟨a,ha⟩
      apply ProjectionWidth.K33Parity.unsatisfiable
      refine ⟨a,(CNF.eval_flatMap_eq_true_iff ..).mpr ?_⟩
      intro g present
      rw [← decoded g]
      exact (AffineCertificate.rows_equation a g).mpr (ha _ (List.mem_map_of_mem present))
  have none : XORSAT.solve (AffineCertificate.extract Grouped.ParityControl.formula) = false := by
    simpa [AffineCertificate.reject] using no
  have combined : XORSAT.solve (joint (AffineCertificate.extract Grouped.ParityControl.formula, [])) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,packed⟩ := (XORSAT.solve_eq_true_iff _).mp yes
    have full : ((AffineCertificate.extract Grouped.ParityControl.formula) ++
        AffineFrameConsequences.hull []).Holds a := packed
    have part := ((holds_append ..).mp full).1
    exact Bool.false_ne_true (none.symm.trans ((XORSAT.solve_eq_true_iff _).mpr ⟨a,part⟩))
  simp [attempt,width,report,assemble,Grouped.ParityControl.parity_close_empty,combined]

#print axioms mixed_group_rejects
#print axioms both_heads_learned
#print axioms mixed_refutes
#print axioms closes_k33

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Controls
