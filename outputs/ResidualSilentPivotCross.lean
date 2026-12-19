import ResidualSilentPivot

namespace CanonicalResidual.SilentPivot

open Cslib.Logic.PL
open SignedPropagationSubstitution (Substitution signedValue rename)

set_option maxHeartbeats 650000

def Cross (f : CNF Nat) (v : Nat) : Prop :=
  ∀ b : Bool, ∀ r ∈ f, ∀ q ∈ f, (v,b) ∈ r → (v,!b) ∈ q →
    ∃ l ∈ r,l.1 ≠ v ∧ l.negate ∈ q

theorem cross_restrict {g f : CNF Nat} (sub : g ⊆ f) {v : Nat} (ready : Cross f v) : Cross g v :=
  fun b r hr q hq => ready b r (sub hr) q (sub hq)

theorem cross_safe {f : CNF Nat} {v : Nat} (ready : Cross f v) : safe f v = true := by
  simp only [safe,List.all_eq_true]
  intro l hl q hq
  obtain ⟨r,hr,pos,_,rfl⟩ := fragments_mem.mp hl
  obtain ⟨s,hs,neg,_,rfl⟩ := fragments_mem.mp hq
  obtain ⟨t,seen,away,opposite⟩ := ready true r hr s hs pos neg
  apply (taut_iff _).mpr
  refine ⟨t,List.mem_toFinset.mpr (List.mem_append_left _ ?_),List.mem_toFinset.mpr (List.mem_append_right _ ?_)⟩
  · exact List.mem_filter.mpr ⟨seen,by simpa using away⟩
  · exact List.mem_filter.mpr ⟨opposite,by simpa [Std.Sat.Literal.negate] using away⟩

def mappedRow (s : Substitution Nat) (r : Clause Nat) : Clause Nat :=
  r.reverse.map (SignedPropagationSubstitution.rename s)

theorem mem_mappedRow {s : Substitution Nat} {r : Clause Nat} {l : Literal Nat} :
    l ∈ mappedRow s r ↔ ∃ p ∈ r,SignedPropagationSubstitution.rename s p = l := by
  simp only [mappedRow,List.mem_map,List.mem_reverse]

private theorem rename_negate (s : Substitution Nat) (p : Literal Nat) :
    SignedPropagationSubstitution.rename s p.negate = (SignedPropagationSubstitution.rename s p).negate := by
  obtain ⟨v,b⟩ := p
  cases b <;> cases h : (s v).2 <;> simp [SignedPropagationSubstitution.rename,signedValue,Std.Sat.Literal.negate,h]

private theorem signed_complement (b flip : Bool) : signedValue (!b) flip = !(signedValue b flip) := by
  cases b <;> cases flip <;> rfl

private theorem signed_twice (b flip : Bool) : signedValue (signedValue b flip) flip = b := by
  cases b <;> cases flip <;> rfl

private theorem literal_live {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ f) (hl : l ∈ r) :
    l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

private theorem pull_signed {s : Substitution Nat} {f : CNF Nat} {v : Nat} {r : Clause Nat}
    (injective : ∀ {x y}, x ∈ f.vars → y ∈ f.vars → (s x).1 = (s y).1 → x = y)
    (hv : v ∈ f.vars) (hr : r ∈ f) (b : Bool) (seen : ((s v).1,b) ∈ mappedRow s r) :
    (v,signedValue b (s v).2) ∈ r := by
  obtain ⟨⟨x,c⟩,hc,mapped⟩ := mem_mappedRow.mp seen
  have names := congrArg Prod.fst mapped
  have same := injective (literal_live hr hc) hv names
  change x = v at same
  subst x
  have sign := congrArg Prod.snd mapped
  change signedValue c (s v).2 = b at sign
  rw [← sign,signed_twice]
  exact hc

theorem cross_mapped {s : Substitution Nat} {f g : CNF Nat} {v : Nat}
    (source : ∀ r ∈ g, ∃ old ∈ f,mappedRow s old = r)
    (injective : ∀ {x y}, x ∈ f.vars → y ∈ f.vars → (s x).1 = (s y).1 → x = y)
    (hv : v ∈ f.vars) (ready : Cross f v) : Cross g (s v).1 := by
  intro b r hr q hq loc opposite
  obtain ⟨before,hBefore,rfl⟩ := source r hr
  obtain ⟨other,hOther,rfl⟩ := source q hq
  have yes := pull_signed injective hv hBefore b loc
  have no := pull_signed injective hv hOther (!b) opposite
  rw [signed_complement] at no
  obtain ⟨l,hl,away,also⟩ := ready _ before hBefore other hOther yes no
  refine ⟨SignedPropagationSubstitution.rename s l,mem_mappedRow.mpr ⟨l,hl,rfl⟩,?_,?_⟩
  · intro eq
    exact away (injective (literal_live hBefore hl) hv eq)
  · rw [← rename_negate]
    exact mem_mappedRow.mpr ⟨l.negate,also,rfl⟩

theorem candidate_erases_lane {s : Substitution Nat} {f g : CNF Nat} {v : Nat} {r : Clause Nat}
    (source : ∀ row ∈ g, ∃ old ∈ f,mappedRow s old = row)
    (injective : ∀ {x y}, x ∈ f.vars → y ∈ f.vars → (s x).1 = (s y).1 → x = y)
    (hv : v ∈ f.vars) (ready : Cross f v) (seen : r ∈ g) {b : Bool} (used : ((s v).1,b) ∈ r) :
    r ∉ step g := by
  have valid : (s v).1 ∈ candidates g := mem_candidates.mpr
    ⟨literal_live (l := ((s v).1,b)) seen used,cross_safe (cross_mapped source injective hv ready)⟩
  intro kept
  exact (UniformAutarky.mem_erase.mp kept).2 ((s v).1,b) used (List.mem_toFinset.mpr valid)

end CanonicalResidual.SilentPivot
