import ResidualScopeGuardAnchorOrderNative

/-! An unforced reference determines the polarity of every other unforced anchor. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorPolarity

open Cslib.Logic.PL
open GuardAnchorChain (Lit)
open GuardAnchorOrder (Precedes TotalOn precedes precedes_exact)
open ProjectionWidth.Unate (flip eval_flip)

abbrev Input := CNF Nat × List Nat

def Comparable (b : CNF Nat) (l r : Lit) : Prop := Precedes b l r ∨ Precedes b r l

def comparable (b : CNF Nat) (l r : Lit) : Bool := precedes b l r || precedes b r l

def Fixed (b : CNF Nat) (v : Nat) : Prop := ∃ bit : Bool, ∀ a, b.eval a = true → a v = bit

def fixed (b : CNF Nat) (v : Nat) : Bool := comparable b (v,true) (v,false)

def reference (p : Input) : Option Nat := p.2.find? fun v => !fixed p.1 v

def sign (b : CNF Nat) (ref : Option Nat) (v : Nat) : Bool :=
  ref.elim true (fun u => comparable b (u,true) (v,true))

def signed (ns : List Nat) (s : Nat → Bool) : Clause Nat := ns.map fun v => (v,s v)

def orient (p : Input) : Clause Nat := signed p.2 (sign p.1 (reference p))

def Orientable (p : Input) : Prop := ∃ s : Nat → Bool, TotalOn p.1 (signed p.2 s)

def solve (p : Input) : Option Bool := GuardAnchorOrder.solve (p.1,orient (GuardFactor.frame p.1,p.2))

def solveAll (f : CNF Nat) : Option Bool := solve (f,f.distinctVars)

theorem comparable_exact {b : CNF Nat} (width : ∀ r ∈ b, r.length ≤ 2) (l r : Lit) :
    comparable b l r = true ↔ Comparable b l r := by
  rw [comparable,Bool.or_eq_true,precedes_exact width,precedes_exact width]
  rfl

theorem fixed_exact {b : CNF Nat} (width : ∀ r ∈ b, r.length ≤ 2) (v : Nat) :
    fixed b v = true ↔ Fixed b v := by
  rw [fixed,comparable_exact width]
  constructor
  · rintro (forward | backward)
    · refine ⟨false,fun a ha => ?_⟩
      cases bit : a v
      · rfl
      · have := forward a ha (by simp [Literal.eval,bit])
        simp [Literal.eval,bit] at this
    · refine ⟨true,fun a ha => ?_⟩
      cases bit : a v
      · have := backward a ha (by simp [Literal.eval,bit])
        simp [Literal.eval,bit] at this
      · rfl
  · rintro ⟨bit,always⟩
    cases bit
    · exact Or.inl (fun a ha yes => by simp [Literal.eval,always a ha] at yes)
    · exact Or.inr (fun a ha yes => by simp [Literal.eval,always a ha] at yes)

private theorem fixed_of_literal {b : CNF Nat} {l : Lit} {bit : Bool}
    (always : ∀ a, b.eval a = true → l.eval a = bit) : Fixed b l.1 := by
  refine ⟨if bit then l.2 else !l.2,fun a ha => ?_⟩
  have enforced := always a ha
  rcases l with ⟨v,s⟩
  cases s <;> cases bit <;> cases h : a v <;> simp_all [Literal.eval]

theorem fixed_comparable {b : CNF Nat} {l r : Lit} (h : Fixed b l.1) : Comparable b l r := by
  obtain ⟨value,known⟩ := h
  by_cases yes : value = l.2
  · exact Or.inr (fun a ha _ => beq_iff_eq.mpr ((known a ha).trans yes))
  · exact Or.inl (fun a ha hit => (yes ((known a ha).symm.trans (beq_iff_eq.mp hit))).elim)

theorem comparable_compl (b : CNF Nat) (l r : Lit) :
    Comparable b (flip l) (flip r) ↔ Comparable b l r := by
  have contra (u v : Lit) : Precedes b (flip u) (flip v) ↔ Precedes b v u := by
    constructor
    · intro h a ha hv
      cases hu : u.eval a
      · have bad := h a ha (by rw [eval_flip,hu,Bool.not_false])
        rw [eval_flip,hv] at bad
        contradiction
      · rfl
    · intro h a ha hu
      rw [eval_flip] at hu ⊢
      cases hv : v.eval a
      · rfl
      · rw [h a ha hv] at hu
        contradiction
  simp only [Comparable,contra,or_comm]

/-- If both orientations of the other endpoint are comparable to the reference,
    at least one endpoint is fixed by the binary background. -/
theorem both_forces_endpoint {b : CNF Nat} {l r : Lit}
    (pos : Comparable b l r) (neg : Comparable b l (flip r)) : Fixed b l.1 ∨ Fixed b r.1 := by
  rcases pos with lr | rl <;> rcases neg with ln | nl
  · apply Or.inl
    apply fixed_of_literal (bit := false)
    intro a model
    cases h : l.eval a
    · rfl
    · have bad := ln a model h
      rw [eval_flip,lr a model h] at bad
      contradiction
  · apply Or.inr
    apply fixed_of_literal (bit := true)
    intro a model
    cases h : r.eval a
    · have bad := lr a model (nl a model (by rw [eval_flip,h,Bool.not_false]))
      rw [h] at bad
      contradiction
    · rfl
  · apply Or.inr
    apply fixed_of_literal (bit := false)
    intro a model
    cases h : r.eval a
    · rfl
    · have bad := ln a model (rl a model h)
      rw [eval_flip,h] at bad
      contradiction
  · apply Or.inl
    apply fixed_of_literal (bit := true)
    intro a model
    cases h : r.eval a
    · exact nl a model (by rw [eval_flip,h,Bool.not_false])
    · exact rl a model h

theorem forced_sign_relative_to_reference {b : CNF Nat} (width : ∀ r ∈ b, r.length ≤ 2)
    {u v : Nat} (notU : ¬ Fixed b u) (notV : ¬ Fixed b v) {s : Bool}
    (valid : Comparable b (u,true) (v,s)) : comparable b (u,true) (v,true) = s := by
  cases s with
  | true => exact (comparable_exact width _ _).mpr valid
  | false =>
    apply Bool.eq_false_iff.mpr
    intro wrong
    have both := both_forces_endpoint ((comparable_exact width _ _).mp wrong)
      (show Comparable b (u,true) (flip (v,true)) from valid)
    exact both.elim notU notV

theorem signed_names (ns : List Nat) (s : Nat → Bool) : (signed ns s).map Prod.fst = ns := by
  simp [signed,List.map_map,Function.comp_def]

private theorem total_iff (b : CNF Nat) (ns : List Nat) (s : Nat → Bool) :
    TotalOn b (signed ns s) ↔ ∀ u ∈ ns, ∀ v ∈ ns, Comparable b (u,s u) (v,s v) := by
  constructor
  · intro h u hu v hv
    exact h _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem hv)
  · intro h l hl r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact h u hu v hv

theorem relative_sign {b : CNF Nat} (width : ∀ r ∈ b, r.length ≤ 2)
    {ns : List Nat} {s : Nat → Bool} (allowed : TotalOn b (signed ns s))
    {u v : Nat} (hu : u ∈ ns) (hv : v ∈ ns) (uFree : ¬ Fixed b u) (vFree : ¬ Fixed b v) :
    comparable b (u,true) (v,true) = (s v == s u) := by
  have known := (total_iff ..).mp allowed u hu v hv
  cases anchor : s u with
  | true =>
    rw [anchor] at known
    simpa using forced_sign_relative_to_reference width uFree vFree known
  | false =>
    have flipped := (comparable_compl b (u,s u) (v,s v)).mpr known
    have normalized : Comparable b (u,true) (v,!s v) := by
      simpa [ProjectionWidth.Unate.flip,anchor] using flipped
    simpa using forced_sign_relative_to_reference width uFree vFree normalized

theorem orientations_agree_relatively {b : CNF Nat} (width : ∀ r ∈ b, r.length ≤ 2)
    {ns : List Nat} {s t : Nat → Bool} (first : TotalOn b (signed ns s)) (second : TotalOn b (signed ns t))
    {u v : Nat} (hu : u ∈ ns) (hv : v ∈ ns) (uFree : ¬ Fixed b u) (vFree : ¬ Fixed b v) :
    (s v == s u) = (t v == t u) :=
  (relative_sign width first hu hv uFree vFree).symm.trans (relative_sign width second hu hv uFree vFree)

private theorem choose_reference_sign {b : CNF Nat} {ns : List Nat} {u : Nat} (possible : Orientable (b,ns)) :
    ∃ s : Nat → Bool, s u = true ∧ TotalOn b (signed ns s) := by
  obtain ⟨s,allowed⟩ := possible
  cases h : s u
  · refine ⟨fun v => !s v,by simp [h],(total_iff ..).mpr ?_⟩
    intro v hv w hw
    exact (comparable_compl b (v,s v) (w,s w)).mpr ((total_iff ..).mp allowed v hv w hw)
  · exact ⟨s,h,allowed⟩

theorem orientable_restrict {b : CNF Nat} {ns small : List Nat} (covered : small ⊆ ns)
    (possible : Orientable (b,ns)) : Orientable (b,small) := by
  obtain ⟨s,total⟩ := possible
  refine ⟨s,(total_iff ..).mpr ?_⟩
  intro v hv w hw
  exact (total_iff ..).mp total v (covered hv) w (covered hw)

theorem orient_from_triples {p : Input} (width : ∀ r ∈ p.1, r.length ≤ 2)
    (available : ∀ u ∈ p.2, ∀ v ∈ p.2, ∀ w ∈ p.2, Orientable (p.1,[u,v,w])) :
    TotalOn p.1 (orient p) := by
  apply (total_iff ..).mpr
  intro v hv w hw
  by_cases vFixed : Fixed p.1 v
  · exact fixed_comparable vFixed
  by_cases wFixed : Fixed p.1 w
  · exact (fixed_comparable (r := (v,sign p.1 (reference p) v)) wFixed).symm
  cases found : reference p with
  | none =>
    have no := List.find?_eq_none.mp found v hv
    have yes : fixed p.1 v = true := by
      cases bit : fixed p.1 v
      · exact (no (by simp [bit])).elim
      · rfl
    exact (vFixed ((fixed_exact width v).mp yes)).elim
  | some u =>
    have on : u ∈ p.2 := List.mem_of_find?_eq_some found
    have bit : (!(fixed p.1 u)) = true := List.find?_some (p := fun v : Nat => !(fixed p.1 v)) found
    have uFree : ¬ Fixed p.1 u := fun h => by simp [(fixed_exact width u).mpr h] at bit
    obtain ⟨s,hu,all⟩ := choose_reference_sign (u := u) (available u on v hv w hw)
    have anchor (x : Nat) (hx : x ∈ [u,v,w]) : Comparable p.1 (u,true) (x,s x) := by
      simpa only [hu] using (total_iff ..).mp all u (by simp) x hx
    have sv := forced_sign_relative_to_reference width uFree vFixed (anchor v (by simp))
    have sw := forced_sign_relative_to_reference width uFree wFixed (anchor w (by simp))
    simpa only [found,sign,Option.elim_some,sv,sw] using (total_iff ..).mp all v (by simp) w (by simp)

theorem orientable_iff_triples {p : Input} (width : ∀ r ∈ p.1, r.length ≤ 2) :
    Orientable p ↔ ∀ u ∈ p.2, ∀ v ∈ p.2, ∀ w ∈ p.2, Orientable (p.1,[u,v,w]) := by
  constructor
  · intro global u hu v hv w hw
    apply orientable_restrict (ns := p.2) _ global
    simp [List.subset_def,hu,hv,hw]
  · exact fun small => ⟨sign p.1 (reference p),orient_from_triples width small⟩

theorem orient_exact {p : Input} (width : ∀ r ∈ p.1, r.length ≤ 2) : TotalOn p.1 (orient p) ↔ Orientable p :=
  ⟨fun h => ⟨sign p.1 (reference p),h⟩,fun h => orient_from_triples width ((orientable_iff_triples width).mp h)⟩

theorem solve_exact {p : Input} {b : Bool} (found : solve p = some b) : b = true ↔ p.1.Satisfiable :=
  GuardAnchorOrder.solve_exact (p := (p.1,orient (GuardFactor.frame p.1,p.2))) found

theorem solve_ready (p : Input) : (solve p).isSome = true ↔
    GuardAnchorChain.covers (p.1,signed p.2 (fun _ => true)) = true ∧ Orientable (GuardFactor.frame p.1,p.2) := by
  have width : ∀ r ∈ GuardFactor.frame p.1, r.length ≤ 2 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  rw [solve,GuardAnchorOrder.solve_ready,orient_exact (p := (GuardFactor.frame p.1,p.2)) width]
  simp only [GuardAnchorChain.covers,orient,signed_names]

theorem solveAll_exact {f : CNF Nat} {b : Bool} (found : solveAll f = some b) : b = true ↔ f.Satisfiable :=
  solve_exact (p := (f,f.distinctVars)) found

theorem solveAll_ready {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    (solveAll f).isSome = true ↔ Orientable (GuardFactor.frame f,f.distinctVars) := by
  rw [solveAll,solve_ready]
  have cover : GuardAnchorChain.covers (f,signed f.distinctVars (fun _ => true)) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    by_cases short : r.length ≤ 2
    · simp [GuardFactor.short,short]
    · have len := width r hr
      have nonempty : r ≠ [] := fun eq => short (by simp [eq])
      obtain ⟨l,live⟩ := List.exists_mem_of_ne_nil r nonempty
      have name : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,live⟩)
      simp only [GuardFactor.short,short,decide_false,Bool.false_or,len,decide_true,Bool.true_and,signed_names]
      exact List.any_eq_true.mpr ⟨l,live,List.contains_iff_mem.mpr name⟩
  simp [cover]

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorPolarity
