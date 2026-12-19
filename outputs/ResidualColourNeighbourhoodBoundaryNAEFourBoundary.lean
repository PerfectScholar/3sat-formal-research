import ResidualColourNeighbourhoodBoundaryNAEThreeBoundaryNative
import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarky

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence.PrefixAutarky (mix_congr)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

abbrev Ports := Fin 4 → Bool

def tuple (a b c d : Bool) (i : Fin 4) : Bool :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem ports_cases (p : Ports) : ∃ a b c d, p = tuple a b c d := by
  refine ⟨p 0,p 1,p 2,p 3,?_⟩
  funext i
  fin_cases i <;> rfl

def even (p : Ports) : Bool := !((p 0 ^^ p 1) ^^ (p 2 ^^ p 3))

def relative (p : Ports) : Bool × Bool := (p 0 ^^ p 1,p 0 ^^ p 2)

def parityPorts (s : Bool × Bool) (anchor : Bool) : Ports :=
  tuple anchor (anchor ^^ s.1) (anchor ^^ s.2) (anchor ^^ s.1 ^^ s.2)

theorem even_as_phase (p : Ports) (valid : even p = true) : p = parityPorts (relative p) (p 0) := by
  obtain ⟨a,b,c,d,rfl⟩ := ports_cases p
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | simp [even,tuple] at valid

def orient (p : Ports) (flip : Bool) : Ports := fun i => p i ^^ flip

def one (p : Ports) (u : Bool) (v : Nat) : Bool :=
  if h : v < 4 then p ⟨v,h⟩ else u

def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def majorPorts (p q r : Ports) : Ports := fun i => majority (p i) (q i) (r i)

def majorAssign (p q r : Nat → Bool) : Nat → Bool := fun i => majority (p i) (q i) (r i)

private theorem majority_first (b c : Bool) : majority b b c = b := by cases b <;> cases c <;> rfl
private theorem majority_middle (b c : Bool) : majority b c b = b := by cases b <;> cases c <;> rfl
private theorem majority_last (b c : Bool) : majority c b b = b := by cases b <;> cases c <;> rfl

private theorem literal_majority (a b c : Nat → Bool) (l : Lit) :
    l.eval (majorAssign a b c) = majority (l.eval a) (l.eval b) (l.eval c) := by
  obtain ⟨v,s⟩ := l
  cases s <;> cases ha : a v <;> cases hb : b v <;> cases hc : c v <;>
    simp [Literal.eval,majorAssign,majority,ha,hb,hc]

private theorem values_iff (a : Nat → Bool) (r : Row) :
    Mix a r ↔ ∀ b : Bool, ∃ l ∈ r,l.eval a = b := by
  have yes : r.eval a = true ↔ ∃ l ∈ r,l.eval a = true := by
    simpa only [Literal.eval,beq_iff_eq] using Clause.eval_eq_true_iff a r
  have no : r.eval (fun x => !(a x)) = true ↔ ∃ l ∈ r,l.eval a = false := by
    rw [Clause.eval_eq_true_iff]
    refine exists_congr (fun l => and_congr_right (fun _ => ?_))
    obtain ⟨v,s⟩ := l
    cases s <;> cases h : a v <;> simp [Literal.eval,h]
  rw [Mix,yes,no]
  exact ⟨fun ⟨t,f⟩ b => by cases b <;> assumption,fun h => ⟨h true,h false⟩⟩

private theorem short_majority {r : Row} (short : r.length ≤ 2) {a b c : Nat → Bool} {bit : Bool}
    (ha : ∃ l ∈ r,l.eval a = bit) (hb : ∃ l ∈ r,l.eval b = bit) (hc : ∃ l ∈ r,l.eval c = bit) :
    ∃ l ∈ r,l.eval (majorAssign a b c) = bit := by
  cases r with
  | nil => simp at ha
  | cons x tail =>
    cases tail with
    | nil =>
      obtain ⟨ax,bx,cx⟩ : x.eval a = bit ∧ x.eval b = bit ∧ x.eval c = bit := by
        simpa using And.intro ha (And.intro hb hc)
      exact ⟨x,by simp,by simp only [literal_majority,ax,bx,cx,majority_first]⟩
    | cons y tail =>
      have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using short)
      subst tail
      rcases (by simpa using ha : x.eval a = bit ∨ y.eval a = bit) with ax | ay
      · rcases (by simpa using hb : x.eval b = bit ∨ y.eval b = bit) with bx | by'
        · exact ⟨x,by simp,by simp only [literal_majority,ax,bx,majority_first]⟩
        · rcases (by simpa using hc : x.eval c = bit ∨ y.eval c = bit) with cx | cy
          · exact ⟨x,by simp,by simp only [literal_majority,ax,cx,majority_middle]⟩
          · exact ⟨y,by simp,by simp only [literal_majority,by',cy,majority_last]⟩
      · rcases (by simpa using hb : x.eval b = bit ∨ y.eval b = bit) with bx | by'
        · rcases (by simpa using hc : x.eval c = bit ∨ y.eval c = bit) with cx | cy
          · exact ⟨x,by simp,by simp only [literal_majority,bx,cx,majority_last]⟩
          · exact ⟨y,by simp,by simp only [literal_majority,ay,cy,majority_middle]⟩
        · exact ⟨y,by simp,by simp only [literal_majority,ay,by',majority_first]⟩

theorem fixed_literal_majority {r : Row} (width : r.length ≤ 3) {l : Lit} (used : l ∈ r)
    {a b c : Nat → Bool} (ab : l.eval a = l.eval b) (ac : l.eval a = l.eval c)
    (ha : Mix a r) (hb : Mix b r) (hc : Mix c r) : Mix (majorAssign a b c) r := by
  have kept : l.eval (majorAssign a b c) = l.eval a := by
    rw [literal_majority,← ab,← ac,majority_first]
  have split (w : Lit) : w ∈ r ↔ w ∈ l :: r.erase l := (List.perm_cons_erase used).mem_iff
  have seek (v : Nat → Bool) (ok : Mix v r) (bit : Bool) (off : bit ≠ l.eval v) :
      ∃ w ∈ r.erase l,w.eval v = bit := by
    obtain ⟨w,seen,eq⟩ := (values_iff v r).mp ok bit
    refine ⟨w,?_,eq⟩
    rcases List.mem_cons.mp ((split w).mp seen) with rfl | yes
    · exact (off eq.symm).elim
    · exact yes
  apply (values_iff ..).mpr
  intro bit
  by_cases h : bit = l.eval a
  · exact ⟨l,used,kept.trans h.symm⟩
  · have size : (r.erase l).length ≤ 2 := by rw [List.length_erase_of_mem used]; omega
    obtain ⟨w,inRest,eq⟩ := short_majority size
      (seek a ha bit h) (seek b hb bit (by simpa only [← ab] using h))
      (seek c hc bit (by simpa only [← ac] using h))
    exact ⟨w,(split w).mpr (List.mem_cons_of_mem l inRest),eq⟩

private theorem even_flip (p : Ports) (i : Fin 4) :
    even (Function.update p i (!(p i))) = !(even p) := by
  obtain ⟨a,b,c,d,rfl⟩ := ports_cases p
  fin_cases i <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem complete_except (p : Ports) (i : Fin 4) :
    ∃ q : Ports, even q = true ∧ ∀ j, j ≠ i → q j = p j := by
  cases h : even p
  · exact ⟨Function.update p i (!(p i)),by simp [even_flip,h],
      fun j off => Function.update_of_ne off _ _⟩
  · exact ⟨p,h,fun _ _ => rfl⟩

private theorem missing_port {r : Row} (width : r.length ≤ 3) : ∃ i : Fin 4, i.val ∉ r.map Prod.fst := by
  by_contra no
  push Not at no
  have cover : List.range 4 ⊆ r.map Prod.fst := by
    intro v used
    exact no ⟨v,List.mem_range.mp used⟩
  have sz := (List.nodup_range (n := 4)).length_le_of_subset cover
  simp at sz
  omega

def Ternary (f : Formula) : Prop := ∀ r ∈ f, r.length ≤ 3

def RepresentsOne (f : Formula) (relation : Ports → Bool) : Prop :=
  ∀ p, relation p = true ↔ ∃ u : Bool, f.evalNAE (one p u) = true

theorem terminal_row_free {f : Formula} (fits : RepresentsOne f even) (a : Ports) (u : Bool)
    {r : Row} (listed : r ∈ f) (width : r.length ≤ 3) (terminals : ∀ l ∈ r,l.1 < 4) : Mix (one a u) r := by
  obtain ⟨i,absent⟩ := missing_port width
  obtain ⟨p,yes,agrees⟩ := complete_except a i
  obtain ⟨v,model⟩ := (fits p).mp yes
  apply (mix_congr (a := one p v) (b := one a u) ?_).mp ((models_iff ..).mp model r listed)
  intro l seen
  have bound := terminals l seen
  have off : (⟨l.1,bound⟩ : Fin 4) ≠ i := by
    intro eq
    have hit : l.1 ∈ r.map Prod.fst := List.mem_map.mpr ⟨l,seen,rfl⟩
    exact absent (congrArg Fin.val eq ▸ hit)
  simpa only [one,dite_eq_left bound] using agrees ⟨l.1,bound⟩ off

theorem fixed_fiber_majority {f : Formula} (width : Ternary f) (fits : RepresentsOne f even)
    {a b c : Ports} {u : Bool} (ha : f.evalNAE (one a u) = true)
    (hb : f.evalNAE (one b u) = true) (hc : f.evalNAE (one c u) = true) :
    f.evalNAE (one (majorPorts a b c) u) = true := by
  apply (models_iff ..).mpr
  intro r found
  by_cases aux : ∃ l ∈ r, 4 ≤ l.1
  · obtain ⟨l,used,off⟩ := aux
    have notPort : ¬l.1 < 4 := Nat.not_lt_of_ge off
    have ab : l.eval (one a u) = l.eval (one b u) := by simp [Literal.eval,one,notPort]
    have ac : l.eval (one a u) = l.eval (one c u) := by simp [Literal.eval,one,notPort]
    have merge : majorAssign (one a u) (one b u) (one c u) = one (majorPorts a b c) u := by
      funext x
      by_cases within : x < 4
      · simp [majorAssign,majorPorts,one,within]
      · simp [majorAssign,one,within,majority_first]
    rw [← merge]
    exact fixed_literal_majority (width r found) used ab ac
      ((models_iff ..).mp ha r found) ((models_iff ..).mp hb r found) ((models_iff ..).mp hc r found)
  · exact terminal_row_free fits _ _ found (width r found) (fun l used => by
      exact Nat.lt_of_not_ge (fun off => aux ⟨l,used,off⟩))

private theorem oriented_model {f : Formula} (fits : RepresentsOne f even) {p : Ports} (valid : even p = true) :
    ∃ flip : Bool, f.evalNAE (one (orient p flip) false) = true := by
  obtain ⟨u,model⟩ := (fits p).mp valid
  refine ⟨u,?_⟩
  cases u
  · have same : one (orient p false) false = one p false := by
      funext x
      by_cases h : x < 4 <;> simp [one,orient,h]
    exact same.symm ▸ model
  · have same : one (orient p true) false = fun x => !(one p true x) := by
      funext x
      by_cases h : x < 4 <;> simp [one,orient,h]
    rw [same]
    simpa using model

private def first : Ports := tuple false false false false
private def second : Ports := tuple false false true true
private def third : Ports := tuple false true false true

private theorem odd_majority (i j k : Bool × Bool) (a b c : Bool)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    even (majorPorts (parityPorts i a) (parityPorts j b) (parityPorts k c)) = false := by
  rcases i with ⟨i0,i1⟩
  rcases j with ⟨j0,j1⟩
  rcases k with ⟨k0,k1⟩
  cases i0 <;> cases i1 <;> cases j0 <;> cases j1 <;> cases k0 <;> cases k1 <;>
    first | exact (ij rfl).elim | exact (ik rfl).elim | exact (jk rfl).elim |
      (cases a <;> cases b <;> cases c <;> rfl)

/-- Fixing the auxiliary bit allows at most two distinct relative parity classes. -/
theorem fixed_fiber_no_three_classes {f : Formula} (width : Ternary f) (fits : RepresentsOne f even)
    {a b c : Ports} {u : Bool} (ha : f.evalNAE (one a u) = true) (hb : f.evalNAE (one b u) = true)
    (hc : f.evalNAE (one c u) = true) (ab : relative a ≠ relative b) (ac : relative a ≠ relative c)
    (bc : relative b ≠ relative c) : False := by
  have ea := even_as_phase a ((fits a).mpr ⟨u,ha⟩)
  have eb := even_as_phase b ((fits b).mpr ⟨u,hb⟩)
  have ec := even_as_phase c ((fits c).mpr ⟨u,hc⟩)
  have odd : even (majorPorts a b c) = false := by
    rw [ea,eb,ec]
    exact odd_majority (relative a) (relative b) (relative c) (a 0) (b 0) (c 0) ab ac bc
  have yes := fixed_fiber_majority width fits ha hb hc
  exact Bool.noConfusion (odd.symm.trans ((fits _).mpr ⟨u,yes⟩))

theorem parity_requires_two_aux (f : Formula) (width : Ternary f) : ¬ RepresentsOne f even := by
  intro fits
  obtain ⟨i,ha⟩ := oriented_model fits (p := first) rfl
  obtain ⟨j,hb⟩ := oriented_model fits (p := second) rfl
  obtain ⟨k,hc⟩ := oriented_model fits (p := third) rfl
  apply fixed_fiber_no_three_classes width fits ha hb hc
  · cases i <;> cases j <;> decide
  · cases i <;> cases k <;> decide
  · cases j <;> cases k <;> decide

def ProjectsOn (f : Formula) (relation : Ports → Bool) : Prop :=
  ∀ p, relation p = true ↔ ∃ a : Nat → Bool, (∀ i : Fin 4, a i.val = p i) ∧ f.evalNAE a = true

theorem one_scope_projection {f : Formula} {relation : Ports → Bool} {v : Nat}
    (scope : ∀ x ∈ f.vars, x < 4 ∨ x = v) (projects : ProjectsOn f relation) : RepresentsOne f relation := by
  intro p
  constructor
  · intro yes
    obtain ⟨a,agrees,model⟩ := (projects p).mp yes
    refine ⟨a v,(CNF.evalNAE_congr (fun x used => ?_)).trans model⟩
    rcases scope x used with within | rfl
    · simp only [one,dite_eq_left within]
      exact (agrees ⟨x,within⟩).symm
    · by_cases within : x < 4
      · simp only [one,dite_eq_left within]
        exact (agrees ⟨x,within⟩).symm
      · simp [one,within]
  · rintro ⟨u,model⟩
    exact (projects p).mpr ⟨one p u,fun i => by simp [one,i.isLt],model⟩

theorem parity_requires_two_live_aux {f : Formula} (width : Ternary f) (projects : ProjectsOn f even) :
    ∃ x ∈ f.vars, ∃ y ∈ f.vars, 4 ≤ x ∧ 4 ≤ y ∧ x ≠ y := by
  by_contra no
  by_cases found : ∃ x ∈ f.vars, 4 ≤ x
  · obtain ⟨x,live,privateName⟩ := found
    have scope (y : Nat) (used : y ∈ f.vars) : y < 4 ∨ y = x := by
      by_cases small : y < 4
      · exact .inl small
      · exact .inr (Classical.byContradiction (fun diff => no ⟨x,live,y,used,privateName,by omega,Ne.symm diff⟩))
    exact parity_requires_two_aux f width (one_scope_projection scope projects)
  · have scope (y : Nat) (used : y ∈ f.vars) : y < 4 ∨ y = 4 :=
      .inl (Nat.lt_of_not_ge (fun high => found ⟨y,used,high⟩))
    exact parity_requires_two_aux f width (one_scope_projection scope projects)

#print axioms complete_except
#print axioms fixed_literal_majority
#print axioms terminal_row_free
#print axioms fixed_fiber_majority
#print axioms fixed_fiber_no_three_classes
#print axioms parity_requires_two_aux
#print axioms parity_requires_two_live_aux

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary
