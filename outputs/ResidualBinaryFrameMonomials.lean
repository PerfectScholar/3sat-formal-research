import ResidualScopeGuardImplicationTableNative

/-! Least models of feasible pin sets in a binary frame, measured from a common model. -/
namespace CanonicalResidual.BinaryFrameMonomials

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope

abbrev Monomial := List Nat
abbrev Polynomial := List Monomial
abbrev Assignment := Nat → Bool
abbrev Context := ((CNF Nat × GuardImplicationTable.Oracle) × List Nat) × List Nat

def flip (base : List Nat) (a : Assignment) (v : Nat) : Bool := base.contains v + a v

def bit (base : List Nat) (v : Nat) : Literal Nat := (v,!base.contains v)

def term (m : Monomial) (a : Assignment) : Bool := m.all a

def eval (p : Polynomial) (a : Assignment) : Bool := (p.map fun m => term m a).sum

def closure (c : Context) (m : Monomial) : Monomial :=
  c.2.filter fun v => m.any fun u => GuardImplicationTable.precedes c.1.1.2 (bit c.1.2 u) (bit c.1.2 v)

def key (c : Context) (m : Monomial) : Option Monomial :=
  let ns := closure c m
  if c.1.1.1.eval (flip c.1.2 ns.contains) then some ns else none

def keys (c : Context) (p : Polynomial) : Polynomial := p.filterMap (key c)

private theorem flip_bit (base : List Nat) (a : Assignment) (v : Nat) :
    (bit base v).eval (flip base a) = a v := by
  cases base.contains v <;> cases z : a v <;> simp [bit,flip,Literal.eval,z,Bool.add_eq_xor]

private theorem read_lit (base : List Nat) (a : Assignment) (l : Literal Nat) :
    l.eval (flip base a) = (l.eval base.contains + a l.1) := by
  rcases l with ⟨v,b⟩
  cases base.contains v <;> cases z : a v <;> cases b <;>
    simp [flip,Literal.eval,z,Bool.add_eq_xor]

variable {f : CNF Nat} {base names : List Nat}

abbrev ctx (f : CNF Nat) (base names : List Nat) : Context :=
  (((f,GuardImplicationTable.build f),base),names)

private def ImpliesChange (f : CNF Nat) (base : List Nat) (u v : Nat) : Prop :=
  ∀ a, f.eval (flip base a) = true → a u = true → a v = true

private theorem precedes_iff (width : ∀ r ∈ f, r.length ≤ 2) (u v : Nat) :
    GuardImplicationTable.precedes (GuardImplicationTable.build f) (bit base u) (bit base v) = true ↔
      ImpliesChange f base u v := by
  rw [GuardImplicationTable.precedes_exact width]
  unfold GuardAnchorOrder.Precedes ImpliesChange
  constructor
  · intro h a model pin
    simpa only [flip_bit] using h (flip base a) model (by simpa only [flip_bit] using pin)
  · intro h a model pin
    let lift (v : Nat) := base.contains v + a v
    have undo : flip base lift = a := by
      funext v
      cases base.contains v <;> cases j : a v <;> simp [flip,lift,j,Bool.add_eq_xor]
    have start : lift u = true := by simpa only [← flip_bit base lift u,undo] using pin
    simpa only [← flip_bit base lift v,undo] using h lift (by rwa [undo]) start

theorem closure_mem (width : ∀ r ∈ f, r.length ≤ 2) {m : Monomial} {v : Nat} :
    v ∈ closure (ctx f base names) m ↔ v ∈ names ∧ ∃ u ∈ m, ImpliesChange f base u v := by
  simp only [closure,List.mem_filter,List.any_eq_true]
  simp_rw [precedes_iff width]

private theorem seeds_inside (width : ∀ r ∈ f, r.length ≤ 2) {m : Monomial} (scope : m ⊆ names) :
    m ⊆ closure (ctx f base names) m :=
  fun v hv => (closure_mem width).mpr ⟨scope hv,v,hv,fun _ _ yes => yes⟩

private theorem forced_changes (width : ∀ r ∈ f, r.length ≤ 2) {m : Monomial} {a : Assignment}
    (model : f.eval (flip base a) = true) (seed : term m a = true) :
    ∀ v ∈ closure (ctx f base names) m, a v = true := by
  intro v hv
  obtain ⟨_,u,hu,imp⟩ := (closure_mem width).mp hv
  exact imp a model (List.all_eq_true.mp seed u hu)

private theorem closed_change (width : ∀ r ∈ f, r.length ≤ 2) {m : Monomial} {u v : Nat}
    (hit : u ∈ closure (ctx f base names) m) (named : v ∈ names) (imp : ImpliesChange f base u v) :
    v ∈ closure (ctx f base names) m := by
  obtain ⟨_,w,hw,earlier⟩ := (closure_mem width).mp hit
  exact (closure_mem width).mpr ⟨named,w,hw,fun a h yes => imp a h (earlier a h yes)⟩

theorem closure_model (width : ∀ r ∈ f, r.length ≤ 2) (zero : f.eval base.contains = true)
    (covered : f.vars ⊆ names) {m : Monomial} {a : Assignment}
    (model : f.eval (flip base a) = true) (seed : term m a = true) :
    f.eval (flip base (closure (ctx f base names) m).contains) = true := by
  let c := closure (ctx f base names) m
  have given := forced_changes (names := names) width model seed
  have touched (v : Nat) (h : c.contains v = true) : a v = true :=
    given v (List.contains_iff_mem.mp h)
  have complete (l r : Literal Nat) (rv : r.1 ∈ names)
      (baseL : l.eval base.contains = true)
      (satisfied : ∀ b, f.eval (flip base b) = true →
        l.eval (flip base b) = true ∨ r.eval (flip base b) = true) :
      l.eval (flip base c.contains) = true ∨ r.eval (flip base c.contains) = true := by
    cases hit : c.contains l.1
    · left
      rw [read_lit,baseL,hit]
      decide
    · right
      have forces : ∀ b, f.eval (flip base b) = true → b l.1 = true → r.eval (flip base b) = true := by
        intro b hb switched
        exact (satisfied b hb).resolve_left (by simp [read_lit,baseL,switched,Bool.add_eq_xor])
      have witness := forces a model (touched _ hit)
      cases baseR : r.eval base.contains
      · have rule : ImpliesChange f base l.1 r.1 := by
          intro b hb yes
          simpa [read_lit,baseR,Bool.add_eq_xor] using forces b hb yes
        have placed := closed_change width (List.contains_iff_mem.mp hit) rv rule
        rw [read_lit,baseR,show c.contains r.1 = true from List.contains_iff_mem.mpr placed]
        decide
      · cases other : c.contains r.1
        · rw [read_lit,baseR,other]
          decide
        · simp [read_lit,baseR,touched _ other,Bool.add_eq_xor] at witness
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have sat0 := (CNF.eval_eq_true_iff ..).mp zero r hr
  have satA := (CNF.eval_eq_true_iff ..).mp model r hr
  rcases r with _ | ⟨l,_ | ⟨r,rest⟩⟩
  · simp [Clause.eval] at sat0
  · simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false] at sat0 satA ⊢
    change l.eval (flip base c.contains) = true
    cases h : c.contains l.1
    · rw [read_lit,sat0,h]
      decide
    · simp [read_lit,sat0,touched _ h,Bool.add_eq_xor] at satA
  · have nil : rest = [] := by simpa using width _ hr
    subst rest
    have named (p : Literal Nat) (hp : p ∈ [l,r]) : p.1 ∈ names :=
      covered (CNF.mem_vars.mpr ⟨[l,r],hr,p.2,by simpa using hp⟩)
    have hit : l.eval base.contains = true ∨ r.eval base.contains = true := by
      simpa [Clause.eval_cons] using sat0
    have each (b : Assignment) (hb : f.eval (flip base b) = true) :
        l.eval (flip base b) = true ∨ r.eval (flip base b) = true := by
      simpa [Clause.eval_cons] using (CNF.eval_eq_true_iff ..).mp hb [l,r] hr
    have out := hit.elim
      (fun l0 => complete l r (named r (by simp)) l0 each)
      (fun r0 => (complete r l (named l (by simp)) r0
        (fun b hb => (each b hb).symm)).symm)
    simpa [Clause.eval_cons] using out

theorem key_value (width : ∀ r ∈ f, r.length ≤ 2) (zero : f.eval base.contains = true)
    (covered : f.vars ⊆ names) {m : Monomial} (scope : m ⊆ names)
    {a : Assignment} (model : f.eval (flip base a) = true) :
    ((key (ctx f base names) m).map (fun k => term k a)).getD false = term m a := by
  cases h : f.eval (flip base (closure (ctx f base names) m).contains)
  · have absent : term m a = false := Bool.eq_false_iff.mpr fun seed => by
      have good := closure_model width zero covered model seed
      simp [h] at good
    simp [key,h,absent,ctx]
  · have equivalent : term (closure (ctx f base names) m) a = true ↔ term m a = true := by
      simp only [term,List.all_eq_true]
      exact ⟨fun all v hv => all v (seeds_inside width scope hv),
        fun all => forced_changes width model (List.all_eq_true.mpr all)⟩
    have same := Bool.eq_iff_iff.mpr equivalent
    simpa only [key,h,ite_true,Option.map_some,Option.getD_some] using same

theorem keys_exact (width : ∀ r ∈ f, r.length ≤ 2) (zero : f.eval base.contains = true)
    (covered : f.vars ⊆ names) (p : Polynomial) (scope : ∀ m ∈ p, m ⊆ names)
    {a : Assignment} (model : f.eval (flip base a) = true) :
    eval (keys (ctx f base names) p) a = eval p a := by
  induction p with
  | nil => rfl
  | cons m tail ih =>
    have rest := ih (fun k hk => scope k (List.mem_cons_of_mem _ hk))
    have top := key_value width zero covered (scope m List.mem_cons_self) model
    change eval (List.filterMap (key (ctx f base names)) (m :: tail)) a = _
    rw [List.filterMap_cons]
    cases h : key (ctx f base names) m with
    | none =>
      simp only [h,Option.map_none,Option.getD_none] at top
      have reduce : eval (m :: tail) a = term m a + eval tail a := rfl
      rw [reduce,← top,← Bool.zero_eq_false,zero_add]
      exact rest
    | some k =>
      simp only [h,Option.map_some,Option.getD_some] at top
      change term k a + eval (keys (ctx f base names) tail) a = term m a + eval tail a
      rw [top,rest]

theorem key_origin {p : Polynomial} {k : Monomial} (used : k ∈ keys (ctx f base names) p) :
    ∃ m ∈ p, k = closure (ctx f base names) m ∧ f.eval (flip base k.contains) = true := by
  obtain ⟨m,hm,eq⟩ := List.mem_filterMap.mp used
  by_cases yes : f.eval (flip base (closure (ctx f base names) m).contains) = true
  · have same : closure (ctx f base names) m = k := by simpa [key,yes] using eq
    exact ⟨m,hm,same.symm,same ▸ yes⟩
  · simp [key,yes] at eq

end CanonicalResidual.BinaryFrameMonomials
