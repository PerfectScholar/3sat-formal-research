import ResidualTernaryAuxiliaryPairNative
import ResidualUnatePhaseWidth

/-! Exact compatibility of identifying the first private selector in ternary gadgets. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.Unate (flip consistent consistent_spec)

abbrev Triple := Literal Nat × Literal Nat × Literal Nat
abbrev Row := Triple × (Nat × Bool)
abbrev Input := List Row

def literals (t : Triple) : Clause Nat := [t.1,t.2.1,t.2.2]

def source (f : Input) : CNF Nat := f.map fun r => literals r.1

def value (a : Nat → Bool) (t : Triple) : Point := (t.1.eval a,t.2.1.eval a,t.2.2.eval a)

def holdsSource (p : Point) : Bool := p.1 || p.2.1 || p.2.2

def allowed (p : Point) (u : Bool) : Bool :=
  if u then p.2.2 || p.1 else p.2.1 && (p.2.2 || !p.1)

def force (p : Point) (twist bit : Bool) : Bool :=
  allowed p (bit ^^ twist) && !(allowed p ((!bit) ^^ twist))

theorem allowed_exact (p : Point) (u : Bool) :
    allowed p u = true ↔ ∃ v, Gadget p.1 p.2.1 p.2.2 u v := by
  obtain ⟨x,y,z⟩ := p
  cases x <;> cases y <;> cases z <;> cases u <;> simp [allowed,Gadget]

theorem source_eval (a : Nat → Bool) (t : Triple) :
    (literals t).eval a = holdsSource (value a t) := by
  simp [literals,holdsSource,value,Clause.eval_cons,Bool.or_assoc]

def specializeRow (r : Row) (bit : Bool) : CNF Nat :=
  if bit ^^ r.2.2 then [[r.1.2.2,r.1.1]] else [[r.1.2.1],[r.1.2.2,flip r.1.1]]

theorem specializeRow_eval (r : Row) (a : Nat → Bool) (bit : Bool) :
    (specializeRow r bit).eval a = allowed (value a r.1) (bit ^^ r.2.2) := by
  cases h : bit ^^ r.2.2 <;>
    simp [specializeRow,h,allowed,value,CNF.eval_cons,Clause.eval_cons,ProjectionWidth.Unate.eval_flip]

def specialize (f : Input) (control : Nat → Bool) : CNF Nat :=
  f.flatMap fun r => specializeRow r (control r.2.1)

theorem specialize_exact (f : Input) (a : Nat → Bool) (control : Nat → Bool) :
    (specialize f control).eval a = true ↔
      ∀ r ∈ f, allowed (value a r.1) (control r.2.1 ^^ r.2.2) = true := by
  simp only [specialize,CNF.eval_eq_true_iff,List.forall_mem_flatMap,← specializeRow_eval]

theorem specialize_width (f : Input) (control : Nat → Bool) :
    ∀ c ∈ specialize f control, c.length ≤ 2 := by
  intro c hc
  obtain ⟨r,_,part⟩ := List.mem_flatMap.mp hc
  cases h : control r.2.1 ^^ r.2.2
  · have cases' : c = [r.1.2.1] ∨ c = [r.1.2.2,flip r.1.1] := by simpa [specializeRow,h] using part
    rcases cases' with rfl | rfl <;> simp
  · have eq : c = [r.1.2.2,r.1.1] := by simpa [specializeRow,h] using part
    subst c
    simp

def Compatible (f : Input) (a : Nat → Bool) : Prop :=
  ∀ r ∈ f, ∀ s ∈ f, r.2.1 = s.2.1 →
    force (value a r.1) r.2.2 false = true → force (value a s.1) s.2.2 true ≠ true

private theorem force_of_exclusion (p : Point) (twist bit : Bool)
    (live : holdsSource p = true) (excluded : allowed p (bit ^^ twist) ≠ true) :
    force p twist (!bit) = true := by
  obtain ⟨x,y,z⟩ := p
  cases x <;> cases y <;> cases z <;> cases twist <;> cases bit <;>
    simp_all [holdsSource,allowed,force]

private theorem force_rejects (p : Point) (twist bit : Bool) (h : force p twist bit = true) :
    allowed p ((!bit) ^^ twist) ≠ true := by
  have denied := (Bool.and_eq_true_iff.mp h).2
  intro bad
  rw [bad] at denied
  contradiction

def select (f : Input) (a : Nat → Bool) (g : Nat) : Bool :=
  !(f.all fun r => (r.2.1 != g) || allowed (value a r.1) (false ^^ r.2.2))

theorem projection (f : Input) (a : Nat → Bool) :
    (∃ control, (specialize f control).eval a = true) ↔
      (source f).eval a = true ∧ Compatible f a := by
  constructor
  · rintro ⟨control,sat⟩
    have h := (specialize_exact f a control).mp sat
    constructor
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro t ht
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
      obtain ⟨v,good⟩ := (allowed_exact ..).mp (h r hr)
      rw [source_eval]
      exact reflects _ _ _ _ v good
    · intro r hr s hs tag left right
      cases bit : control r.2.1
      · apply force_rejects _ _ _ right
        change allowed (value a s.1) (false ^^ s.2.2) = true
        simpa only [← tag,bit] using h s hs
      · apply force_rejects _ _ _ left
        change allowed (value a r.1) (true ^^ r.2.2) = true
        simpa only [bit] using h r hr
  · rintro ⟨sat,compatible⟩
    refine ⟨select f a,(specialize_exact ..).mpr ?_⟩
    have live (r) (hr : r ∈ f) : holdsSource (value a r.1) = true := by
      rw [← source_eval]
      exact (CNF.eval_eq_true_iff ..).mp sat (literals r.1) (List.mem_map_of_mem hr)
    intro r hr
    cases bit : select f a r.2.1
    · have allOK : (f.all fun s => (s.2.1 != r.2.1) ||
          allowed (value a s.1) (false ^^ s.2.2)) = true := by simpa [select] using bit
      simpa [bit] using List.all_eq_true.mp allOK r hr
    · by_contra excluded
      have left := force_of_exclusion _ _ true (live r hr) excluded
      have fail : (f.all fun s => (s.2.1 != r.2.1) ||
          allowed (value a s.1) (false ^^ s.2.2)) = false := by simpa [select] using bit
      have found : ∃ s ∈ f, ((s.2.1 != r.2.1) || allowed (value a s.1) (false ^^ s.2.2)) = false := by
        by_contra none
        apply Bool.eq_false_iff.mp fail
        apply List.all_eq_true.mpr
        intro s hs
        by_contra bad
        exact none ⟨s,hs,Bool.eq_false_iff.mpr bad⟩
      obtain ⟨s,hs,bad⟩ := found
      obtain ⟨same,no⟩ := Bool.or_eq_false_iff.mp bad
      have tag : r.2.1 = s.2.1 := by
        by_contra different
        have bad : (s.2.1 != r.2.1) = true := by simp [Ne.symm different]
        rw [bad] at same
        contradiction
      have right := force_of_exclusion (value a s.1) s.2.2 false (live s hs) (Bool.eq_false_iff.mp no)
      exact compatible r hr s hs tag left right

def demands (t : Triple) (p : Point) : Clause Nat :=
  [(t.1.1,t.1.2 == p.1),(t.2.1.1,t.2.1.2 == p.2.1),(t.2.2.1,t.2.2.2 == p.2.2)]

theorem demands_exact (a : Nat → Bool) (t : Triple) (p : Point) :
    (∀ l ∈ demands t p, a l.1 = l.2) ↔ value a t = p := by
  have bit (l : Literal Nat) (b : Bool) : a l.1 = (l.2 == b) ↔ l.eval a = b := by
    obtain ⟨v,sgn⟩ := l
    cases sgn <;> cases b <;> cases h : a v <;> simp [Literal.eval,h]
  obtain ⟨x,y,z⟩ := t
  obtain ⟨u,v,w⟩ := p
  simp only [demands,value,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Prod.mk.injEq]
  exact and_congr (bit x u) (and_congr (bit y v) (bit z w))

theorem consistent_exists (ds : Clause Nat) :
    consistent ds = true ↔ ∃ a : Nat → Bool, ∀ l ∈ ds, a l.1 = l.2 := by
  constructor
  · intro ok
    refine ⟨fun v => ds.contains (v,true),?_⟩
    rintro ⟨v,b⟩ hb
    cases b
    · exact Bool.eq_false_iff.mpr fun yes => (consistent_spec ds).mp ok _ hb
        (List.contains_iff_mem.mp yes)
    · exact List.contains_iff_mem.mpr hb
  · rintro ⟨a,ha⟩
    refine (consistent_spec ds).mpr fun l hl contra => ?_
    have base := ha l hl
    have other := ha (flip l) contra
    change a l.1 = !l.2 at other
    cases l.2 <;> simp_all

def pairRisk (r s : Row) : Bool :=
  points.any fun p => points.any fun q =>
    force p r.2.2 false && force q s.2.2 true && consistent (demands r.1 p ++ demands s.1 q)

theorem pairRisk_iff (r s : Row) :
    pairRisk r s = true ↔ ∃ a : Nat → Bool,
      force (value a r.1) r.2.2 false = true ∧ force (value a s.1) s.2.2 true = true := by
  simp only [pairRisk,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨p,_,q,_,⟨left,right⟩,ok⟩
    obtain ⟨a,ha⟩ := (consistent_exists _).mp ok
    have rv := (demands_exact a r.1 p).mp fun l hl => ha l (List.mem_append_left _ hl)
    have sv := (demands_exact a s.1 q).mp fun l hl => ha l (List.mem_append_right _ hl)
    exact ⟨a,rv ▸ left,sv ▸ right⟩
  · rintro ⟨a,left,right⟩
    refine ⟨_,points_complete _,_,points_complete _,⟨left,right⟩,(consistent_exists _).mpr ⟨a,?_⟩⟩
    intro l hl
    exact (List.mem_append.mp hl).elim ((demands_exact ..).mpr rfl l) ((demands_exact ..).mpr rfl l)

def safe (f : Input) : Bool :=
  f.all fun r => f.all fun s => (r.2.1 != s.2.1) || !(pairRisk r s)

theorem safe_iff (f : Input) : safe f = true ↔ ∀ a, Compatible f a := by
  constructor
  · intro safe' a r hr s hs group left right
    have h := List.all_eq_true.mp (List.all_eq_true.mp safe' r hr) s hs
    simp [group,(pairRisk_iff r s).mpr ⟨a,left,right⟩] at h
  · intro ok
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro s hs
    by_cases same : r.2.1 = s.2.1
    · simp only [same,bne_self_eq_false,Bool.false_or,Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun risk => by
        obtain ⟨a,left,right⟩ := (pairRisk_iff r s).mp risk
        exact ok a r hr s hs same left right
    · simp [same]

theorem safe_projection (f : Input) (ok : safe f = true) (a : Nat → Bool) :
    (∃ control, (specialize f control).eval a = true) ↔ (source f).eval a = true :=
  (projection f a).trans (and_iff_left ((safe_iff f).mp ok a))

theorem same_prefix (r s : Row) (x : r.1.1 = s.1.1) (y : r.1.2.1 = s.1.2.1)
    (twist : r.2.2 = s.2.2) : pairRisk r s = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨a,left,right⟩ := (pairRisk_iff r s).mp hit
  rcases r with ⟨⟨rx,ry,rz⟩,⟨ri,rb⟩⟩
  rcases s with ⟨⟨sx,sy,sz⟩,⟨si,sb⟩⟩
  dsimp at x y twist
  subst sx sy sb
  simp only [value] at left right
  revert left right
  generalize rx.eval a = u
  generalize ry.eval a = v
  generalize rz.eval a = w
  generalize sz.eval a = t
  cases u <;> cases v <;> cases w <;> cases t <;> cases rb <;> simp [force,allowed]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared
