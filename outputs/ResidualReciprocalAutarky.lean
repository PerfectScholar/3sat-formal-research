import ResidualAutarkyProfile
import ResidualScopeGuardImplicationTableNative

/-! A two-name autarky corresponds to reciprocal requests from their adverse rows. -/
namespace CanonicalResidual.ReciprocalAutarky

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardImplicationTable (vertices vertices_mem)
open AutarkyWidth (Autarky)

set_option maxHeartbeats 700000

def bad (f : CNF Nat) (l : Literal Nat) : CNF Nat :=
  f.filter (fun r => r.contains l.negate && !(r.contains l))

theorem bad_mem {f : CNF Nat} {l : Literal Nat} {r : Clause Nat} :
    r ∈ bad f l ↔ r ∈ f ∧ l.negate ∈ r ∧ l ∉ r := by
  simp [bad,List.mem_filter,Bool.and_eq_true]

def Needs (f : CNF Nat) (l q : Literal Nat) : Prop := ∀ r ∈ bad f l,q ∈ r

def singletonValue (l : Literal Nat) : Nat → Bool := fun _ => l.2
def pairValue (l q : Literal Nat) (n : Nat) : Bool := if n = l.1 then l.2 else q.2

private theorem notChosen {l t : Literal Nat} (same : t.1 = l.1) (apart : t ≠ l) : t = l.negate := by
  obtain ⟨v,b⟩ := l
  obtain ⟨w,c⟩ := t
  change w = v at same
  subst w
  cases b <;> cases c <;> simp_all [Std.Sat.Literal.negate]

theorem singleton_exact {f : CNF Nat} {l : Literal Nat} :
    Autarky f ([l.1] : List Nat).toFinset (singletonValue l) ↔ bad f l = [] := by
  constructor
  · intro safe
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨hr,off,no⟩ := bad_mem.mp used
    obtain ⟨t,ht,var,yes⟩ := safe r hr ⟨l.negate,off,by simp [Std.Sat.Literal.negate]⟩
    have name : t.1 = l.1 := by simpa using var
    exact no ((Prod.ext name yes.symm) ▸ ht)
  · intro empty r hr touched
    obtain ⟨t,ht,var⟩ := touched
    by_cases yes : l ∈ r
    · exact ⟨l,yes,by simp,rfl⟩
    · have same : t.1 = l.1 := by simpa using var
      have off := notChosen same (fun eq => yes (eq ▸ ht))
      exact (List.not_mem_nil (empty ▸ bad_mem.mpr ⟨hr,off ▸ ht,yes⟩)).elim

theorem pair_exact {f : CNF Nat} {l q : Literal Nat} (distinct : l.1 ≠ q.1) :
    Autarky f ([l.1,q.1] : List Nat).toFinset (pairValue l q) ↔ Needs f l q ∧ Needs f q l := by
  have lVal : pairValue l q l.1 = l.2 := by simp [pairValue]
  have qVal : pairValue l q q.1 = q.2 := by simp [pairValue,Ne.symm distinct]
  constructor
  · intro safe
    constructor
    · intro r h
      obtain ⟨hr,denied,no⟩ := bad_mem.mp h
      obtain ⟨t,used,name,good⟩ := safe r hr ⟨l.negate,denied,by simp [Std.Sat.Literal.negate]⟩
      have sees : t.1 = l.1 ∨ t.1 = q.1 := by simpa using name
      rcases sees with same | same
      · have eq : t = l := Prod.ext same (by simpa [same,lVal] using good.symm)
        exact (no (eq ▸ used)).elim
      · have eq : t = q := Prod.ext same (by simpa [same,qVal] using good.symm)
        exact eq ▸ used
    · intro r h
      obtain ⟨hr,denied,no⟩ := bad_mem.mp h
      obtain ⟨t,used,name,good⟩ := safe r hr ⟨q.negate,denied,by simp [Std.Sat.Literal.negate]⟩
      have sees : t.1 = l.1 ∨ t.1 = q.1 := by simpa using name
      rcases sees with same | same
      · have eq : t = l := Prod.ext same (by simpa [same,lVal] using good.symm)
        exact eq ▸ used
      · have eq : t = q := Prod.ext same (by simpa [same,qVal] using good.symm)
        exact (no (eq ▸ used)).elim
  · rintro ⟨needL,needR⟩ r hr ⟨t,ht,var⟩
    by_cases yes : l ∈ r
    · exact ⟨l,yes,by simp,lVal⟩
    by_cases also : q ∈ r
    · exact ⟨q,also,by simp,qVal⟩
    have sees : t.1 = l.1 ∨ t.1 = q.1 := by simpa using var
    rcases sees with same | same
    · have denied := (notChosen same (fun eq => yes (eq ▸ ht))) ▸ ht
      exact (also (needL r (bad_mem.mpr ⟨hr,denied,yes⟩))).elim
    · have denied := (notChosen same (fun eq => also (eq ▸ ht))) ▸ ht
      exact (yes (needR r (bad_mem.mpr ⟨hr,denied,also⟩))).elim

def meet (l : Literal Nat) (rows : CNF Nat) : Option (Clause Nat) :=
  rows.head?.map (fun first => (first.filter (fun q => !(q.1 == l.1) && rows.all (fun r => r.contains q))).dedup)

def supports (f : CNF Nat) (l : Literal Nat) : Option (Clause Nat) := meet l (bad f l)
abbrev Entry := Literal Nat × Option (Clause Nat)
def table (f : CNF Nat) : List Entry := (vertices f).map (fun l => (l,supports f l))

def permits (entry : Entry) (p : Literal Nat) : Bool :=
  entry.2.elim true (fun qs => qs.contains p)

def reciprocal (t : List Entry) (p q : Literal Nat) : Bool :=
  t.any (fun e => e.1 == q && permits e p)

def enabled (t : List Entry) (e : Entry) : Bool :=
  e.2.elim true (fun qs => qs.any (reciprocal t e.1))

def marked (f : CNF Nat) : List Entry := let t := table f; t.filter (enabled t)
def domain (f : CNF Nat) : List Nat := ((marked f).map (fun e => e.1.1)).dedup
def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (domain f) f

theorem supports_none {f : CNF Nat} {l : Literal Nat} : supports f l = none ↔ bad f l = [] := by
  cases h : bad f l <;> simp [supports,meet,h]

theorem supports_mem {f : CNF Nat} {l q : Literal Nat} {qs : Clause Nat} (h : supports f l = some qs) :
    q ∈ qs ↔ q.1 ≠ l.1 ∧ Needs f l q := by
  cases rows : bad f l with
  | nil => simp [supports,meet,rows] at h
  | cons r tail =>
    have one : (r.filter (fun q => !(q.1 == l.1) && (r::tail).all (fun t => t.contains q))).dedup = qs :=
      Option.some.inj (by simpa [supports,meet,rows] using h)
    rw [← one]
    simp only [List.mem_dedup,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,
      List.all_eq_true,List.contains_iff_mem,Needs,rows]
    exact ⟨And.right,fun yes => ⟨yes.2 _ List.mem_cons_self,yes⟩⟩

theorem widths_bound {f : CNF Nat} {l : Literal Nat} {qs : Clause Nat} {w : Nat}
    (width : ∀ r ∈ f,r.length ≤ w) (h : supports f l = some qs) : qs.length ≤ w := by
  cases rows : bad f l with
  | nil => simp [supports,meet,rows] at h
  | cons r tail =>
    obtain rfl : _ = qs := Option.some.inj (by simpa [supports,meet,rows] using h)
    have orig : r ∈ f := (bad_mem.mp (show r ∈ bad f l from rows.symm ▸ List.mem_cons_self)).1
    exact (List.dedup_sublist _).length_le.trans ((List.length_filter_le _ _).trans (width r orig))

theorem reciprocal_exact {f : CNF Nat} {p q : Literal Nat} (distinct : p.1 ≠ q.1) :
    reciprocal (table f) p q = true ↔ q.1 ∈ f.vars ∧ Needs f q p := by
  have read : permits (q,supports f q) p = true ↔ Needs f q p := by
    cases known : supports f q with
    | none =>
      have none := supports_none.mp known
      simp [permits,Needs,none]
    | some qs =>
      simpa [permits,known,distinct] using (supports_mem (q := p) known)
  constructor
  · intro yes
    obtain ⟨entry,used,test⟩ := List.any_eq_true.mp yes
    obtain ⟨l,inScan,rfl⟩ := List.mem_map.mp used
    obtain ⟨eq,check⟩ := Bool.and_eq_true_iff.mp test
    cases beq_iff_eq.mp eq
    exact ⟨(vertices_mem ..).mp inScan,read.mp check⟩
  · rintro ⟨live,needs⟩
    exact List.any_eq_true.mpr ⟨(q,supports f q),List.mem_map_of_mem ((vertices_mem ..).mpr live),
      Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,read.mpr needs⟩⟩

theorem marked_exact (f : CNF Nat) (l : Literal Nat) :
    (l,supports f l) ∈ marked f ↔ l.1 ∈ f.vars ∧
      (bad f l = [] ∨ ∃ q : Literal Nat,q.1 ∈ f.vars ∧ q.1 ≠ l.1 ∧ Needs f l q ∧ Needs f q l) := by
  have e : (l,supports f l) ∈ table f ↔ l.1 ∈ f.vars := by
    unfold table
    constructor
    · intro h
      obtain ⟨p,used,eq⟩ := List.mem_map.mp h
      have same : p = l := congrArg Prod.fst eq
      exact same ▸ (vertices_mem ..).mp used
    · intro h
      exact List.mem_map_of_mem ((vertices_mem ..).mpr h)
  rw [marked,List.mem_filter,e]
  apply and_congr_right
  intro _
  cases known : supports f l with
  | none => simp [enabled,supports_none.mp known]
  | some qs =>
    have notEmpty : bad f l ≠ [] := fun eq => by simp [(supports_none.mpr eq)] at known
    simp only [enabled,Option.elim_some,List.any_eq_true,notEmpty,false_or]
    constructor
    · rintro ⟨q,used,test⟩
      obtain ⟨distinct,needL⟩ := (supports_mem known).mp used
      obtain ⟨live,needQ⟩ := (reciprocal_exact (Ne.symm distinct)).mp test
      exact ⟨q,live,distinct,needL,needQ⟩
    · rintro ⟨q,live,distinct,needL,needQ⟩
      exact ⟨q,(supports_mem known).mpr ⟨distinct,needL⟩,(reciprocal_exact (Ne.symm distinct)).mpr ⟨live,needQ⟩⟩

theorem mem_domain {f : CNF Nat} {v : Nat} :
    v ∈ domain f ↔ ∃ l : Literal Nat,l.1 = v ∧ (l,supports f l) ∈ marked f := by
  unfold domain
  constructor
  · intro h
    obtain ⟨entry,used,same⟩ := List.mem_map.mp (List.mem_dedup.mp h)
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    exact ⟨l,same,used⟩
  · rintro ⟨l,eq,used⟩
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(l,supports f l),used,eq⟩)

theorem domain_live {f : CNF Nat} {v : Nat} (used : v ∈ domain f) : v ∈ f.vars := by
  obtain ⟨l,rfl,h⟩ := mem_domain.mp used
  exact ((marked_exact f l).mp h).1

theorem domain_certificate {f : CNF Nat} {v : Nat} (used : v ∈ domain f) :
    ∃ ds : List Nat, ∃ values : Nat → Bool,
      v ∈ ds ∧ ds ⊆ domain f ∧ ds.length ≤ 2 ∧ Autarky f ds.toFinset values := by
  obtain ⟨l,rfl,h⟩ := mem_domain.mp used
  obtain ⟨live,single | ⟨q,here,different,needL,needQ⟩⟩ := (marked_exact f l).mp h
  · exact ⟨[l.1],singletonValue l,by simp,fun _ hv => by simpa using (List.mem_singleton.mp hv).symm ▸ used,
      Nat.le_succ 1,(singleton_exact).mpr single⟩
  · have qActive : q.1 ∈ domain f := mem_domain.mpr ⟨q,rfl,
      (marked_exact f q).mpr ⟨here,Or.inr ⟨l,live,Ne.symm different,needQ,needL⟩⟩⟩
    refine ⟨[l.1,q.1],pairValue l q,by simp,?_,Nat.le_refl 2,(pair_exact (Ne.symm different)).mpr ⟨needL,needQ⟩⟩
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    exact hu.elim (fun eq => eq.symm ▸ used) (fun eq => eq.symm ▸ qActive)

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := UniformAutarky.erase_sublist _ _

end CanonicalResidual.ReciprocalAutarky
