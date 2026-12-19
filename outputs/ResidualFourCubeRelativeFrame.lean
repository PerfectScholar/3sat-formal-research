import ResidualFourCubeTernary
import ResidualTwoTerminalEntry

/-! Close each boundary term under a common binary frame. -/
namespace CanonicalResidual.FourCube.Relative

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (Fits)

set_option maxHeartbeats 750000
set_option maxRecDepth 10000

abbrev Lit := Literal Nat
abbrev Input := CNF Nat × Quad

def units (p : Term) : CNF Nat := p.map fun l => [l]

theorem units_exact (p : Term) (a : Nat → Bool) : (units p).eval a = true ↔ Fits a p := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro model l hl
    have hit := model [l] (List.mem_map_of_mem (f := fun k : Lit => [k]) hl)
    simpa [Clause.eval_cons,Literal.eval] using hit
  · intro model r hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
    simpa [Clause.eval_cons,Literal.eval] using model l hl

def satUnder (h : CNF Nat) (p : Term) : Bool := TwoSAT.solve (h ++ units p)

theorem sat_under_exact {h : CNF Nat} (width : ∀ r ∈ h, r.length ≤ 2) (p : Term) :
    satUnder h p = true ↔ ∃ a : Nat → Bool, h.eval a = true ∧ Fits a p := by
  have all : ∀ r ∈ h ++ units p, r.length ≤ 2 := by
    intro r used
    rcases List.mem_append.mp used with old | pins
    · exact width r old
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp pins
      simp
  rw [satUnder,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right all]
  change (∃ a : Nat → Bool, (h ++ units p).eval a = true) ↔ _
  simp only [CNF.eval_append,Bool.and_eq_true,units_exact]

def force (h : CNF Nat) (t : Term) (l : Lit) : Bool := !satUnder h (flip l :: t)

theorem force_exact {h : CNF Nat} (width : ∀ r ∈ h, r.length ≤ 2) (t : Term) (l : Lit) :
    force h t l = true ↔ ∀ a : Nat → Bool, h.eval a = true → Fits a t → a l.1 = l.2 := by
  rw [force,Bool.not_eq_true',← Bool.not_eq_true,sat_under_exact width]
  constructor
  · intro impossible a model fit
    by_contra wrong
    apply impossible
    have agrees : a l.1 = !l.2 := Bool.eq_not_of_ne wrong
    exact ⟨a,model,fun b hb => (List.mem_cons.mp hb).elim
      (fun eq => eq.symm ▸ agrees) (fit b)⟩
  · rintro all ⟨a,model,fits⟩
    have hit := all a model (fun k hk => fits k (List.mem_cons_of_mem _ hk))
    have off := fits (flip l) List.mem_cons_self
    change a l.1 = !l.2 at off
    have wrong := hit.symm.trans off
    cases sign : l.2 <;> simp [sign] at wrong

def visible (p : Input) : List Nat := (p.1 ++ terms p.2).distinctVars

def signedAlphabet (ns : List Nat) : Term :=
  ns.flatMap fun v => [(v,false),(v,true)]

theorem signed_alphabet_exact (ns : List Nat) (l : Lit) :
    l ∈ signedAlphabet ns ↔ l.1 ∈ ns := by
  rcases l with ⟨v,b⟩
  constructor
  · intro used
    obtain ⟨w,hw,seen⟩ := List.mem_flatMap.mp used
    have eq : v = w := (List.mem_pair.mp seen).elim (congrArg Prod.fst) (congrArg Prod.fst)
    exact eq.symm ▸ hw
  · intro present
    exact List.mem_flatMap.mpr ⟨v,present,by cases b <;> simp⟩

theorem visible_term {p : Input} {t : Term} (part : t ∈ terms p.2) {l : Lit} (seen : l ∈ t) :
    l.1 ∈ visible p := by
  rcases l with ⟨v,b⟩
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨t,List.mem_append_right _ part,b,seen⟩)

def close (p : Input) (t : Term) : Term :=
  if satUnder p.1 t then (signedAlphabet (visible p)).filter (force p.1 t)
  else let v := (visible p).headD 0; [(v,false),(v,true)]

private theorem dead_conflict (v : Nat) : conflict [(v,false),(v,true)] = true := by
  simp [conflict,flip]

theorem close_conflict {p : Input} (width : ∀ r ∈ p.1, r.length ≤ 2) (t : Term) :
    conflict (close p t) = !satUnder p.1 t := by
  cases h : satUnder p.1 t
  · simp [close,h,dead_conflict]
  · apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨a,model,fit⟩ := (sat_under_exact width t).mp h
    apply ((conflict_exact _).mp bad)
    refine ⟨a,?_⟩
    intro l hl
    rw [close,ite_eq_left h] at hl
    exact (force_exact width t l).mp (List.mem_filter.mp hl).2 a model fit

theorem close_exact {p : Input} (width : ∀ r ∈ p.1, r.length ≤ 2) {t : Term}
    (used : t ∈ terms p.2) (a : Nat → Bool) (model : p.1.eval a = true) :
    Fits a (close p t) ↔ Fits a t := by
  cases h : satUnder p.1 t
  · have dead : ¬ Fits a (close p t) := by
      intro fit
      exact (conflict_exact _).mp (by rw [close_conflict width,h]; rfl) ⟨a,fit⟩
    have none : ¬ Fits a t := by
      intro fit
      have yes := (sat_under_exact width t).mpr ⟨a,model,fit⟩
      rw [h] at yes
      contradiction
    exact ⟨fun good => (dead good).elim,fun good => (none good).elim⟩
  · rw [close,ite_eq_left h]
    constructor
    · intro fit l hl
      have forced := (force_exact width t l).mpr (fun b _ here => here l hl)
      exact fit l (List.mem_filter.mpr ⟨(signed_alphabet_exact _ _).mpr (visible_term used hl),forced⟩)
    · intro fit l hl
      exact (force_exact width t l).mp (List.mem_filter.mp hl).2 a model fit

def closed (p : Input) : Quad :=
  (close p p.2.1,close p p.2.2.1,close p p.2.2.2.1,close p p.2.2.2.2)

theorem closed_terms (p : Input) : terms (closed p) = (terms p.2).map (close p) := rfl

theorem closed_exact {p : Input} (width : ∀ r ∈ p.1, r.length ≤ 2)
    (a : Nat → Bool) (model : p.1.eval a = true) :
    Models (closed p) a ↔ Models p.2 a := by
  simp only [Models,closed_terms,List.mem_map]
  constructor
  · rintro ⟨_,⟨t,used,rfl⟩,fit⟩
    exact ⟨t,used,(close_exact width used a model).mp fit⟩
  · rintro ⟨t,used,fit⟩
    exact ⟨_,⟨t,used,rfl⟩,(close_exact width used a model).mpr fit⟩

theorem closed_scope {p : Input} (base : satUnder p.1 [] = true) :
    names (closed p) ⊆ visible p := by
  intro v used
  obtain ⟨c,hc,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  rw [closed_terms] at hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  cases sat : satUnder p.1 t
  · simp only [close,sat,Bool.false_eq_true,ite_false] at lit
    have nonempty : visible p ≠ [] := by
      intro empty
      have tEmpty : t = [] := by
        cases t with
        | nil => rfl
        | cons l ls =>
          have live := visible_term ht (show l ∈ l::ls from List.mem_cons_self)
          simp [empty] at live
      rw [tEmpty,base] at sat
      contradiction
    have inList : (visible p).headD 0 ∈ visible p := by
      cases eq : visible p with
      | nil => exact (nonempty eq).elim
      | cons x xs => exact List.mem_cons_self
    simp only [List.mem_cons,List.not_mem_nil,or_false] at lit
    rcases lit with eq | eq <;>
      have id : v = (visible p).headD 0 := congrArg Prod.fst eq <;>
      rwa [id]
  · rw [close,ite_eq_left sat] at lit
    exact (signed_alphabet_exact _ (v,b)).mp (List.mem_filter.mp lit).1

private theorem extend_cross {h : CNF Nat} (width : ∀ r ∈ h, r.length ≤ 2)
    (u v : Term) (a b : Nat → Bool) (ha : h.eval a = true) (hb : h.eval b = true)
    (hu : Fits a u) (hv : Fits b v)
    (cross : ∀ l ∈ u, ∀ m ∈ v, ∃ c : Nat → Bool, h.eval c = true ∧ c l.1 = l.2 ∧ c m.1 = m.2) :
    ∃ c : Nat → Bool, h.eval c = true ∧ Fits c (u++v) := by
  apply BoundaryStates.extendFromPairTests _ (BinaryCoreSummary.widthTwo_majority h width)
  intro test length incl
  have one (l : Lit) (hl : l ∈ u++v) : ∃ c : Nat → Bool, h.eval c = true ∧ c l.1 = l.2 := by
    rcases List.mem_append.mp hl with use | use
    · exact ⟨a,ha,hu l use⟩
    · exact ⟨b,hb,hv l use⟩
  have two (l m : Lit) (hl : l ∈ u++v) (hm : m ∈ u++v) :
      ∃ c : Nat → Bool, h.eval c = true ∧ c l.1 = l.2 ∧ c m.1 = m.2 := by
    rcases List.mem_append.mp hl with left | right <;> rcases List.mem_append.mp hm with left' | right'
    · exact ⟨a,ha,hu l left,hu m left'⟩
    · exact cross l left m right'
    · obtain ⟨c,model,x,y⟩ := cross m left' l right
      exact ⟨c,model,y,x⟩
    · exact ⟨b,hb,hv l right,hv m right'⟩
  rcases test with _ | ⟨l,_ | ⟨m,_ | ⟨n,tail⟩⟩⟩
  · exact ⟨a,ha,by simp [Fits]⟩
  · obtain ⟨c,hc,lit⟩ := one l (incl l List.mem_cons_self)
    exact ⟨c,hc,by simpa [Fits] using lit⟩
  · obtain ⟨c,hc,lit,other⟩ := two l m (incl l List.mem_cons_self) (incl m (by simp))
    exact ⟨c,hc,by simpa [Fits] using And.intro lit other⟩
  · simp at length

/-- On a model of the binary frame, a denied clause implied by a live term
must contain a literal forced in that term's closure. -/
theorem relative_entails_hits {p : Input} (width : ∀ r ∈ p.1,r.length ≤ 2)
    {t : Term} (live : satUnder p.1 t = true) {r : Clause Nat}
    (scope : ∀ l ∈ r, l.1 ∈ visible p) {a : Nat → Bool} (model : p.1.eval a = true)
    (off : r.eval a = false)
    (entails : ∀ b : Nat → Bool, p.1.eval b = true → Fits b t → r.eval b = true) :
    ∃ l ∈ r, l ∈ close p t := by
  by_contra no
  obtain ⟨b,hb,fit⟩ := (sat_under_exact width t).mp live
  have denied := (denial_exact r a).mp off
  have cross (l : Lit) (hl : l ∈ t) (m : Lit) (hm : m ∈ r.map flip) :
      ∃ c : Nat → Bool, p.1.eval c = true ∧ c l.1 = l.2 ∧ c m.1 = m.2 := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    have present : k ∈ signedAlphabet (visible p) := (signed_alphabet_exact _ _).mpr (scope k hk)
    have compatible : satUnder p.1 (flip k::t) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro bad
      apply no
      refine ⟨k,hk,?_⟩
      rw [close,ite_eq_left live]
      exact List.mem_filter.mpr ⟨present,by simp [force,bad]⟩
    obtain ⟨c,hc,extended⟩ := (sat_under_exact width _).mp compatible
    exact ⟨c,hc,extended l (List.mem_cons_of_mem _ hl),extended (flip k) List.mem_cons_self⟩
  obtain ⟨c,hc,all⟩ := extend_cross width t (r.map flip) b a hb model fit denied cross
  have h := (denial_exact r c).mpr (fun m hm => all m (List.mem_append_right _ hm))
  rw [entails c hc (fun l hl => all l (List.mem_append_left _ hl))] at h
  contradiction

end CanonicalResidual.FourCube.Relative
