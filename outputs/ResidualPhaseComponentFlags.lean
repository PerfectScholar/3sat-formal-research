import ResidualPhaseComponentCover

namespace CanonicalResidual.ProjectionWidth.Component

open Cslib.Logic.PL Cslib.Complexity
open Unate (Phases names model)
open Implicate (Binary pair)

abbrev Flag := Bool × Bool
abbrev Table := List Flag

def zero : Flag := (false,false)
def full : Flag := (true,true)
def flags : Table := [zero,(false,true),(true,false),full]

def add (a b : Flag) : Flag := (a.1 || b.1, a.2 || b.2)

def status (p : Phases) (a : Nat → Bool) : Flag := (!p.1.eval a, !p.2.eval a)

theorem mem_flags (f : Flag) : f ∈ flags := by
  obtain ⟨p,q⟩ := f
  cases p <;> cases q <;> simp [flags,zero,full]

theorem status_cons (p : Phases) (ps : Board) (a : Nat → Bool) :
    status (join (p::ps)) a = add (status p a) (status (join ps) a) := by
  change (!(CNF.eval a (p.1 ++ collect ps false)), !(CNF.eval a (p.2 ++ collect ps true))) = _
  simp only [CNF.eval_append, status, join, add, Bool.not_and]

theorem total_failure (p : Phases) (a : Nat → Bool) : status p a = full ↔ ¬model p a := by
  simp [status, full, model, Prod.ext_iff]

theorem status_congr {p : Phases} {a b : Nat → Bool} (same : ∀ v ∈ names p, a v = b v) :
    status p a = status p b := by
  have left : p.1.eval a = p.1.eval b := CNF.eval_congr (fun v h => same v (name_side (b := false) h))
  have right : p.2.eval a = p.2.eval b := CNF.eval_congr (fun v h => same v (name_side (b := true) h))
  simp only [status,left,right]

theorem safe_congr {p : Phases} (binary : Binary p) {a b : Nat → Bool}
    (same : ∀ v ∈ names p, a v = b v) (hb : Safe p b) : Safe p a := by
  refine ⟨?_,?_⟩
  · intro xs small scope
    obtain ⟨c,ok,agree⟩ := hb.1 xs small scope
    exact ⟨c,ok,fun v hv => (agree v hv).trans (same v (scope hv)).symm⟩
  · intro flag l used
    have on := basis_lit_name binary used (List.mem_singleton_self l)
    simpa only [Literal.eval,same _ on] using hb.2 flag l used

def unitRows (p : Phases) : CNF Nat := (p.1 ++ p.2).filter (fun r => r.length == 1)

theorem unitRows_spec {p : Phases} {a : Nat → Bool} :
    (unitRows (pair p)).eval a = true ↔ AcceptsUnits p a := by
  constructor
  · intro yes b l used
    have active : [l] ∈ (pair p).1 ++ (pair p).2 := by
      cases b
      · exact List.mem_append_left _ used
      · exact List.mem_append_right _ used
    have present : [l] ∈ unitRows (pair p) := List.mem_filter.mpr ⟨active,by simp⟩
    simpa [Clause.eval_cons] using (CNF.eval_eq_true_iff ..).mp yes [l] present
  · intro each
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨member,size⟩ := List.mem_filter.mp used
    rcases r with _ | ⟨l,tail⟩
    · simp at size
    have one := beq_iff_eq.mp size
    have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at one; omega)
    subst tail
    have good := (List.mem_append.mp member).elim (each false l) (each true l)
    simpa [Clause.eval_cons] using good

def one (q : Phases) (b : Bool) : Bool :=
  !JointPivot.implies (side q b ++ unitRows q, side q (!b))

private theorem admits_self {p : Phases} {a : Nat → Bool} (yes : model p a) :
    Covered 3 (names p) (model p) a := fun _ _ _ => ⟨a,yes,fun _ _ => rfl⟩

private theorem width_pair {p : Phases} (h : Binary p) : Binary (pair p) :=
  ⟨fun r hr => (Implicate.pair_width h false r hr).1, fun r hr => (Implicate.pair_width h true r hr).1⟩

private theorem one_spec {p : Phases} (h : Binary p) (b : Bool) :
    one (pair p) b = true ↔ ∃ a, Safe p a ∧ (side p b).eval a = true ∧ (side p (!b)).eval a = false := by
  classical
  have shape : ∀ r ∈ side (pair p) b ++ unitRows (pair p), r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with first | second
    · exact side_binary (width_pair h) b r first
    · exact (beq_iff_eq.mp (List.mem_filter.mp second).2).trans_le (by decide)
  rw [one, Bool.not_eq_true']
  refine Bool.eq_false_iff.trans ((not_congr (JointPivot.implies_spec _ _ shape)).trans ?_)
  simp only [CNF.eval_append, Bool.and_eq_true, basis_side h, unitRows_spec]
  constructor
  · intro bad
    push Not at bad
    obtain ⟨a,⟨good,units⟩,fail⟩ := bad
    have witness : model p a := by cases b; exacts [Or.inl good,Or.inr good]
    exact ⟨a,⟨admits_self witness,units⟩,good,Bool.eq_false_iff.mpr fail⟩
  · rintro ⟨a,ok,good,fail⟩ all
    have contrary := all a ⟨good,ok.2⟩
    simp [fail] at contrary

def localAvailable (k : Nat) (unknown : Bool) (q : Phases) : Flag → Bool
  | (false,false) => TwoSAT.solve (q.1 ++ q.2)
  | (false,true) => one q false
  | (true,false) => one q true
  | (true,true) => if (Mixed.impure q).length ≤ k then Mixed.hasHole k q else unknown

def table (k : Nat) (unknown : Bool) (q : Phases) : Table := flags.filter (localAvailable k unknown q)

def ExistsStatus (p : Phases) (f : Flag) : Prop := ∃ a, Safe p a ∧ status p a = f

private theorem both_spec {p : Phases} (h : Binary p) :
    TwoSAT.solve ((pair p).1 ++ (pair p).2) = true ↔ ExistsStatus p zero := by
  have cap : ∀ r ∈ (pair p).1 ++ (pair p).2, r.length ≤ 2 := fun r hr =>
    (List.mem_append.mp hr).elim ((width_pair h).1 r) ((width_pair h).2 r)
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right cap]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using ha)
    have left := (Implicate.pair_eval h a).1.symm.trans l
    have right := (Implicate.pair_eval h a).2.symm.trans r
    refine ⟨a,⟨admits_self (Or.inl left),?_⟩,by simp [status,zero,left,right]⟩
    intro b l0 used
    have good := (CNF.eval_eq_true_iff ..).mp ha [l0]
    cases b
    · simpa [Clause.eval_cons] using good (List.mem_append_left _ used)
    · simpa [Clause.eval_cons] using good (List.mem_append_right _ used)
  · rintro ⟨a,_,bits⟩
    have hit : p.1.eval a = true ∧ p.2.eval a = true := by simpa [status,zero,Prod.ext_iff] using bits
    exact ⟨a,by simp [CNF.eval_append,(Implicate.pair_eval h a).1,(Implicate.pair_eval h a).2,hit.1,hit.2]⟩

private theorem hole_spec {p : Phases} (h : Binary p) {k : Nat} (cap : (Mixed.impure (pair p)).length ≤ k) :
    Mixed.hasHole k (pair p) = true ↔ ExistsStatus p full := by
  classical
  rw [Mixed.hasHole_exact h cap, Unate.WidthThree, representable_iff]
  push Not
  constructor
  · rintro ⟨a,covered,failed⟩
    have joined : join [p] = p := by
      rcases p with ⟨l,r⟩
      simp [join,collect,side]
    have safe := safe_of_hole (ps := [p])
      (fun q hq => (List.mem_singleton.mp hq).symm ▸ h)
      (by simpa only [joined] using covered) (by simpa only [joined] using failed) p (by simp)
    exact ⟨a,safe,(total_failure p a).mpr failed⟩
  · rintro ⟨a,safe,fail⟩
    exact ⟨a,safe.1,(total_failure p a).mp fail⟩

theorem lower_sound {p : Phases} (h : Binary p) {f : Flag} {k : Nat}
    (hit : f ∈ table k false (pair p)) : ExistsStatus p f := by
  have yes := (List.mem_filter.mp hit).2
  obtain ⟨l,r⟩ := f
  cases l <;> cases r
  · exact (both_spec h).mp yes
  · obtain ⟨a,ok,l,r⟩ := (one_spec h false).mp yes
    exact ⟨a,ok,by simp [status,side] at l r ⊢; simp [l,r]⟩
  · obtain ⟨a,ok,r,l⟩ := (one_spec h true).mp yes
    exact ⟨a,ok,by simp [status,side] at l r ⊢; simp [l,r]⟩
  · change (if (Mixed.impure (pair p)).length ≤ k then Mixed.hasHole k (pair p) else false) = true at yes
    split at yes
    · exact (hole_spec h ‹_›).mp yes
    · contradiction

theorem upper_complete {p : Phases} (h : Binary p) {f : Flag} {k : Nat}
    (hit : ExistsStatus p f) : f ∈ table k true (pair p) := by
  apply List.mem_filter.mpr
  refine ⟨mem_flags f,?_⟩
  obtain ⟨l,r⟩ := f
  cases l <;> cases r
  · exact (both_spec h).mpr hit
  · obtain ⟨a,ok,bits⟩ := hit
    have both : p.1.eval a = true ∧ p.2.eval a = false := by simpa [status,Prod.ext_iff] using bits
    exact (one_spec h false).mpr ⟨a,ok,both.1,both.2⟩
  · obtain ⟨a,ok,bits⟩ := hit
    have both : p.1.eval a = false ∧ p.2.eval a = true := by simpa [status,Prod.ext_iff] using bits
    exact (one_spec h true).mpr ⟨a,ok,both.2,both.1⟩
  · change (if (Mixed.impure (pair p)).length ≤ k then Mixed.hasHole k (pair p) else true) = true
    split
    · exact (hole_spec h ‹_›).mpr hit
    · rfl

theorem tables_agree (k : Nat) (p : Phases) (cap : (Mixed.impure p).length ≤ k) : table k false p = table k true p := by
  apply List.filter_congr
  intro f _
  obtain ⟨l,r⟩ := f
  cases l <;> cases r <;> simp [localAvailable,cap]

end CanonicalResidual.ProjectionWidth.Component

#print axioms CanonicalResidual.ProjectionWidth.Component.lower_sound
#print axioms CanonicalResidual.ProjectionWidth.Component.upper_complete
