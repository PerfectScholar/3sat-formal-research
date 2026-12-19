import ResidualCyclicWindowAffineDirectedUnitExchangeSolver

/-! A signed literal names the entire block of literals it excludes. An affine
denial of that block can certify a forced literal even after unit exchange stalls. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Collective

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open SharedAffineDenialReplay (condition survives)
open GuardImplicationTable (Oracle)

set_option maxRecDepth 17700
set_option maxHeartbeats 3550000

abbrev Entry := Literal Nat × Clause Nat
abbrev Cache := UnitExchange.Cache × List Entry

def group (o : Oracle) (bank : Clause Nat) (l : Literal Nat) : Clause Nat :=
  bank.filter fun u => GuardImplicationTable.precedes o l u.negate

def prepare (s : State) : Cache :=
  let c := UnitExchange.prepare s
  (c,c.2.map fun l => (l,group c.1.1 c.2 l))

def learn (c : Cache) (known : Clause Nat) : Clause Nat :=
  let book := c.1.1.2
  let cut := condition book known
  (c.2.filter fun p => !known.contains p.1 && !survives book cut p.2).map Prod.fst

def search (c : Cache) (r : Clause Nat) : Bool :=
  let known := r ++ UnitExchange.close (c.1,r)
  !UnitExchange.consistent c.1 known || UnitExchange.search c.1 (known ++ learn c known)

private theorem denies_each {a : Nat → Bool} {r : Clause Nat} (off : r.eval a = false)
    {l : Literal Nat} (used : l ∈ r) : Literal.eval a l = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  exact Bool.false_ne_true (off.symm.trans
    ((Clause.eval_eq_true_iff ..).mpr ⟨l,used,(Literal.eval_eq_true_iff ..).mp yes⟩))

private theorem off_iff {a : Nat → Bool} {r : Clause Nat} :
    r.eval a = false ↔ ∀ l ∈ r,Literal.eval a l = false := by
  refine ⟨fun h _ used => denies_each h used,fun each => ?_⟩
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨l,hl,ha⟩ := (Clause.eval_eq_true_iff ..).mp yes
  exact Bool.false_ne_true ((each l hl).symm.trans ((Literal.eval_eq_true_iff ..).mpr ha))

theorem append_off_iff {a : Nat → Bool} {r t : Clause Nat} :
    Clause.eval a (r ++ t) = false ↔ r.eval a = false ∧ t.eval a = false := by
  simp only [off_iff,List.forall_mem_append]

private theorem negate_true_off (a : Nat → Bool) (l : Literal Nat) (h : Literal.eval a l.negate = true) :
    Literal.eval a l = false := by
  rcases l with ⟨v,p⟩
  cases p <;> cases z : a v <;> simp_all [Literal.eval,Std.Sat.Literal.negate]

theorem group_iff {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2)
    {l u : Literal Nat} :
    u ∈ group (GuardImplicationTable.build f) (GuardImplicationTable.vertices f) l ↔
      u.1 ∈ f.vars ∧ GuardAnchorOrder.Precedes f l u.negate := by
  rw [group,List.mem_filter,GuardImplicationTable.vertices_mem,GuardImplicationTable.precedes_exact thin]

theorem group_sublist (o : Oracle) (bank : Clause Nat) (l : Literal Nat) :
    (group o bank l).Sublist bank := List.filter_sublist

private theorem group_cover (s : State) (l : Literal Nat) :
    SharedAffineDenialReplay.Covers (Conditional.core s)
      (group (UnitExchange.prepare s).1.1 (UnitExchange.prepare s).2 l) :=
  UnitExchange.labels_covered s fun u hu => (GuardImplicationTable.vertices_mem s.2 u).mp
    ((group_sublist _ _ _).subset hu)

theorem learn_spec {s : State} {known : Clause Nat} {l : Literal Nat} :
    l ∈ learn (prepare s) known ↔ l.1 ∈ s.2.vars ∧ l ∉ known ∧
      survives (UnitExchange.prepare s).1.2 (condition (UnitExchange.prepare s).1.2 known)
        (group (UnitExchange.prepare s).1.1 (UnitExchange.prepare s).2 l) = false := by
  unfold learn prepare
  simp only [List.mem_map,List.mem_filter,Bool.and_eq_true_iff,Bool.not_eq_true']
  constructor
  · rintro ⟨p,⟨⟨u,seen,rfl⟩,fresh,bad⟩,rfl⟩
    exact ⟨(GuardImplicationTable.vertices_mem s.2 u).mp seen,fun used =>
      Bool.false_ne_true (fresh.symm.trans (List.contains_iff_mem.mpr used)),bad⟩
  · rintro ⟨name,fresh,bad⟩
    let c := UnitExchange.prepare s
    exact ⟨(l,group c.1.1 c.2 l),⟨⟨l,(GuardImplicationTable.vertices_mem s.2 l).mpr name,rfl⟩,
      Bool.eq_false_iff.mpr (fun used => fresh (List.contains_iff_mem.mp used)),bad⟩,rfl⟩

theorem learn_sound {s : State} {known : Clause Nat} {a : Nat → Bool}
    (thin : ∀ r ∈ s.2,r.length ≤ 2) (covered : SharedAffineDenialReplay.Covers (Conditional.core s) known)
    (board : s.1.Holds a) (frame : s.2.eval a = true) (off : known.eval a = false) :
    (learn (prepare s) known).eval a = false := by
  apply off_iff.mpr
  intro l used
  obtain ⟨_,_,refuted⟩ := learn_spec.mp used
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have all : (group (UnitExchange.prepare s).1.1 (UnitExchange.prepare s).2 l).eval a = false := by
    apply off_iff.mpr
    intro u hu
    have law := (group_iff thin).mp hu
    exact negate_true_off a u (law.2 a frame yes)
  have live := (SharedAffineDenialReplay.survives_exact _ covered (group_cover s l)).mpr
    ⟨a,UnitExchange.core_holds thin board frame,off,all⟩
  exact Bool.false_ne_true (refuted.symm.trans live)

theorem learn_cover (s : State) (known : Clause Nat) :
    SharedAffineDenialReplay.Covers (Conditional.core s) (learn (prepare s) known) :=
  UnitExchange.labels_covered s fun _ h => (learn_spec.mp h).1

theorem search_sound {s : State} {r : Clause Nat}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (covered : SharedAffineDenialReplay.Covers (Conditional.core s) r)
    (hit : search (prepare s) r = true) {a : Nat → Bool} (board : s.1.Holds a) (frame : s.2.eval a = true) :
    r.eval a = true := by
  let c := UnitExchange.prepare s
  let known := r ++ UnitExchange.close (c,r)
  have cover : SharedAffineDenialReplay.Covers (Conditional.core s) known :=
    UnitExchange.covered_step covered (UnitExchange.close_sublist _)
  apply Bool.eq_true_of_not_eq_false
  intro off
  have initial : known.eval a = false := append_off_iff.mpr
    ⟨off,UnitExchange.close_sound thin (UnitExchange.core_holds thin board frame) frame off covered⟩
  rcases Bool.or_eq_true_iff.mp hit with prior | next
  · exact Bool.false_ne_true (off.symm.trans (UnitExchange.search_sound thin covered prior board frame))
  · let all := known ++ learn (prepare s) known
    have coverAll : SharedAffineDenialReplay.Covers (Conditional.core s) all := fun l used =>
      (List.mem_append.mp used).elim (cover l) (learn_cover s known l)
    have allOff : Clause.eval a all = false := append_off_iff.mpr
      ⟨initial,learn_sound thin cover board frame initial⟩
    exact Bool.false_ne_true (allOff.symm.trans (UnitExchange.search_sound thin coverAll next board frame))

theorem preserves_units {s : State} {r : Clause Nat} (yes : UnitExchange.search (UnitExchange.prepare s) r = true) :
    search (prepare s) r = true := Bool.or_eq_true_iff.mpr (Or.inl yes)

theorem learns_from_group {s : State} {known left : Clause Nat} {l : Literal Nat}
    (thin : ∀ c ∈ s.2,c.length ≤ 2)
    (covered : SharedAffineDenialReplay.Covers (Conditional.core s) known)
    (named : l.1 ∈ s.2.vars) (fresh : l ∉ known)
    (compatible : ∀ u ∈ left,u.1 ∈ s.2.vars ∧ GuardAnchorOrder.Precedes s.2 l u.negate)
    (needed : ∀ a,(Conditional.core s).Holds a → known.eval a = false → left.eval a = true) :
    l ∈ learn (prepare s) known := by
  refine learn_spec.mpr ⟨named,fresh,Bool.eq_false_iff.mpr ?_⟩
  intro survived
  obtain ⟨a,board,off,denies⟩ := (SharedAffineDenialReplay.survives_exact _ covered (group_cover s l)).mp survived
  have contradiction_ : left.eval a = false := off_iff.mpr fun u used =>
    denies_each denies ((group_iff thin).mpr (compatible u used))
  exact Bool.false_ne_true (contradiction_.symm.trans (needed a board off))

theorem search_of_excluded_groups {s : State} {r left right : Clause Nat}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (covered : SharedAffineDenialReplay.Covers (Conditional.core s) r)
    (leftNamed : ∀ l ∈ left,l.1 ∈ s.2.vars) (rightNamed : ∀ l ∈ right,l.1 ∈ s.2.vars)
    (separated : ∀ l ∈ right,∀ u ∈ left,GuardAnchorOrder.Precedes s.2 l u.negate)
    (leftNeeded : ∀ a,s.1.Holds a → r.eval a = false → left.eval a = true)
    (rightNeeded : ∀ a,s.1.Holds a → r.eval a = false → right.eval a = true) :
    search (prepare s) r = true := by
  let c := UnitExchange.prepare s
  let known := r ++ UnitExchange.close (c,r)
  let all := known ++ learn (prepare s) known
  have cover : SharedAffineDenialReplay.Covers (Conditional.core s) known :=
    UnitExchange.covered_step covered (UnitExchange.close_sublist _)
  have coverAll : SharedAffineDenialReplay.Covers (Conditional.core s) all := fun l used =>
    (List.mem_append.mp used).elim (cover l) (learn_cover s known l)
  have original {a : Nat → Bool} (affine : (Conditional.core s).Holds a) : s.1.Holds a :=
    fun e he => affine e (List.mem_append_left _ (List.mem_append_left _ he))
  have deniesR {a : Nat → Bool} (off : known.eval a = false) : r.eval a = false :=
    (append_off_iff.mp off).1
  apply Bool.eq_true_of_not_eq_false
  intro yes
  have remaining : UnitExchange.search c all = false := (Bool.or_eq_false_iff.mp yes).2
  have still : UnitExchange.consistent c (all ++ UnitExchange.close (c,all)) = true := by
    simpa [UnitExchange.search] using remaining
  have aff := (Bool.and_eq_true_iff.mp still).2
  obtain ⟨a,board,denial,_⟩ := (SharedAffineDenialReplay.survives_exact _
    (UnitExchange.covered_step coverAll (UnitExchange.close_sublist _))
    (by intro l empty; contradiction : SharedAffineDenialReplay.Covers (Conditional.core s) [])).mp aff
  have recent := (append_off_iff.mp denial).1
  have before := (append_off_iff.mp recent).1
  have allRight : right.eval a = false := off_iff.mpr fun l hl => by
    by_cases already : l ∈ known
    · exact denies_each before already
    · have added := learns_from_group thin cover (rightNamed l hl) already
        (fun u hu => ⟨leftNamed u hu,separated l hl u hu⟩)
        (fun x model absent => leftNeeded x (original model) (deniesR absent))
      exact denies_each (append_off_iff.mp recent).2 added
  exact Bool.false_ne_true (allRight.symm.trans (rightNeeded a (original board) (deniesR before)))

#print axioms group_iff
#print axioms search_sound
#print axioms learns_from_group
#print axioms search_of_excluded_groups

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Collective
