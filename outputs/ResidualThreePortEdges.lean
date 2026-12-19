import ResidualLowDegreePairNative
import BinaryCoreBarrier

/-! A binary clause on three distinct ports excludes one whole edge of the Boolean cube. -/
namespace CanonicalResidual.ThreePortEdges

open Cslib.Logic.PL

abbrev Ports := Nat × Nat × Nat
abbrev Phase := Bool × Bool × Bool
abbrev Axis := Option Bool
abbrev Edge := Phase × Axis
abbrev Table := List Phase

def names (e : Ports) : List Nat := [e.1,e.2.1,e.2.2]

def pins (e : Ports) (p : Phase) : Clause Nat := [(e.1,p.1),(e.2.1,p.2.1),(e.2.2,p.2.2)]

def view (e : Ports) (a : Nat → Bool) : Phase := (a e.1,a e.2.1,a e.2.2)

def phases : Table := [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
  (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

def axes : List Axis := [none,some false,some true]

def flip (d : Axis) (p : Phase) : Phase :=
  match d with
  | none => (!p.1,p.2)
  | some false => (p.1,!p.2.1,p.2.2)
  | some true => (p.1,p.2.1,!p.2.2)

def lower (d : Axis) (p : Phase) : Phase :=
  match d with
  | none => (false,p.2)
  | some false => (p.1,false,p.2.2)
  | some true => (p.1,p.2.1,false)

def edges : List Edge := axes.flatMap fun d => (phases.filter fun p => p == lower d p).map fun p => (p,d)

def covers (bad : Table) : Bool :=
  phases.all fun p => !(bad.contains p) || axes.any (fun d => bad.contains (flip d p))

def blocked (bad : Table) (q : Edge) : Bool := bad.contains q.1 && bad.contains (flip q.2 q.1)

def denial (e : Ports) (q : Edge) : Clause Nat :=
  let (p,d) := q
  match d with
  | none => [(e.2.1,!p.2.1),(e.2.2,!p.2.2)]
  | some false => [(e.1,!p.1),(e.2.2,!p.2.2)]
  | some true => [(e.1,!p.1),(e.2.1,!p.2.1)]

def summary (e : Ports) (bad : Table) : CNF Nat := (edges.filter (blocked bad)).map (denial e)

theorem phases_complete : ∀ p : Phase, p ∈ phases := by decide +kernel

theorem axes_complete : ∀ d : Axis, d ∈ axes := by decide +kernel

theorem edge_count : edges.length = 12 := by decide +kernel

theorem edge_at : ∀ (p : Phase) (d : Axis), (lower d p,d) ∈ edges := by decide +kernel

theorem edge_ends : ∀ (p : Phase) (d : Axis),
    (lower d p = p ∧ flip d (lower d p) = flip d p) ∨
      (lower d p = flip d p ∧ flip d (lower d p) = p) := by decide +kernel

theorem cover_iff (bad : Table) : covers bad = true ↔ ∀ p ∈ bad, ∃ d, flip d p ∈ bad := by
  constructor
  · intro checked p hp
    have hit := List.all_eq_true.mp checked p (phases_complete p)
    have success : axes.any (fun d => bad.contains (flip d p)) = true := by simpa [hp] using hit
    obtain ⟨d,_,member⟩ := List.any_eq_true.mp success
    exact ⟨d,List.contains_iff_mem.mp member⟩
  · intro check
    apply List.all_eq_true.mpr
    intro p _
    by_cases h : p ∈ bad
    · obtain ⟨d,listed⟩ := check p h
      exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨d,axes_complete d,List.contains_iff_mem.mpr listed⟩))
    · simp [h]

theorem denial_false (e : Ports) (q : Edge) (a : Nat → Bool) :
    (denial e q).eval a = false ↔ view e a = q.1 ∨ view e a = flip q.2 q.1 := by
  obtain ⟨⟨i,j,k⟩,d⟩ := q
  have finite : ∀ (i j k : Bool) (d : Axis) (x y z : Bool),
      (match d with
        | none => (y == !j) || (z == !k)
        | some false => (x == !i) || (z == !k)
        | some true => (x == !i) || (y == !j)) = false ↔
        (x,y,z) = (i,j,k) ∨ (x,y,z) = flip d (i,j,k) := by decide +kernel
  cases d with
  | none => simpa [denial,view,Clause.eval_cons,Literal.eval] using finite i j k none (a e.1) (a e.2.1) (a e.2.2)
  | some b =>
    cases b
    · simpa [denial,view,Clause.eval_cons,Literal.eval] using finite i j k (some false) (a e.1) (a e.2.1) (a e.2.2)
    · simpa [denial,view,Clause.eval_cons,Literal.eval] using finite i j k (some true) (a e.1) (a e.2.1) (a e.2.2)

theorem summary_shape {e : Ports} {bad : Table} {r : Clause Nat} (h : r ∈ summary e bad) :
    r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ names e := by
  obtain ⟨⟨p,d⟩,_,rfl⟩ := List.mem_map.mp h
  cases d with
  | none => simp [denial,names]
  | some b => cases b <;> simp [denial,names]

theorem summary_count (e : Ports) (bad : Table) : (summary e bad).length ≤ 12 := by
  rw [summary,List.length_map,← edge_count]
  exact List.length_filter_le ..

theorem summary_exact {e : Ports} {bad : Table} (checked : covers bad = true) (a : Nat → Bool) :
    (summary e bad).eval a = true ↔ view e a ∉ bad := by
  constructor
  · intro sat h
    obtain ⟨d,near⟩ := (cover_iff bad).mp checked _ h
    let q := (lower d (view e a),d)
    have denies : view e a = q.1 ∨ view e a = flip q.2 q.1 := by
      rcases edge_ends (view e a) d with ⟨left,_⟩ | ⟨_,right⟩
      · exact .inl left.symm
      · exact .inr right.symm
    have hq : q ∈ edges.filter (blocked bad) := by
      refine List.mem_filter.mpr ⟨edge_at ..,?_⟩
      unfold blocked
      rcases edge_ends (view e a) d with ⟨left,right⟩ | ⟨left,right⟩ <;>
        change (bad.contains (lower d (view e a)) && bad.contains (flip d (lower d (view e a)))) = true <;>
        rw [right,left] <;> simp [h,near]
    have yes := (CNF.eval_eq_true_iff ..).mp sat _ (List.mem_map_of_mem hq)
    rw [(denial_false e q a).mpr denies] at yes
    contradiction
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have both := Bool.and_eq_true_iff.mp (List.mem_filter.mp hq).2
    apply Bool.eq_true_of_ne_false
    intro no
    exact ((denial_false e q a).mp no).elim
      (fun eq => yes (eq.symm ▸ List.contains_iff_mem.mp both.1))
      (fun eq => yes (eq.symm ▸ List.contains_iff_mem.mp both.2))

theorem applyPins_away (e : Ports) (p : Phase) (a : Nat → Bool) {v : Nat} (off : v ∉ names e) :
    CNF.applyAssignList (pins e p) a v = a v := by
  simp [names] at off
  simp [pins,Function.update_of_ne,off.1,off.2.1,off.2.2]

theorem view_applyPins {e : Ports} (unique : (names e).Nodup) (p : Phase) (a : Nat → Bool) :
    view e (CNF.applyAssignList (pins e p) a) = p := by
  obtain ⟨x,y,z⟩ := e
  obtain ⟨i,j,k⟩ := p
  simp [names] at unique
  simp [view,pins,Function.update_of_ne,Ne.symm unique.1.1,Ne.symm unique.1.2,Ne.symm unique.2]

theorem view_majority : ∀ p : Phase,
    (BoundaryStates.majority (flip none p).1 (flip (some false) p).1 (flip (some true) p).1,
     BoundaryStates.majority (flip none p).2.1 (flip (some false) p).2.1 (flip (some true) p).2.1,
     BoundaryStates.majority (flip none p).2.2 (flip (some false) p).2.2 (flip (some true) p).2.2) = p := by
  decide +kernel

theorem failure_no_binary {e : Ports} {bad : Table} (unique : (names e).Nodup)
    (fails : covers bad = false) (g : CNF Nat) (width : ∀ r ∈ g, r.length ≤ 2) :
    ¬ ∀ a, GuardedCoreProjection.Projects g (names e) a ↔ view e a ∉ bad := by
  classical
  intro represents
  have gap : ¬ ∀ p ∈ bad, ∃ d, flip d p ∈ bad := by
    intro h
    have passed := (cover_iff bad).mpr h
    rw [fails] at passed
    contradiction
  push Not at gap
  obtain ⟨p,forbidden,neighbors⟩ := gap
  let a (d : Axis) : Nat → Bool := CNF.applyAssignList (pins e (flip d p)) (fun _ => false)
  have sees (d : Axis) : view e (a d) = flip d p := view_applyPins unique ..
  have model (d : Axis) : GuardedCoreProjection.Projects g (names e) (a d) :=
    (represents _).mpr (by rw [sees]; exact neighbors d)
  let m := fun v => BoundaryStates.majority (a none v) (a (some false) v) (a (some true) v)
  have mm : GuardedCoreProjection.Projects g (names e) m :=
    BinaryCoreSummary.projected_majority g (names e) width _ _ _ (model _) (model _) (model _)
  have projected : view e m = p := by
    have readout : view e m = (BoundaryStates.majority (view e (a none)).1 (view e (a (some false))).1
        (view e (a (some true))).1,
        BoundaryStates.majority (view e (a none)).2.1 (view e (a (some false))).2.1 (view e (a (some true))).2.1,
        BoundaryStates.majority (view e (a none)).2.2 (view e (a (some false))).2.2 (view e (a (some true))).2.2) := rfl
    rw [readout,sees none,sees (some false),sees (some true)]
    exact view_majority p
  exact (represents m).mp mm (projected.symm ▸ forbidden)

end CanonicalResidual.ThreePortEdges
