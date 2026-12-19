import ResidualPhaseComponentDecision

namespace CanonicalResidual.ProjectionWidth.Component

open Cslib.Logic.PL Cslib.Complexity
open Unate (Phases names model)
open Implicate (Binary pair)

def equalityRows (u v : Nat) : CNF Nat := [[(u,false),(v,true)],[(v,false),(u,true)]]

def rowLinks (r : Clause Nat) : CNF Nat := r.tail.flatMap (fun l => equalityRows (r.headD (0,false)).1 l.1)

def links (f : CNF Nat) : CNF Nat := f.flatMap rowLinks

def linked (g : CNF Nat) (u v : Nat) : Bool := JointPivot.implies (g,equalityRows u v)

def zone (f g : CNF Nat) (u : Nat) : List Nat := f.distinctVars.filter (linked g u)

def zones (f : CNF Nat) : List (List Nat) := (f.distinctVars.map (zone f (links f))).dedup

def union (p : Phases) : CNF Nat := p.1 ++ p.2

def slice (p : Phases) (s : List Nat) : Phases :=
  (TwoTerminal.localRows p.1 s,TwoTerminal.localRows p.2 s)

def discover (p : Phases) : Board := (zones (union p)).map (slice p)

theorem equalityRows_eval (u v : Nat) (a : Nat → Bool) :
    (equalityRows u v).eval a = true ↔ a u = a v := by
  cases hu : a u <;> cases hv : a v <;> simp [equalityRows,CNF.eval_cons,Clause.eval_cons,Literal.eval,hu,hv]

theorem links_binary (f : CNF Nat) : ∀ r ∈ links f, r.length ≤ 2 := by
  intro r used
  obtain ⟨r0,_,on⟩ := List.mem_flatMap.mp used
  obtain ⟨l,_,base⟩ := List.mem_flatMap.mp on
  rcases List.mem_cons.mp base with rfl | tail
  · simp
  · cases List.mem_singleton.mp tail
    simp

theorem linked_spec {g : CNF Nat} (shape : ∀ r ∈ g, r.length ≤ 2) (u v : Nat) :
    linked g u v = true ↔ ∀ a, g.eval a = true → a u = a v := by
  rw [linked, JointPivot.implies_spec _ _ shape]
  simp only [equalityRows_eval]

private theorem neighbors_same {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {l t : Literal Nat}
    (hl : l ∈ r) (ht : t ∈ r) (a : Nat → Bool) (ok : (links f).eval a = true) : a l.1 = a t.1 := by
  rcases r with _ | ⟨head,tail⟩
  · simp at hl
  have all (x : Literal Nat) (hx : x ∈ head::tail) : a head.1 = a x.1 := by
    rcases List.mem_cons.mp hx with rfl | on
    · rfl
    have models : (equalityRows head.1 x.1).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      exact (CNF.eval_eq_true_iff ..).mp ok c
        (List.mem_flatMap.mpr ⟨head::tail,hr,List.mem_flatMap.mpr ⟨x,on,hc⟩⟩)
    exact (equalityRows_eval ..).mp models
  exact (all l hl).symm.trans (all t ht)

theorem zone_mem {f : CNF Nat} {u v : Nat} :
    v ∈ zone f (links f) u ↔ v ∈ f.distinctVars ∧ ∀ a, (links f).eval a = true → a u = a v := by
  simp only [zone,List.mem_filter, linked_spec (links_binary f)]

theorem zone_seed {f : CNF Nat} {u : Nat} (used : u ∈ f.distinctVars) : u ∈ zone f (links f) u :=
  zone_mem.mpr ⟨used,fun _ _ => rfl⟩

theorem zone_holds_row {f : CNF Nat} {u : Nat} {r : Clause Nat}
    (used : r ∈ f) {l m : Literal Nat} (near : l ∈ r) (target : m ∈ r)
    (inside : l.1 ∈ zone f (links f) u) : m.1 ∈ zone f (links f) u := by
  have names := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,m.2,target⟩)
  exact zone_mem.mpr ⟨names,fun a ok => ((zone_mem.mp inside).2 a ok).trans (neighbors_same used near target a ok)⟩

theorem zone_eq_on_overlap {f : CNF Nat} {u v x : Nat} (one : x ∈ zone f (links f) u)
    (two : x ∈ zone f (links f) v) : zone f (links f) u = zone f (links f) v := by
  have shared (a : Nat → Bool) (ok : (links f).eval a = true) : a u = a v :=
    ((zone_mem.mp one).2 a ok).trans ((zone_mem.mp two).2 a ok).symm
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  rw [linked_spec (links_binary f),linked_spec (links_binary f)]
  exact ⟨fun h a ok => (shared a ok).symm.trans (h a ok),fun h a ok => (shared a ok).trans (h a ok)⟩

theorem zone_in_zones {f : CNF Nat} {u : Nat} (used : u ∈ f.distinctVars) :
    zone f (links f) u ∈ zones f := List.mem_dedup.mpr (List.mem_map_of_mem used)

private theorem zone_offer {f : CNF Nat} {s : List Nat} (used : s ∈ zones f) :
    ∃ u ∈ f.distinctVars, zone f (links f) u = s :=
  List.mem_map.mp (List.mem_dedup.mp used)

private theorem zones_apart (f : CNF Nat) : (zones f).Pairwise (fun a b => ∀ v ∈ a, v ∉ b) := by
  have members (a b : List Nat) (ha : a ∈ zones f) (hb : b ∈ zones f) (apart : a ≠ b) : ∀ v ∈ a, v ∉ b := by
    intro v inA inB
    obtain ⟨u,_,rfl⟩ := zone_offer ha
    obtain ⟨w,_,rfl⟩ := zone_offer hb
    exact apart (zone_eq_on_overlap inA inB)
  have prove (parts : List (List Nat)) (sub : parts ⊆ zones f) (unique : parts.Nodup) :
      parts.Pairwise (fun a b => ∀ v ∈ a, v ∉ b) := by
    induction parts with
    | nil => simp
    | cons h t ih =>
      obtain ⟨current,rest⟩ := List.nodup_cons.mp unique
      refine List.pairwise_cons.mpr ⟨?_, ih (fun _ ht => sub (List.mem_cons_of_mem _ ht)) rest⟩
      exact fun b hb => members h b (sub List.mem_cons_self) (sub (List.mem_cons_of_mem _ hb))
        (fun eq => current (eq ▸ hb))
  exact prove _ (fun _ h => h) (List.nodup_dedup _)

private theorem side_slice (p : Phases) (s : List Nat) (b : Bool) :
    side (slice p s) b = TwoTerminal.localRows (side p b) s := by cases b <;> rfl

private theorem side_union {p : Phases} {r : Clause Nat} {b : Bool} (used : r ∈ side p b) :
    r ∈ union p := by
  cases b
  · exact List.mem_append_left _ used
  · exact List.mem_append_right _ used

theorem slice_names {p : Phases} {s : List Nat} (hs : s ∈ zones (union p)) :
    names (slice p s) ⊆ s := by
  intro v used
  obtain ⟨b,vb⟩ := in_names.mp used
  rw [side_slice] at vb
  obtain ⟨r,hr,sign,hit⟩ := CNF.mem_vars.mp vb
  obtain ⟨seen,j,hj,near⟩ := TwoTerminal.mem_local.mp hr
  obtain ⟨u,_,rfl⟩ := zone_offer hs
  exact zone_holds_row (side_union seen) hj hit near

theorem discover_disjoint (p : Phases) : DisjointBoard (discover p) := by
  have lifted (bs : List (List Nat)) (sub : bs ⊆ zones (union p))
      (good : bs.Pairwise (fun a b => ∀ v ∈ a, v ∉ b)) : DisjointBoard (bs.map (slice p)) := by
    induction bs with
    | nil => simp [DisjointBoard]
    | cons hd tl ih =>
      obtain ⟨apart,rest⟩ := List.pairwise_cons.mp good
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) rest⟩
      intro q hq v live dead
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
      exact apart s hs v (slice_names (sub List.mem_cons_self) live)
        (slice_names (sub (List.mem_cons_of_mem _ hs)) dead)
  exact lifted _ (fun _ h => h) (zones_apart _)

theorem discover_binary {p : Phases} (h : Binary p) : ∀ q ∈ discover p, Binary q := by
  intro q hq
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq
  exact ⟨fun r h0 => h.1 r (TwoTerminal.mem_local.mp h0).1,
    fun r h1 => h.2 r (TwoTerminal.mem_local.mp h1).1⟩

theorem discover_rows {p : Phases} (sat : BothSat p) (b : Bool) (r : Clause Nat) :
    r ∈ collect (discover p) b ↔ r ∈ side p b := by
  constructor
  · intro used
    obtain ⟨q,hq,seen⟩ := List.mem_flatMap.mp used
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq
    rw [side_slice] at seen
    exact (TwoTerminal.mem_local.mp seen).1
  · intro used
    have live : (side p b).Satisfiable := by cases b; exacts [sat.1,sat.2]
    obtain ⟨a,good⟩ := live
    have nonempty : r ≠ [] := fun eq => by
      have h := (CNF.eval_eq_true_iff ..).mp good r used
      simp [eq] at h
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r nonempty
    have home := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,side_union used,l.2,hl⟩)
    let region := zone (union p) (links (union p)) l.1
    have hq : slice p region ∈ discover p := List.mem_map_of_mem (zone_in_zones home)
    apply List.mem_flatMap.mpr
    exact ⟨slice p region,hq,by rw [side_slice]; exact TwoTerminal.mem_local.mpr ⟨used,l,hl,zone_seed home⟩⟩

theorem discover_names {p : Phases} (sat : BothSat p) (v : Nat) :
    v ∈ names (join (discover p)) ↔ v ∈ names p := by
  simp only [in_names,side_join,CNF.mem_vars,discover_rows sat]

theorem discover_side_eval {p : Phases} (sat : BothSat p) (b : Bool) (a : Nat → Bool) :
    (collect (discover p) b).eval a = (side p b).eval a := by
  rw [Bool.eq_iff_iff]
  simp only [CNF.eval_eq_true_iff,discover_rows sat]

theorem discover_width {p : Phases} (sat : BothSat p) :
    Unate.WidthThree (join (discover p)) ↔ Unate.WidthThree p := by
  have same (a : Nat → Bool) : model (join (discover p)) a ↔ model p a := by
    change (CNF.eval a (collect (discover p) false) = true ∨ CNF.eval a (collect (discover p) true) = true) ↔ _
    rw [discover_side_eval sat,discover_side_eval sat]
    rfl
  constructor
  · rintro ⟨g,cap,scope,good⟩
    exact ⟨g,cap,fun v hv => (discover_names sat v).mp (scope hv),fun a => (good a).trans (same a)⟩
  · rintro ⟨g,cap,scope,good⟩
    exact ⟨g,cap,fun v hv => (discover_names sat v).mpr (scope hv),fun a => (good a).trans (same a).symm⟩

theorem discover_both {p : Phases} (sat : BothSat p) : BothSat (join (discover p)) := by
  obtain ⟨a,left⟩ := sat.1
  obtain ⟨b,right⟩ := sat.2
  exact ⟨⟨a,(discover_side_eval sat false a).trans left⟩,⟨b,(discover_side_eval sat true b).trans right⟩⟩

def recognize (k : Nat) (p : Phases) : Option Bool :=
  if Mixed.binary p then
    if both p then decidePrepared k ((discover p).map pair) else some true
  else none

theorem recognize_exact {p : Phases} {k : Nat} {b : Bool} (h : recognize k p = some b) :
    b = true ↔ Unate.WidthThree p := by
  unfold recognize at h
  split at h
  · rename_i admits
    have width := (Mixed.binary_spec p).mp admits
    split at h
    · rename_i yes
      have sat := (both_exact width).mp yes
      have answer : recognizeBoard k (discover p) = some b := by
        rwa [recognizeBoard,ite_eq_left ((both_exact (join_binary (discover_binary width))).mpr (discover_both sat))]
      exact (recognizeBoard_exact (discover_disjoint p) (discover_binary width) answer).trans (discover_width sat)
    · rename_i no
      cases Option.some.inj h
      exact ⟨fun _ => unsat_easy width (fun sat => no ((both_exact width).mpr sat)),fun _ => rfl⟩
  · contradiction

theorem recognize_total {p : Phases} {k : Nat} (width : Binary p)
    (cap : ∀ q ∈ discover p, (Mixed.impure (pair q)).length ≤ k) : (recognize k p).isSome = true := by
  rw [recognize, ite_eq_left ((Mixed.binary_spec p).mpr width)]
  split
  · rename_i sat
    have joined := (both_exact (join_binary (discover_binary width))).mpr (discover_both ((both_exact width).mp sat))
    have done := recognizeBoard_total k cap
    rwa [recognizeBoard,ite_eq_left joined] at done
  · rfl

def summarize (k : Nat) (p : Phases) : Option (CNF Nat) :=
  if recognize k p == some true then some (Unate.emit (pair p)) else none

theorem summarize_exact {p : Phases} {k : Nat} {g : CNF Nat} (found : summarize k p = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ g.vars ⊆ names p ∧ ∀ a, g.eval a = true ↔ model p a := by
  unfold summarize at found
  split at found
  · rename_i approved
    have hit := beq_iff_eq.mp approved
    have width := (recognize_exact hit).mp rfl
    have binary : Mixed.binary p = true := by
      by_contra fail
      simp [recognize,fail] at hit
    have shape := (Mixed.binary_spec p).mp binary
    let cap := (Mixed.impure (pair p)).length
    have no : Mixed.hasHole cap (pair p) = false := Bool.eq_false_iff.mpr
      (fun h => (Mixed.hasHole_exact shape (le_refl cap)).mp h width)
    have reference : Mixed.summarize cap p = some (Unate.emit (pair p)) := by
      simp [Mixed.summarize,Mixed.summarizeBasis,binary,cap,no]
    cases Option.some.inj found
    exact Mixed.summarize_exact reference
  · contradiction

end CanonicalResidual.ProjectionWidth.Component

#print axioms CanonicalResidual.ProjectionWidth.Component.discover_width
#print axioms CanonicalResidual.ProjectionWidth.Component.recognize_exact
#print axioms CanonicalResidual.ProjectionWidth.Component.recognize_total
#print axioms CanonicalResidual.ProjectionWidth.Component.summarize_exact
