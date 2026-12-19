import ResidualColourPaletteBoundaryGateWitnessPathEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSparse

open Cslib.Logic.PL
open Support (Scope Table)
open WitnessPath (Edges Supported initial close)
open WitnessSplit (Covered)

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

abbrev Row := Clause Nat
abbrev Link := Row × Row
abbrev Links := List Link
abbrev Graph := CNF Nat × Links
abbrev FillJob := (Links × Graph) × Row

def liveRow (q : Edges × Row) : Row := q.2.filter fun p => q.1.contains (p,p)

def liveRows (q : CNF Nat × Edges) : CNF Nat :=
  (q.1.map fun r => liveRow (q.2,r)).dedup

def links (rs : CNF Nat) : Links :=
  rs.flatMap fun r => (rs.filter (· != r)).map (r, ·)

def conflict (q : Table × Link) : Bool :=
  !(q.2.1.all fun p => q.2.2.all fun l => WitnessSeparator.compatibleWith ((q.1,p),l))

def graph (q : Scope × Edges) : Graph :=
  let rs := liveRows (q.1.2,q.2)
  (rs,(links rs).filter fun e => conflict (q.1.1,e))

def adjacent (q : Links × Link) : Bool :=
  q.1.contains q.2 || q.1.contains (q.2.2,q.2.1)

def neighbors (q : Graph × Row) : CNF Nat :=
  q.1.1.filter fun r => r != q.2 && adjacent (q.1.2,(q.2,r))

def pick (g : Graph) : Option Row :=
  g.1.find? fun r => decide ((neighbors (g,r)).length ≤ 2)

def remaining (q : Graph × Row) : CNF Nat := q.1.1.filter (· != q.2)

def keep (q : (Graph × Row) × Link) : Bool :=
  let g := q.1.1
  let r := q.1.2
  let e := q.2
  e.1 != r && e.2 != r && (adjacent (g.2,e) ||
    (adjacent (g.2,(r,e.1)) && adjacent (g.2,(r,e.2))))

def fill (q : FillJob) : Graph :=
  (remaining (q.1.2,q.2),q.1.1.filter fun e => keep ((q.1.2,q.2),e))

def advance (q : Links × Graph) : Graph :=
  (pick q.2).elim q.2 fun r => fill (q,r)

def sweep (g : Graph) : Graph := (fun state => advance (links g.1,state))^[g.1.length] g

def finish (q : Scope × Edges) : Option Bool :=
  if WitnessPath.killed (q.1.2,q.2) then some false
  else if (sweep (graph q)).1.isEmpty then some true else none

def solve (s : Scope) : Option Bool := finish (s,close (s.2,initial s))

structure Regular (es : Edges) : Prop where
  symm : ∀ {p q : Literal Nat},(p,q) ∈ es → (q,p) ∈ es
  diagonal : ∀ {p q : Literal Nat},(p,q) ∈ es → (p,p) ∈ es ∧ (q,q) ∈ es

theorem initial_regular (s : Scope) : Regular (initial s) := by
  constructor
  · intro p q used
    obtain ⟨hp,hq,pp,qq,pq,qp⟩ := WitnessPairLearning.edges_exact.mp used
    exact WitnessPairLearning.edges_exact.mpr ⟨hq,hp,qq,pp,qp,pq⟩
  · intro p q used
    obtain ⟨hp,hq,pp,qq,_,_⟩ := WitnessPairLearning.edges_exact.mp used
    exact ⟨WitnessPairLearning.edges_exact.mpr ⟨hp,hp,pp,pp,pp,pp⟩,
      WitnessPairLearning.edges_exact.mpr ⟨hq,hq,qq,qq,qq,qq⟩⟩

theorem step_regular {es : Edges} (good : Regular es) (rs : CNF Nat) : Regular (WitnessPath.step rs es) := by
  constructor
  · intro p q used
    obtain ⟨edge,stay⟩ := List.mem_filter.mp used
    refine List.mem_filter.mpr ⟨good.symm edge,(WitnessPath.survives_exact _).mpr ?_⟩
    intro r hr
    obtain ⟨l,hl,hp,hq⟩ := (WitnessPath.survives_exact (((rs,es),(p,q)))).mp stay r hr
    exact ⟨l,hl,hq,hp⟩
  · intro p q used
    obtain ⟨edge,stay⟩ := List.mem_filter.mp used
    obtain ⟨pp,qq⟩ := good.diagonal edge
    have all := (WitnessPath.survives_exact (((rs,es),(p,q)))).mp stay
    refine ⟨List.mem_filter.mpr ⟨pp,(WitnessPath.survives_exact _).mpr ?_⟩,
      List.mem_filter.mpr ⟨qq,(WitnessPath.survives_exact _).mpr ?_⟩⟩
    · intro r hr
      obtain ⟨l,hl,hp,_⟩ := all r hr
      exact ⟨l,hl,hp,hp⟩
    · intro r hr
      obtain ⟨l,hl,_,hq⟩ := all r hr
      exact ⟨l,hl,hq,hq⟩

theorem close_regular {q : WitnessPath.State} (good : Regular q.2) : Regular (close q) := by
  have keep (n : Nat) : Regular ((WitnessPath.step q.1)^[n] q.2) := by
    induction n with
    | zero => exact good
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_regular ih q.1
  exact keep _

theorem liveRow_exact {es : Edges} {r : Row} {p : Literal Nat} :
    p ∈ liveRow (es,r) ↔ p ∈ r ∧ (p,p) ∈ es := by
  simp only [liveRow,List.mem_filter,List.contains_iff_mem]

theorem live_support {rs : CNF Nat} {es : Edges} (good : Regular es)
    (valid : Supported rs es) : Supported (liveRows (rs,es)) es := by
  intro e he r hr
  obtain ⟨before,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨p,hp,ap,bp⟩ := valid e he before used
  exact ⟨p,liveRow_exact.mpr ⟨hp,(good.diagonal ap).2⟩,ap,bp⟩

theorem live_nonempty {rs : CNF Nat} {es : Edges}
    (notKilled : WitnessPath.killed (rs,es) ≠ true) {r : Row} (used : r ∈ liveRows (rs,es)) :
    r ≠ [] := by
  obtain ⟨before,listed,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  intro empty
  have dead : (before.any fun p => es.contains (p,p)) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨p,hp,pp⟩ := List.any_eq_true.mp found
    exact List.not_mem_nil (empty ▸ liveRow_exact.mpr ⟨hp,List.contains_iff_mem.mp pp⟩)
  have flag : (!(before.any fun p => es.contains (p,p))) = true := by rw [dead]; rfl
  exact notKilled (List.any_eq_true.mpr ⟨before,listed,flag⟩)

theorem links_exact {rs : CNF Nat} {u v : Row} :
    (u,v) ∈ links rs ↔ u ∈ rs ∧ v ∈ rs ∧ v ≠ u := by
  simp only [links,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq,bne_iff_ne]
  constructor
  · rintro ⟨a,ha,b,⟨hb,away⟩,rfl,rfl⟩
    exact ⟨ha,hb,away⟩
  · rintro ⟨hu,hv,away⟩
    exact ⟨u,hu,v,⟨hv,away⟩,rfl,rfl⟩

theorem adjacent_exact {ls : Links} {u v : Row} :
    adjacent (ls,(u,v)) = true ↔ (u,v) ∈ ls ∨ (v,u) ∈ ls := by
  simp only [adjacent,Bool.or_eq_true,List.contains_iff_mem]

private theorem adjacent_symm (ls : Links) (u v : Row) :
    adjacent (ls,(u,v)) = true ↔ adjacent (ls,(v,u)) = true := by
  simp only [adjacent_exact,or_comm]

private theorem neighbor_mem {g : Graph} {r a : Row} :
    a ∈ neighbors (g,r) ↔ a ∈ g.1 ∧ a ≠ r ∧ adjacent (g.2,(r,a)) = true := by
  simp only [neighbors,List.mem_filter,Bool.and_eq_true,bne_iff_ne]

private theorem remaining_mem {g : Graph} {r a : Row} :
    a ∈ remaining (g,r) ↔ a ∈ g.1 ∧ a ≠ r := by
  simp only [remaining,List.mem_filter,bne_iff_ne]

private theorem keep_exact {g : Graph} {r u v : Row} :
    keep ((g,r),(u,v)) = true ↔ u ≠ r ∧ v ≠ r ∧
      (adjacent (g.2,(u,v)) = true ∨
        (adjacent (g.2,(r,u)) = true ∧ adjacent (g.2,(r,v)) = true)) := by
  simp only [keep,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
  tauto

private theorem fill_edge {whole : CNF Nat} {g : Graph} {r u v : Row}
    (outer : g.1 ⊆ whole) (hu : u ∈ g.1) (hv : v ∈ g.1) (ur : u ≠ r) (vr : v ≠ r) (uv : u ≠ v)
    (edge : adjacent (g.2,(u,v)) = true ∨
      (adjacent (g.2,(r,u)) = true ∧ adjacent (g.2,(r,v)) = true)) :
    adjacent ((fill ((links whole,g),r)).2,(u,v)) = true :=
  adjacent_exact.mpr (Or.inl (List.mem_filter.mpr
    ⟨links_exact.mpr ⟨outer hu,outer hv,uv.symm⟩,keep_exact.mpr ⟨ur,vr,edge⟩⟩))

def Marked (es : Edges) (g : Graph) (a : Row → Literal Nat) : Prop :=
  (∀ r ∈ g.1,a r ∈ r ∧ (a r,a r) ∈ es) ∧
    ∀ r ∈ g.1,∀ t ∈ g.1,r ≠ t → adjacent (g.2,(r,t)) = true → (a r,a t) ∈ es

private theorem find_value {es : Edges} {g : Graph} {whole base : CNF Nat} {r : Row}
    (outer : g.1 ⊆ whole) (roots : g.1 ⊆ base)
    (live : ∀ t ∈ base,t ≠ []) (diagonals : ∀ t ∈ base,∀ p ∈ t,(p,p) ∈ es)
    (valid : Supported base es) (rt : r ∈ g.1) (small : (neighbors (g,r)).length ≤ 2)
    {a : Row → Literal Nat} (picked : Marked es (fill ((links whole,g),r)) a) :
    ∃ p ∈ r,(p,p) ∈ es ∧ ∀ t ∈ neighbors (g,r),(a t,p) ∈ es := by
  let ns := neighbors (g,r)
  have next {t : Row} (used : t ∈ ns) : t ∈ (fill ((links whole,g),r)).1 := by
    obtain ⟨inOld,away,_⟩ := neighbor_mem.mp used
    exact remaining_mem.mpr ⟨inOld,away⟩
  have join {u v : Row} (hu : u ∈ ns) (hv : v ∈ ns) : (a u,a v) ∈ es := by
    by_cases same : u = v
    · subst v
      exact (picked.1 u (next hu)).2
    · obtain ⟨uOld,uAway,uNear⟩ := neighbor_mem.mp hu
      obtain ⟨vOld,vAway,vNear⟩ := neighbor_mem.mp hv
      exact picked.2 u (next hu) v (next hv) same
        (fill_edge outer uOld vOld uAway vAway same (Or.inr ⟨uNear,vNear⟩))
  change ns.length ≤ 2 at small
  change ∃ p ∈ r,(p,p) ∈ es ∧ ∀ t ∈ ns,(a t,p) ∈ es
  cases h : ns with
  | nil =>
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (live r (roots rt))
    exact ⟨p,hp,diagonals r (roots rt) p hp,by simp⟩
  | cons u rest =>
    have inU : u ∈ ns := h.symm ▸ List.mem_cons_self
    cases rest with
    | nil =>
      obtain ⟨p,hp,ap,_⟩ := valid (a u,a u) (join inU inU) r (roots rt)
      exact ⟨p,hp,diagonals r (roots rt) p hp,fun _ ht => List.mem_singleton.mp ht ▸ ap⟩
    | cons v tail =>
      have none : tail = [] := List.length_eq_zero_iff.mp (by
        have length : (u :: v :: tail).length ≤ 2 := h ▸ small
        simp only [List.length_cons] at length
        omega)
      subst tail
      have inV : v ∈ ns := h.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨p,hp,ap,bp⟩ := valid (a u,a v) (join inU inV) r (roots rt)
      refine ⟨p,hp,diagonals r (roots rt) p hp,?_⟩
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl <;> assumption

theorem fill_lifts {es : Edges} {whole base : CNF Nat} {g : Graph} {r : Row}
    (outer : g.1 ⊆ whole) (roots : g.1 ⊆ base)
    (live : ∀ t ∈ base,t ≠ []) (diags : ∀ t ∈ base,∀ p ∈ t,(p,p) ∈ es)
    (valid : Supported base es) (good : Regular es)
    (rt : r ∈ g.1) (small : (neighbors (g,r)).length ≤ 2)
    {a : Row → Literal Nat} (marked : Marked es (fill ((links whole,g),r)) a) :
    ∃ assign,Marked es g assign := by
  obtain ⟨p,hp,pp,fits⟩ := find_value outer roots live diags valid rt small marked
  let assign (t : Row) := if t = r then p else a t
  have next {t : Row} (used : t ∈ g.1) (away : t ≠ r) : t ∈ (fill ((links whole,g),r)).1 :=
    remaining_mem.mpr ⟨used,away⟩
  refine ⟨assign,?_,?_⟩
  · intro t ht
    by_cases eq : t = r
    · subst t
      simpa only [assign,ite_true] using And.intro hp pp
    · simpa only [assign,ite_eq_right eq] using marked.1 t (next ht eq)
  · intro u hu v hv different edge
    by_cases left : u = r
    · subst u
      have around : v ∈ neighbors (g,r) := neighbor_mem.mpr ⟨hv,different.symm,edge⟩
      simpa only [assign,ite_true,ite_eq_right different.symm] using good.symm (fits v around)
    · by_cases right : v = r
      · subst v
        have around : u ∈ neighbors (g,r) := neighbor_mem.mpr
          ⟨hu,left,(adjacent_symm _ _ _).mp edge⟩
        simpa only [assign,ite_eq_right left,ite_true] using fits u around
      · have copied := fill_edge outer hu hv left right different (Or.inl edge)
        simpa only [assign,ite_eq_right left,ite_eq_right right] using
          marked.2 u (next hu left) v (next hv right) different copied

theorem advance_rows (full : Links) (g : Graph) : (advance (full,g)).1.Sublist g.1 := by
  cases h : pick g with
  | none => simp [advance,h]
  | some r => simpa only [advance,h,Option.elim_some,fill,remaining] using
      (List.filter_sublist (l := g.1) (p := (· != r)))

theorem advance_links {full : Links} {g : Graph} (bounded : g.2.Sublist full) :
    (advance (full,g)).2.Sublist full := by
  cases h : pick g with
  | none => simpa only [advance,h,Option.elim_none] using bounded
  | some r => simpa only [advance,h,Option.elim_some,fill] using
      (List.filter_sublist (l := full) (p := fun e => keep ((g,r),e)))

theorem sweep_lifts {es : Edges} {g : Graph}
    (allLive : ∀ r ∈ g.1,r ≠ []) (diags : ∀ r ∈ g.1,∀ p ∈ r,(p,p) ∈ es)
    (valid : Supported g.1 es) (good : Regular es) (empty : (sweep g).1 = []) :
    ∃ a,Marked es g a := by
  let tick (w : Graph) := advance (links g.1,w)
  have lift (n : Nat) (v : Graph) (subset : v.1 ⊆ g.1)
      (result : (tick^[n] v).1 = []) : ∃ a,Marked es v a := by
    induction n generalizing v with
    | zero =>
      exact ⟨fun _ => (0,false),by simp only [Function.iterate_zero_apply] at result; simp [Marked,result]⟩
    | succ n ih =>
      have lower : (tick v).1 ⊆ g.1 := fun p hp => subset ((advance_rows ..).subset hp)
      obtain ⟨a,ha⟩ := ih (tick v) lower (by rwa [Function.iterate_succ_apply] at result)
      cases h : pick v with
      | none => exact ⟨a,by simpa only [tick,advance,h,Option.elim_none] using ha⟩
      | some r =>
        have point : v.1.find? (fun r => decide ((neighbors (v,r)).length ≤ 2)) = some r := h
        have small := of_decide_eq_true (List.find?_some
          (p := fun r => decide ((neighbors (v,r)).length ≤ 2)) point)
        exact fill_lifts subset subset allLive diags valid good (List.mem_of_find?_eq_some point) small
          (by simpa only [tick,advance,h,Option.elim_some] using ha)
  exact lift _ g (fun _ h => h) empty

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSparse
