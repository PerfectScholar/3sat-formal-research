import ResidualSemanticSupportChoiceMatchingObstruction

namespace CanonicalResidual.SemanticSupport.ChoiceMatching.Relations.Capacity

set_option maxHeartbeats 1250000
set_option maxRecDepth 19000

/-- Only the first local closure rule is required. Alternating missing edges
will be accounted for by giving a two-row component capacity two. -/
def WedgeClosed (compat : Choice → Choice → Bool) (pool : List Choice) : Prop :=
  ∀ {a b c : Choice}, a ∈ pool → b ∈ pool → c ∈ pool →
    Edge compat a b → Edge compat b c → a.1 ≠ c.1 → Edge compat a c

private def Link (compat : Choice → Choice → Bool) (pool : List Choice) (a b : Choice) : Prop :=
  a ∈ pool ∧ b ∈ pool ∧ Edge compat a b

def Connected (compat : Choice → Choice → Bool) (pool : List Choice) : Choice → Choice → Prop :=
  Relation.EqvGen (Link compat pool)

theorem connected_edge {compat : Choice → Choice → Bool} {pool : List Choice} {a b : Choice}
    (ha : a ∈ pool) (hb : b ∈ pool) (ab : Edge compat a b) : Connected compat pool a b :=
  .rel _ _ ⟨ha,hb,ab⟩

private theorem preserves {compat : Choice → Choice → Bool} {pool : List Choice}
    {P : Choice → Prop} (spreads : ∀ a b, Link compat pool a b → (P a ↔ P b))
    {a b : Choice} (joined : Connected compat pool a b) : P a ↔ P b := by
  induction joined with
  | rel a b h => exact spreads a b h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

private theorem live_right {compat : Choice → Choice → Bool} {pool : List Choice} {a b : Choice}
    (ha : a ∈ pool) (joined : Connected compat pool a b) : b ∈ pool :=
  (preserves (P := (· ∈ pool)) (fun _ _ h => ⟨fun _ => h.2.1,fun _ => h.1⟩) joined).mp ha

private structure Triangle (compat : Choice → Choice → Bool) (pool : List Choice)
    (a b c : Choice) : Prop where
  ha : a ∈ pool
  hb : b ∈ pool
  hc : c ∈ pool
  ab : Edge compat a b
  bc : Edge compat b c
  ac : Edge compat a c

private theorem Triangle.live {compat : Choice → Choice → Bool} {pool : List Choice} {a b c x : Choice}
    (t : Triangle compat pool a b c) (hx : x ∈ [a,b,c]) : x ∈ pool := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact t.ha
  · exact t.hb
  · exact t.hc

private theorem Triangle.between {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ x y, compat x y = compat y x)
    {a b c x y : Choice} (t : Triangle compat pool a b c)
    (hx : x ∈ [a,b,c]) (hy : y ∈ [a,b,c]) (apart : x.1 ≠ y.1) : Edge compat x y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | exact (apart rfl).elim
    | exact t.ab
    | exact t.bc
    | exact t.ac
    | exact edge_symm symm t.ab
    | exact edge_symm symm t.bc
    | exact edge_symm symm t.ac

private theorem Triangle.third {compat : Choice → Choice → Bool} {pool : List Choice} {a b c : Choice}
    (t : Triangle compat pool a b c) (x y : Choice) :
    ∃ z ∈ [a,b,c], x.1 ≠ z.1 ∧ y.1 ≠ z.1 := by
  by_contra missing
  push Not at missing
  have ca := missing a (by simp)
  have cb := missing b (by simp)
  have cc := missing c (by simp)
  have ab := edge_rows t.ab
  have bc := edge_rows t.bc
  have ac := edge_rows t.ac
  omega

private def Attached (compat : Choice → Choice → Bool) (a b c x : Choice) : Prop :=
  ∀ z ∈ [a,b,c], x.1 ≠ z.1 → Edge compat x z

private theorem attached_spreads {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ x y, compat x y = compat y x) (closed : WedgeClosed compat pool)
    {a b c : Choice} (t : Triangle compat pool a b c)
    {x y : Choice} (hx : x ∈ pool) (hy : y ∈ pool) (xy : Edge compat x y)
    (attached : Attached compat a b c x) : Attached compat a b c y := by
  intro z hz apart
  have yx := edge_symm symm xy
  by_cases same : x.1 = z.1
  · obtain ⟨d,hd,xd,yd⟩ := t.third x y
    have dz := t.between symm hd hz (fun eq => xd (same.trans eq.symm))
    have yToD := closed hy hx (t.live hd) yx (attached d hd xd) yd
    exact closed hy (t.live hd) (t.live hz) yToD dz apart
  · exact closed hy hx (t.live hz) yx (attached z hz same) apart

private theorem triangle_component_complete {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ x y, compat x y = compat y x) (closed : WedgeClosed compat pool)
    {a b c x y : Choice} (t : Triangle compat pool a b c)
    (cx : Connected compat pool a x) (cy : Connected compat pool a y) (apart : x.1 ≠ y.1) :
    Edge compat x y := by
  have initial : Attached compat a b c a := fun z hz ne => t.between symm (by simp) hz ne
  have follows {q : Choice} (joined : Connected compat pool a q) : Attached compat a b c q := by
    apply (preserves (P := Attached compat a b c) ?_ joined).mp initial
    intro i j h
    exact ⟨attached_spreads symm closed t h.1 h.2.1 h.2.2,
      attached_spreads symm closed t h.2.1 h.1 (edge_symm symm h.2.2)⟩
  obtain ⟨p,hp,xp,yp⟩ := t.third x y
  exact closed (live_right t.ha cx) (t.live hp) (live_right t.ha cy)
    (follows cx p hp xp) (edge_symm symm (follows cy p hp yp)) apart

private theorem isolated_singleton {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ x y, compat x y = compat y x) {a b : Choice}
    (no : ∀ x ∈ pool, ¬ Edge compat a x) (joined : Connected compat pool a b) : b = a := by
  apply (preserves (P := (· = a)) ?_ joined).mp rfl
  intro x y h
  constructor
  · rintro rfl
    exact (no y h.2.1 h.2.2).elim
  · rintro rfl
    exact (no x h.1 (edge_symm symm h.2.2)).elim

/-- A nonconflicting cross-row pair in one component confines that entire
component to its two rows, provided every cross-row wedge closes. -/
theorem component_two_rows {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ x y, compat x y = compat y x) (closed : WedgeClosed compat pool)
    {a b : Choice} (ha : a ∈ pool) (joined : Connected compat pool a b)
    (apart : a.1 ≠ b.1) (compatible : ¬ Edge compat a b) {z : Choice}
    (seen : Connected compat pool a z) : z.1 = a.1 ∨ z.1 = b.1 := by
  classical
  have noTriangle {x y t : Choice} (near : Connected compat pool a x)
      (tri : Triangle compat pool x y t) : False :=
    compatible (triangle_component_complete symm closed tri
      (.symm _ _ near) (.trans _ _ _ (.symm _ _ near) joined) apart)
  obtain ⟨c,hc,ac⟩ : ∃ c ∈ pool, Edge compat a c := by
    by_contra no
    push Not at no
    exact apart (congrArg Prod.fst (isolated_singleton symm no joined)).symm
  have neighbor_row {x y t : Choice} (xNear : Connected compat pool a x)
      (hx : x ∈ pool) (hy : y ∈ pool) (ht : t ∈ pool)
      (xy : Edge compat x y) (yt : Edge compat y t) : t.1 = x.1 := by
    by_contra different
    exact noTriangle xNear ⟨hx,hy,ht,xy,yt,closed hx hy ht xy yt (fun eq => different eq.symm)⟩
  let confined := fun x =>
    (x.1 = a.1 ∧ ∀ y ∈ pool, Edge compat x y → y.1 = c.1) ∨
    (x.1 = c.1 ∧ ∀ y ∈ pool, Edge compat x y → y.1 = a.1)
  have start : confined a := .inl ⟨rfl,fun y hy ay =>
    neighbor_row (connected_edge ha hc ac) hc ha hy (edge_symm symm ac) ay⟩
  have stays {x y : Choice} (near : Connected compat pool a x)
      (hx : x ∈ pool) (hy : y ∈ pool) (xy : Edge compat x y) (inside : confined x) : confined y := by
    rcases inside with ⟨row,neighbors⟩ | ⟨row,neighbors⟩
    · exact .inr ⟨neighbors y hy xy,fun t ht yt => (neighbor_row near hx hy ht xy yt).trans row⟩
    · exact .inl ⟨neighbors y hy xy,fun t ht yt => (neighbor_row near hx hy ht xy yt).trans row⟩
  have every {x : Choice} (near : Connected compat pool a x) : confined x := by
    let inv := fun x => Connected compat pool a x ∧ confined x
    have step : ∀ x y, Link compat pool x y → (inv x ↔ inv y) := by
      intro x y h
      have forward : Connected compat pool x y := .rel _ _ h
      have back : Connected compat pool y x := .symm _ _ forward
      refine ⟨fun ⟨near,inside⟩ => ⟨.trans _ _ _ near forward,stays near h.1 h.2.1 h.2.2 inside⟩,?_⟩
      exact fun ⟨near,inside⟩ =>
        ⟨.trans _ _ _ near back,stays near h.2.1 h.1 (edge_symm symm h.2.2) inside⟩
    exact ((preserves step near).mp ⟨.refl _,start⟩).2
  have rowsB := (every joined).resolve_left (fun h => apart h.1.symm)
  exact (every seen).elim (fun h => .inl h.1) (fun h => .inr (h.1.trans rowsB.1.symm))

end CanonicalResidual.SemanticSupport.ChoiceMatching.Relations.Capacity
