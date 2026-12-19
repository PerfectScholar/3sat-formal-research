import ResidualFanoExteriorProjection

/-! Keep all keyed completions at a shared three-vertex seed. -/
namespace CanonicalResidual.NAE.FanoIndex.Overlap

open Cslib.Logic.PL
open Projection (packet triangles boundary equations boundary_pairs)

set_option maxHeartbeats 1250000

abbrev SeedQuery := Index × Triple

def completions (p : Index × Pair) : List Nat :=
  ((p.1.filter fun e => e.1 == p.2).map Prod.snd).dedup

theorem completion_iff {i : Index} {p : Pair} {v : Nat} :
    v ∈ completions (i,p) ↔ (p,v) ∈ i := by
  simp only [completions,List.mem_dedup,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨x,y⟩,⟨used,rfl⟩,rfl⟩
    exact used
  · exact fun used => ⟨(p,v),⟨used,rfl⟩,rfl⟩

inductive Slot
  | u | d | v | w

def key (k : Slot) (s : Site) : Pair :=
  match k with
  | .u => (s.1.1,s.1.2.1)
  | .d => (s.2.2.1,s.1.2.2)
  | .v => (s.1.1,s.1.2.2)
  | .w => (s.1.2.1,s.1.2.2)

def place (k : Slot) (s : Site) (x : Nat) : Site :=
  match k with
  | .u => (s.1,s.2.1,x,s.2.2.2)
  | .d => (s.1,x,s.2.2)
  | .v => (s.1,s.2.1,s.2.2.1,x,s.2.2.2.2)
  | .w => (s.1,s.2.1,s.2.2.1,s.2.2.2.1,x)

def extend (k : Slot) (p : Index × Site) : List Site :=
  (completions (p.1,key k p.2)).map (place k p.2)

def advance (k : Slot) (p : Analysis) : Analysis :=
  (p.1,p.2.flatMap fun s => extend k (p.1,s))

def initial (p : SeedQuery) : Analysis := (p.1,[(p.2,0,0,0,0)])

def assembled (p : SeedQuery) : Analysis :=
  advance .w (advance .v (advance .d (advance .u (initial p))))

def group (p : SeedQuery) : List Site :=
  (assembled p).2.filter (fun s => valid (p.1,s))

private theorem extend_iff {k : Slot} {i : Index} {s t : Site} :
    t ∈ extend k (i,s) ↔ ∃ x, (key k s,x) ∈ i ∧ place k s x = t := by
  simp only [extend,List.mem_map,completion_iff]

private theorem advance_iff {k : Slot} {p : Analysis} {t : Site} :
    t ∈ (advance k p).2 ↔ ∃ s ∈ p.2, ∃ x, (key k s,x) ∈ p.1 ∧ place k s x = t := by
  simp only [advance,List.mem_flatMap,extend_iff]

private theorem seed_of_advance {k : Slot} {p : Analysis} {t : Site} (used : t ∈ (advance k p).2)
    {seed : Triple} (seeded : ∀ s ∈ p.2,s.1 = seed) : t.1 = seed := by
  obtain ⟨s,seen,x,_,rfl⟩ := advance_iff.mp used
  cases k <;> exact seeded s seen

theorem mem_group {p : SeedQuery} {s : Site} :
    s ∈ group p ↔ s.1 = p.2 ∧ valid (p.1,s) = true := by
  constructor
  · intro h
    obtain ⟨built,checked⟩ := List.mem_filter.mp h
    have aligned : s.1 = p.2 := by
      refine seed_of_advance built (fun _ h₁ => seed_of_advance h₁
        (fun _ h₂ => seed_of_advance h₂ (fun _ h₃ => seed_of_advance h₃ ?_)))
      intro v hv
      have one : v = (p.2,0,0,0,0) := List.mem_singleton.mp hv
      rw [one]
    exact ⟨aligned,checked⟩
  · rintro ⟨alignment,checked⟩
    obtain ⟨⟨a,b,c⟩,d,u,v,w⟩ := s
    obtain ⟨i,seed⟩ := p
    change (a,b,c) = seed at alignment
    subst seed
    have tag (e : Entry) (h : e ∈ requirements ((a,b,c),d,u,v,w)) : e ∈ i :=
      List.contains_iff_mem.mp (List.all_eq_true.mp checked e h)
    have h₁ : ((a,b,c),0,u,0,0) ∈ (advance .u (initial (i,(a,b,c)))).2 :=
      advance_iff.mpr ⟨((a,b,c),0,0,0,0),by simp [initial],u,tag _ (by simp [requirements,key]),rfl⟩
    have h₂ : ((a,b,c),d,u,0,0) ∈ (advance .d (advance .u (initial (i,(a,b,c))))).2 :=
      advance_iff.mpr ⟨_,h₁,d,tag _ (by simp [requirements,key]),rfl⟩
    have h₃ : ((a,b,c),d,u,v,0) ∈ (advance .v (advance .d (advance .u (initial (i,(a,b,c)))))).2 :=
      advance_iff.mpr ⟨_,h₂,v,tag _ (by simp [requirements,key]),rfl⟩
    exact List.mem_filter.mpr ⟨advance_iff.mpr ⟨_,h₃,w,tag _ (by simp [requirements,key]),rfl⟩,checked⟩

theorem group_bound (p : SeedQuery) : (group p).length ≤ p.1.length ^ 4 := by
  have per (k : Slot) (s : Site) : (extend k (p.1,s)).length ≤ p.1.length := by
    unfold extend
    rw [List.length_map]
    unfold completions
    apply (List.dedup_sublist _).length_le.trans
    rw [List.length_map]
    exact List.length_filter_le _ _
  have one (k : Slot) (q : Analysis) (table : q.1 = p.1) :
      (advance k q).2.length ≤ q.2.length * p.1.length := by
    apply List.length_flatMap_le
    intro s _
    simpa only [table] using per k s
  let i := initial p
  have h₁ : (advance .u i).2.length ≤ p.1.length := by
    simpa [i,initial] using (one .u i rfl)
  have h₂ := (one .d (advance .u i) rfl).trans (Nat.mul_le_mul_right _ h₁)
  have h₃ := (one .v (advance .d (advance .u i)) rfl).trans (Nat.mul_le_mul_right _ h₂)
  have h₄ := (one .w (advance .v (advance .d (advance .u i))) rfl).trans (Nat.mul_le_mul_right _ h₃)
  calc
    (group p).length ≤ (assembled p).2.length := List.length_filter_le _ _
    _ ≤ p.1.length ^ 4 := by simpa [assembled,i,pow_succ] using h₄

abbrev anchor (s : Site) : Nat := s.2.2.1

theorem packet_pairs (s : Site) (a : Nat → Bool) :
    (packet s).eval a = true ↔
      (equations s).eval a = true ∧
      ∀ t ∈ triangles s,a t.2.1 ≠ a (anchor s) ∨ a t.2.2 ≠ a (anchor s) := by
  have old := boundary_pairs s [] a
  have bank : boundary (s,[]) = equations s ++ packet s := by
    simp [boundary,Projection.survivors,packet,Projection.ordered_rows]
  rw [bank,CNF.eval_append,Bool.and_eq_true] at old
  simp only [Projection.survivors,List.contains_nil,Bool.or_self,Bool.not_false,List.filter_true] at old
  constructor
  · intro h
    exact old.mp ⟨(Projection.equations_exact _ _).mpr (local_ports h),h⟩
  · intro h
    exact (old.mpr h).2

private theorem seed_pairs {s : Site} {a : Nat → Bool} (model : (packet s).eval a = true) :
    (a s.1.1 ≠ a (anchor s) ∨ a s.1.2.1 ≠ a (anchor s)) ∧
    (a s.1.1 ≠ a (anchor s) ∨ a s.1.2.2 ≠ a (anchor s)) ∧
    (a s.1.2.1 ≠ a (anchor s) ∨ a s.1.2.2 ≠ a (anchor s)) := by
  have holds := ((packet_pairs s a).mp model).2
  refine ⟨holds (s.2.2.1,s.1.1,s.1.2.1) (by simp [triangles]),
    holds (s.2.2.2.1,s.1.1,s.1.2.2) (by simp [triangles]),
    holds (s.2.2.2.2,s.1.2.1,s.1.2.2) (by simp [triangles])⟩

theorem common_seed_equal {s t : Site} {a : Nat → Bool} (same : t.1 = s.1)
    (left : (packet s).eval a = true) (right : (packet t).eval a = true) :
    a (anchor s) = a (anchor t) := by
  have p := seed_pairs left
  have q := seed_pairs right
  rw [same] at q
  have count : ∀ x y z u v : Bool,
      ((x ≠ u ∨ y ≠ u) ∧ (x ≠ u ∨ z ≠ u) ∧ (y ≠ u ∨ z ≠ u)) →
      ((x ≠ v ∨ y ≠ v) ∧ (x ≠ v ∨ z ≠ v) ∧ (y ≠ v ∨ z ≠ v)) → u = v := by
    intro x y z u v
    cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> decide
  exact count _ _ _ _ _ p q

def scan (p : Index × List Nat) : Option (List Site) :=
  ((seeds p.2).map fun seed => group (p.1,seed)).find? (fun ss => decide (2 ≤ ss.length))

def discover (f : CNF Nat) : Option (List Site) :=
  let rs := GlobalCut.recover f
  scan (index rs,GlobalCut.vertexNames rs)

theorem discover_checked {f : CNF Nat} {ss : List Site} (found : discover f = some ss) :
    ∃ seed : Triple, ∀ s ∈ ss, s.1 = seed ∧ valid (index (GlobalCut.recover f),s) = true := by
  have listed : ss ∈ (seeds (GlobalCut.vertexNames (GlobalCut.recover f))).map
      (fun seed => group (index (GlobalCut.recover f),seed)) := List.mem_of_find?_eq_some found
  obtain ⟨seed,_,rfl⟩ := List.mem_map.mp listed
  exact ⟨seed,fun _ used => mem_group.mp used⟩

theorem checked_packet {f : CNF Nat} {s : Site} {a : Nat → Bool}
    (validSite : valid (index (GlobalCut.recover f),s) = true) (model : f.eval a = true) :
    (packet s).eval a = true :=
  (GlobalCut.encodedRows_exact ..).mpr (all_mixed_at_site (GlobalCut.recover_mixed model) validSite)

end CanonicalResidual.NAE.FanoIndex.Overlap
