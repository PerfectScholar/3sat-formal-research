import ResidualProbeSharedSeedPairCoverRookLayout

/-! Recover each nontrivial endpoint star from one conflict edge. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookRecovery

open RookLayout (Cell conflict conflict_iff check check_good checked_input checked_conflict
  byLabel byLabel_of_mem label_unique place_unique)
open CliqueRungs (edgeIn)

def closed (g : Edges) (x y : Nat) : Bool := (x == y) || edgeIn g (x,y)

def star (g : Edges) (e : Nat × Nat) : List Nat :=
  (vertices g).filter (fun v => closed g e.1 v && closed g e.2 v)

def stars (g : Edges) : List (List Nat) := (g.map (star g)).dedup

abbrev Bank := Bool × Nat

def bankKey (c : Cell) (kind : Bool) : Nat := if kind then c.2.2 else c.2.1

def bankStar (g : Edges) (cs : RookLayout.Layout) (k : Bank) : List Nat :=
  (vertices g).filter (fun v => (byLabel cs v).any (fun c => bankKey c k.1 == k.2))

theorem star_has_endpoints {g : Edges} {e : Nat × Nat} (he : e ∈ g) :
    e.1 ∈ star g e ∧ e.2 ∈ star g e := by
  obtain ⟨x,y⟩ := e
  refine ⟨List.mem_filter.mpr ⟨vertices_iff.mpr ⟨(x,y),he,.inl rfl⟩,?_⟩,
    List.mem_filter.mpr ⟨vertices_iff.mpr ⟨(x,y),he,.inr rfl⟩,?_⟩⟩ <;>
    simp [closed,edgeIn,he]

theorem cell_of_vertex {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true) {v : Nat} (hv : v ∈ vertices g) :
    ∃ c ∈ cs, c.1 = v := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp hv
  obtain ⟨a,ha,b,hb,ea,eb,_⟩ := checked_input cert he
  exact side.elim (fun h => ⟨a,ha,ea.trans h.symm⟩) (fun h => ⟨b,hb,eb.trans h.symm⟩)

theorem raw_collision {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {a b : Cell} (ha : a ∈ cs) (hb : b ∈ cs) :
    edgeIn g (a.1,b.1) = true ↔ conflict a b = true := by
  have good := check_good cert
  have oneWay {c d : Cell} (hc : c ∈ cs) (hd : d ∈ cs) (he : (c.1,d.1) ∈ g) : conflict c d = true := by
    obtain ⟨x,hx,y,hy,l,r,known⟩ := checked_input cert he
    have left := label_unique good hx hc l
    have right := label_unique good hy hd r
    subst x
    subst y
    exact known
  rw [show edgeIn g (a.1,b.1) = true ↔ (a.1,b.1) ∈ g ∨ (b.1,a.1) ∈ g by simp [edgeIn]]
  refine ⟨?_,checked_conflict cert ha hb⟩
  rintro (forward | backward)
  · exact oneWay ha hb forward
  · have parts := conflict_iff.mp (oneWay hb ha backward)
    exact conflict_iff.mpr ⟨parts.1.symm,parts.2.imp Eq.symm Eq.symm⟩

theorem closed_exact {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true) {a b : Cell}
    (ha : a ∈ cs) (hb : b ∈ cs) :
    closed g a.1 b.1 = true ↔ a.2.1 = b.2.1 ∨ a.2.2 = b.2.2 := by
  rw [closed,Bool.or_eq_true_iff,beq_iff_eq,raw_collision cert ha hb,conflict_iff]
  constructor
  · rintro (same | ⟨_,share⟩)
    · have eq := label_unique (check_good cert) ha hb same
      exact .inl (congrArg (fun c : Cell => c.2.1) eq)
    · exact share
  · intro share
    by_cases same : a.1 = b.1
    · exact .inl same
    · exact .inr ⟨same,share⟩

theorem bank_member {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {k : Bank} {c : Cell} (hc : c ∈ cs) (hv : c.1 ∈ vertices g) :
    c.1 ∈ bankStar g cs k ↔ bankKey c k.1 = k.2 := by
  simp [bankStar,hv,byLabel_of_mem (check_good cert) hc]

theorem star_shape {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {e : Nat × Nat} (he : e ∈ g) : ∃ k, star g e = bankStar g cs k := by
  obtain ⟨a,ha,b,hb,leftKey,rightKey,collide⟩ := checked_input cert he
  have distinct : a ≠ b := fun eq => (conflict_iff.mp collide).1 (congrArg Prod.fst eq)
  rcases (conflict_iff.mp collide).2 with row | col
  · have other : a.2.2 ≠ b.2.2 := fun eq =>
      distinct (place_unique (check_good cert) ha hb (Prod.ext row eq))
    refine ⟨(false,a.2.1),List.filter_congr ?_⟩
    intro v hv
    obtain ⟨c,hc,cv⟩ := cell_of_vertex cert hv
    subst v
    rw [← leftKey,← rightKey]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true_iff,closed_exact cert ha hc,closed_exact cert hb hc]
    simp only [byLabel_of_mem (check_good cert) hc,Option.any_some,bankKey,Bool.false_eq_true,
      ite_false,beq_iff_eq]
    constructor
    · rintro ⟨x | x,y | y⟩
      · exact x.symm
      · exact x.symm
      · exact y.symm.trans row.symm
      · exact (other (x.trans y.symm)).elim
    · intro eq
      exact ⟨.inl eq.symm,.inl (row.symm.trans eq.symm)⟩
  · have other : a.2.1 ≠ b.2.1 := fun eq =>
      distinct (place_unique (check_good cert) ha hb (Prod.ext eq col))
    refine ⟨(true,a.2.2),List.filter_congr ?_⟩
    intro v hv
    obtain ⟨c,hc,cv⟩ := cell_of_vertex cert hv
    subst v
    rw [← leftKey,← rightKey]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true_iff,closed_exact cert ha hc,closed_exact cert hb hc]
    simp only [byLabel_of_mem (check_good cert) hc,Option.any_some,bankKey,ite_true,beq_iff_eq]
    constructor
    · rintro ⟨x | x,y | y⟩
      · exact (other (x.trans y.symm)).elim
      · exact y.symm.trans col.symm
      · exact x.symm
      · exact x.symm
    · intro eq
      exact ⟨.inr eq.symm,.inr (col.symm.trans eq.symm)⟩

theorem listed_star_shape {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true) {s : List Nat}
    (hs : s ∈ stars g) : ∃ k, s = bankStar g cs k := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  exact star_shape cert he

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookRecovery
