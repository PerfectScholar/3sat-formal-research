import ResidualHornSharedProductFactoredTransversalTriangleProjectionSource

/-! The three lists give a compact representation of an exact projection.
    Expanding it to a CNF on the same coordinates can require their product. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)

set_option maxRecDepth 19000
set_option maxHeartbeats 4200000

def exclusion (x y z : Nat) : Clause Nat := [(x,false),(y,false),(z,false)]

def expanded (b : Buckets) : CNF Nat :=
  b.1.flatMap fun x => b.2.1.flatMap fun y => b.2.2.map (exclusion x y)

theorem expanded_mem {b : Buckets} {c : Clause Nat} :
    c ∈ expanded b ↔
      ∃ x ∈ b.1, ∃ y ∈ b.2.1, ∃ z ∈ b.2.2,c = exclusion x y z := by
  simp only [expanded,List.mem_flatMap,List.mem_map,eq_comm]

theorem exclusion_false (a : Assignment) (x y z : Nat) :
    (exclusion x y z).eval a = false ↔ a x = true ∧ a y = true ∧ a z = true := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [exclusion,Clause.eval_cons,Literal.eval,hx,hy,hz]

theorem expanded_exact (b : Buckets) (a : Assignment) :
    (expanded b).eval a = true ↔ Allows b a := by
  classical
  constructor
  · intro on
    unfold Allows Clear
    by_contra! denied
    obtain ⟨⟨x,hx,onX⟩,⟨y,hy,onY⟩,⟨z,hz,onZ⟩⟩ := denied
    have row := (CNF.eval_eq_true_iff ..).mp on _ (expanded_mem.mpr ⟨x,hx,y,hy,z,hz,rfl⟩)
    have neg := (exclusion_false ..).mpr
      ⟨Bool.eq_true_of_not_eq_false onX,Bool.eq_true_of_not_eq_false onY,Bool.eq_true_of_not_eq_false onZ⟩
    exact Bool.false_ne_true (neg.symm.trans row)
  · intro ok
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := expanded_mem.mp hc
    apply Bool.eq_true_of_not_eq_false
    intro no
    obtain ⟨onX,onY,onZ⟩ := (exclusion_false ..).mp no
    rcases ok with h | h | h
    · exact Bool.false_ne_true ((h x hx).symm.trans onX)
    · exact Bool.false_ne_true ((h y hy).symm.trans onY)
    · exact Bool.false_ne_true ((h z hz).symm.trans onZ)

theorem expanded_count (b : Buckets) :
    (expanded b).length = b.1.length * b.2.1.length * b.2.2.length := by
  have lengthY (x : Nat) (ys : List Nat) :
      (ys.flatMap fun y => b.2.2.map (exclusion x y)).length = ys.length * b.2.2.length := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  have lengthX (xs : List Nat) :
      (xs.flatMap fun x => b.2.1.flatMap fun y => b.2.2.map (exclusion x y)).length =
        xs.length * (b.2.1.length * b.2.2.length) := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [lengthY,ih,Nat.succ_mul,Nat.add_comm]
  simp [expanded,lengthX,Nat.mul_assoc]

def DisjointBuckets (b : Buckets) : Prop :=
  List.Disjoint b.1 b.2.1 ∧ List.Disjoint b.1 b.2.2 ∧ List.Disjoint b.2.1 b.2.2

private abbrev Triple (b : Buckets) :=
  (↑b.1.toFinset × ↑b.2.1.toFinset × ↑b.2.2.toFinset : Type)

private def marked {b : Buckets} (t : Triple b) : Assignment :=
  fun v => decide (v = t.1.val ∨ v = t.2.1.val ∨ v = t.2.2.val)

private theorem marked_off {b : Buckets} (t : Triple b) : ¬ Allows b (marked t) := by
  rintro (h | h | h)
  · have off := h t.1.val (List.mem_toFinset.mp t.1.property)
    simp [marked] at off
  · have off := h t.2.1.val (List.mem_toFinset.mp t.2.1.property)
    simp [marked] at off
  · have off := h t.2.2.val (List.mem_toFinset.mp t.2.2.property)
    simp [marked] at off

private theorem meet_false {c : Clause Nat} {a w : Assignment}
    (h : c.eval a = false) (k : c.eval w = false) :
    c.eval (fun v => a v && w v) = false := by
  apply (Clause.eval_eq_false_iff ..).mpr
  intro l hl
  have onA := (Clause.eval_eq_false_iff ..).mp h l hl
  have onW := (Clause.eval_eq_false_iff ..).mp k l hl
  cases e : l.2 <;> cases b : a l.1 <;> cases d : w l.1 <;> simp_all

private theorem marked_meet_allows {b : Buckets} (separate : DisjointBuckets b)
    {s t : Triple b} (different : s ≠ t) : Allows b (fun v => marked s v && marked t v) := by
  have scope0 (u : Triple b) (v : Nat) (hv : v ∈ b.1) :
      marked u v = decide (v = u.1.val) := by
    have off1 : v ≠ u.2.1.val := fun h => separate.1 hv (h ▸ List.mem_toFinset.mp u.2.1.property)
    have off2 : v ≠ u.2.2.val := fun h => separate.2.1 hv (h ▸ List.mem_toFinset.mp u.2.2.property)
    simp [marked,off1,off2]
  have scope1 (u : Triple b) (v : Nat) (hv : v ∈ b.2.1) :
      marked u v = decide (v = u.2.1.val) := by
    have off0 : v ≠ u.1.val := fun h => separate.1 (h ▸ List.mem_toFinset.mp u.1.property) hv
    have off2 : v ≠ u.2.2.val := fun h => separate.2.2 hv (h ▸ List.mem_toFinset.mp u.2.2.property)
    simp [marked,off0,off2]
  have scope2 (u : Triple b) (v : Nat) (hv : v ∈ b.2.2) :
      marked u v = decide (v = u.2.2.val) := by
    have off0 : v ≠ u.1.val := fun h => separate.2.1 (h ▸ List.mem_toFinset.mp u.1.property) hv
    have off1 : v ≠ u.2.1.val := fun h => separate.2.2 (h ▸ List.mem_toFinset.mp u.2.1.property) hv
    simp [marked,off0,off1]
  have combine {xs : List Nat} {x y : Nat}
      (left : ∀ v ∈ xs, marked s v = decide (v = x))
      (right : ∀ v ∈ xs, marked t v = decide (v = y)) (apart : x ≠ y) :
      Clear xs (fun v => marked s v && marked t v) := by
    intro v hv
    change (marked s v && marked t v) = false
    rw [left v hv,right v hv]
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp yes
    exact apart ((of_decide_eq_true h).symm.trans (of_decide_eq_true k))
  by_cases c0 : s.1.val = t.1.val
  · by_cases c1 : s.2.1.val = t.2.1.val
    · have c2 : s.2.2.val ≠ t.2.2.val := fun eq => different
        (Prod.ext (Subtype.ext c0) (Prod.ext (Subtype.ext c1) (Subtype.ext eq)))
      exact .inr (.inr (combine (scope2 s) (scope2 t) c2))
    · exact .inr (.inl (combine (scope1 s) (scope1 t) c1))
  · exact .inl (combine (scope0 s) (scope0 t) c0)

/-- No auxiliary variables are quantified: equivalence holds on the full
    Boolean cube, allowing arbitrary signs and widths in the competing CNF. -/
theorem equivalent_cnf_length_lower_bound {b : Buckets} (separate : DisjointBuckets b)
    (unique : b.1.Nodup ∧ b.2.1.Nodup ∧ b.2.2.Nodup)
    {f : CNF Nat} (correct : ∀ a : Assignment,f.eval a = true ↔ Allows b a) :
    b.1.length * b.2.1.length * b.2.2.length ≤ f.length := by
  classical
  have falsified (t : Triple b) : ∃ c ∈ f,c.eval (marked t) = false := by
    by_contra! none
    apply marked_off t
    exact (correct _).mp ((CNF.eval_eq_true_iff ..).mpr
      (fun c hc => Bool.eq_true_of_not_eq_false (none c hc)))
  let chosen (t : Triple b) := (falsified t).choose
  let pickClause (t : Triple b) : ↑f.toFinset :=
    ⟨chosen t,List.mem_toFinset.mpr (falsified t).choose_spec.1⟩
  have hit (t : Triple b) : (pickClause t).val.eval (marked t) = false :=
    (falsified t).choose_spec.2
  have injective : Function.Injective pickClause := by
    intro s t eq
    by_contra different
    have simultaneous : Allows b (fun v => marked s v && marked t v) := marked_meet_allows separate different
    have good := (correct _).mpr simultaneous
    have codeEq : (pickClause s).val = (pickClause t).val := congrArg Subtype.val eq
    have bad := meet_false (hit s) (codeEq.symm ▸ hit t)
    have clause := (CNF.eval_eq_true_iff ..).mp good _ (List.mem_toFinset.mp (pickClause s).property)
    exact Bool.false_ne_true (bad.symm.trans clause)
  have count := (Fintype.card_le_of_injective pickClause injective).trans
    (show Fintype.card ↑f.toFinset ≤ f.length by rw [Fintype.card_coe]; exact List.toFinset_card_le f)
  simpa only [Triple,Fintype.card_prod,Fintype.card_coe,List.toFinset_card_of_nodup unique.1,
    List.toFinset_card_of_nodup unique.2.1,List.toFinset_card_of_nodup unique.2.2,Nat.mul_assoc] using count

theorem projected_buckets_disjoint {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {i : Nat} (live : i < f.length+1) : DisjointBuckets (buckets (graph f) i) := by
  have apart {j k : Nat} (hj : j < 3) (hk : k < 3) (different : j ≠ k) :
      List.Disjoint (neighbours (graph f) i j) (neighbours (graph f) i k) := by
    intro v hjv hkv
    obtain ⟨off,h1⟩ := neighbour_mem.mp hjv
    have h2 := (neighbour_mem.mp hkv).2
    exact different (at_most_one_neighbour_per_group shape live off hj hk h1 h2)
  exact ⟨apart (by decide) (by decide) (by decide),
    apart (by decide) (by decide) (by decide),apart (by decide) (by decide) (by decide)⟩

theorem source_projection_cnf_lower_bound {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {i : Nat} (live : i < f.length+1) {r : CNF Nat}
    (correct : ∀ a : Assignment,r.eval a = true ↔ Allows (sourceBuckets f i) a) :
    (sourceNeighbours f i 0).length * (sourceNeighbours f i 1).length *
      (sourceNeighbours f i 2).length ≤ r.length := by
  have distinct (j : Nat) : (sourceNeighbours f i j).Nodup := by
    unfold sourceNeighbours
    split
    · exact List.nodup_nil
    · exact List.nodup_dedup _
  have ⟨sep01,sep02,sep12⟩ := projected_buckets_disjoint shape live
  have transfer {j k : Nat} (hj : j < 3) (hk : k < 3)
      (disjoint : List.Disjoint (neighbours (graph f) i j) (neighbours (graph f) i k)) :
      List.Disjoint (sourceNeighbours f i j) (sourceNeighbours f i k) :=
    fun _ h w => disjoint ((source_neighbour_mem live hj).mp h) ((source_neighbour_mem live hk).mp w)
  have sep : DisjointBuckets (sourceBuckets f i) :=
    ⟨transfer (by decide) (by decide) sep01,transfer (by decide) (by decide) sep02,
      transfer (by decide) (by decide) sep12⟩
  exact equivalent_cnf_length_lower_bound sep ⟨distinct 0,distinct 1,distinct 2⟩ correct

theorem source_bucket_size (f : CNF Nat) (i : Nat) :
    (sourceNeighbours f i 0).length + (sourceNeighbours f i 1).length +
      (sourceNeighbours f i 2).length ≤ 9*f.length := by
  have packets (ps : List Entry) : (ps.flatMap packet).length = 3*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [packet,ih,Nat.mul_succ]
  have count : (marks f).length = 3*f.length := by simpa [marks] using packets f.zipIdx
  have cap (j : Nat) : (sourceNeighbours f i j).length ≤ (marks f).length := by
    unfold sourceNeighbours
    split
    · simp
    · apply (List.dedup_sublist _).length_le.trans
      rw [List.length_map]
      exact List.length_filter_le _ _
  have c0 := cap 0
  have c1 := cap 1
  have c2 := cap 2
  omega

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection
