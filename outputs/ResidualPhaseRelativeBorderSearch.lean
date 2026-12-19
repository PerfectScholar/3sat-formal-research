import ResidualPhaseRelativeBorderMinimumNative
import ResidualCofactorBlockNative

/-! Discover the closed regions tested by the minimum-cost three-boundary projection. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Search

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows outsideRows)
open PhaseJoin.Cofactor

def ordered (seed : TwoTerminal.Seed) : Bool := decide (seed.1.1 < seed.1.2) && decide (seed.1.2 < seed.2)

def toBorder (seed : TwoTerminal.Seed) : Border := (seed.1.1,seed.1.2,seed.2)

def borders (f : CNF Nat) : List Border :=
  ((TwoTerminal.seeds f.distinctVars).filter ordered).map toBorder

theorem mem_borders {f : CNF Nat} {b : Border} : b ∈ borders f ↔
    (∀ v ∈ names b, v ∈ f.distinctVars) ∧ b.1 < b.2.1 ∧ b.2.1 < b.2.2 := by
  obtain ⟨x,y,z⟩ := b
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,c⟩,hin,eq⟩ := List.mem_map.mp h
    simp only [toBorder,Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl⟩
    obtain ⟨seed,keep⟩ := List.mem_filter.mp hin
    obtain ⟨hx,hy,hz⟩ := TwoTerminal.mem_seeds.mp seed
    have ord : a < b ∧ b < c := by simpa [ordered] using keep
    exact ⟨by simpa [names] using And.intro hx (And.intro hy hz),ord⟩
  · rintro ⟨live,xy,yz⟩
    have seed : ((x,y),z) ∈ TwoTerminal.seeds f.distinctVars := TwoTerminal.mem_seeds.mpr
      ⟨live x (by simp [names]),live y (by simp [names]),live z (by simp [names])⟩
    exact List.mem_map.mpr ⟨((x,y),z),List.mem_filter.mpr ⟨seed,by simp [ordered,xy,yz]⟩,rfl⟩

theorem borders_count (f : CNF Nat) : (borders f).length ≤ f.numVars ^ 3 := by
  rw [borders,List.length_map,← CNF.length_distinctVars,← TwoTerminal.seeds_length]
  exact List.length_filter_le ..

def query (f : CNF Nat) (b : Border) : Trim.Query :=
  (f,f.distinctVars.filter fun v => !(names b).contains v)

theorem active_iff {f : CNF Nat} {b : Border} {v : Nat} :
    v ∈ Blocks.active (query f b) ↔ v ∈ f.distinctVars ∧ v ∉ names b := by
  rw [Blocks.mem_active]
  simp only [query,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem]
  tauto

def fuel (q : Trim.Query) : Nat := (Blocks.active q).length

def interiors (f : CNF Nat) (b : Border) : List (List Nat) :=
  Blocks.blocks (fuel (query f b)) (query f b)

def regions (f : CNF Nat) : List Region := (borders f).flatMap fun b => (interiors f b).map (b, ·)

theorem mem_regions {f : CNF Nat} {q : Region} : q ∈ regions f ↔
    q.1 ∈ borders f ∧ q.2 ∈ interiors f q.1 := by
  rcases q with ⟨b,i⟩
  simp [regions]

private theorem list_set_subset {a b : List Nat} (sub : a ⊆ b) : a.toFinset ⊆ b.toFinset := by
  intro v hv
  exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hv))

private theorem checked_iterate {q : Trim.Query} (k : Nat) (seen : List Nat)
    (active : seen ⊆ Blocks.active q) (closed : Blocks.Closed q seen) :
    Blocks.Closed q ((Blocks.grow q)^[k] seen) := by
  induction k generalizing seen with
  | zero => exact closed
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih _ (fun _ h => (Blocks.mem_grow.mp h).1)
    have equivalent (v : Nat) : v ∈ Blocks.grow q seen ↔ v ∈ seen :=
      ⟨fun h => Blocks.closed_iff.mp closed h,fun h => Blocks.mem_grow.mpr ⟨active h,Or.inl h⟩⟩
    intro r hr l hl allowed
    obtain ⟨orig,support,used,here⟩ := TwoTerminal.mem_local.mp hr
    exact (equivalent _).mpr (closed r (TwoTerminal.mem_local.mpr ⟨orig,support,used,(equivalent _).mp here⟩) l hl allowed)

private theorem stable_growth (q : Trim.Query) (k : Nat) (seen : List Nat)
    (active : seen ⊆ Blocks.active q) (enough : (Blocks.active q).toFinset.card ≤ k + seen.toFinset.card) :
    Blocks.Closed q ((Blocks.grow q)^[k] seen) := by
  induction k generalizing seen with
  | zero =>
    rw [Function.iterate_zero_apply,Blocks.closed_iff]
    have grows : seen ⊆ Blocks.grow q seen := fun _ h => Blocks.mem_grow.mpr ⟨active h,Or.inl h⟩
    have nextActive : Blocks.grow q seen ⊆ Blocks.active q := fun _ h => (Blocks.mem_grow.mp h).1
    have le := Finset.card_le_card (list_set_subset nextActive)
    have same := Finset.eq_of_subset_of_card_le (list_set_subset grows)
      (show (Blocks.grow q seen).toFinset.card ≤ seen.toFinset.card by omega)
    exact fun _ h => List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr h)
  | succ k ih =>
    by_cases same : seen.toFinset = (Blocks.grow q seen).toFinset
    · exact checked_iterate _ _ active (Blocks.closed_iff.mpr
        (fun _ h => List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr h)))
    · have grows : seen ⊆ Blocks.grow q seen := fun _ h => Blocks.mem_grow.mpr ⟨active h,Or.inl h⟩
      have increase := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨list_set_subset grows,same⟩)
      rw [Function.iterate_succ_apply]
      exact ih _ (fun _ h => (Blocks.mem_grow.mp h).1) (by omega)

theorem full_reach_closed {q : Trim.Query} {v : Nat} (live : v ∈ Blocks.active q) :
    Blocks.Closed q (Blocks.reach (fuel q) q v) := by
  apply stable_growth q (fuel q) [v]
  · simpa using live
  · have le := List.toFinset_card_le (Blocks.active q)
    unfold fuel
    omega

theorem interior_closed {f : CNF Nat} {b : Border} {i : List Nat} (h : i ∈ interiors f b) :
    Blocks.Closed (query f b) i := by
  obtain ⟨v,live,rfl⟩ := Blocks.block_cases h
  intro r hr l hl hidden
  obtain ⟨inF,w,hw,inside⟩ := TwoTerminal.mem_local.mp hr
  have reaches := (Blocks.offer_mem live).mp inside
  exact (Blocks.offer_mem live).mpr ((full_reach_closed live) r
    (TwoTerminal.mem_local.mpr ⟨inF,w,hw,reaches⟩) l hl hidden)

theorem region_spec {f : CNF Nat} {q : Region} (used : q ∈ regions f) :
    Closed f q ∧ (∀ v ∈ names q.1, v ∈ f.distinctVars) ∧ q.2 ⊆ f.distinctVars ∧ q.2 ≠ [] := by
  obtain ⟨border,block⟩ := mem_regions.mp used
  obtain ⟨boundary,xy,yz⟩ := mem_borders.mp border
  have distinct : Distinct q.1 := ⟨Nat.ne_of_lt xy,Nat.ne_of_lt (xy.trans yz),Nat.ne_of_lt yz⟩
  have active {v : Nat} (hv : v ∈ q.2) : v ∈ f.distinctVars ∧ v ∉ names q.1 :=
    active_iff.mp (Blocks.block_scope block hv)
  refine ⟨⟨distinct,fun _ hv inside => (active inside).2 hv,?_⟩,boundary,fun _ h => (active h).1,?_⟩
  · intro r hr l hl
    by_cases hb : l.1 ∈ names q.1
    · exact Or.inr hb
    · have lit := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_local.mp hr).1,l.2,hl⟩)
      exact Or.inl (interior_closed block r hr l hl (List.mem_filter.mpr ⟨lit,by simp [hb]⟩))
  · obtain ⟨v,inActive,eq⟩ := Blocks.block_cases block
    rw [← eq]
    exact List.ne_nil_of_mem ((Blocks.offer_mem inActive).mpr (Blocks.reach_active inActive _).1)

theorem region_of_seed {f : CNF Nat} {b : Border} (hb : b ∈ borders f) {v : Nat}
    (live : v ∈ f.distinctVars) (away : v ∉ names b) :
    (b,Blocks.offer (fuel (query f b)) (query f b) v) ∈ regions f :=
  mem_regions.mpr ⟨hb,List.mem_dedup.mpr (List.mem_map_of_mem (active_iff.mpr ⟨live,away⟩))⟩

theorem interior_seed_least {f : CNF Nat} {b : Border} {i : List Nat} (closed : Closed f (b,i))
    {v : Nat} (start : v ∈ i) (k : Nat) : Blocks.offer k (query f b) v ⊆ i := by
  have reach (n : Nat) : Blocks.reach n (query f b) v ⊆ i := by
    induction n with
    | zero => simpa [Blocks.reach] using start
    | succ n ih =>
      intro w hw
      rw [Blocks.reach_succ] at hw
      obtain ⟨can,old | near⟩ := Blocks.mem_grow.mp hw
      · exact ih old
      · obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
        obtain ⟨original,t,ht,hit⟩ := TwoTerminal.mem_local.mp hr
        exact (closed.2.2 r (TwoTerminal.mem_local.mpr ⟨original,t,ht,ih hit⟩) (w,bit) hl).resolve_right
          (active_iff.mp can).2
  exact fun _ h => reach k (List.contains_iff_mem.mp (List.mem_filter.mp h).2)

theorem interiors_count (f : CNF Nat) (b : Border) : (interiors f b).length ≤ f.numVars := by
  unfold interiors Blocks.blocks
  have one := (List.dedup_sublist ((Blocks.active (query f b)).map (Blocks.offer (fuel (query f b)) (query f b)))).length_le
  rw [List.length_map] at one
  rw [← CNF.length_distinctVars]
  exact one.trans (List.length_filter_le ..)

theorem interiors_unique (f : CNF Nat) (b : Border) : (interiors f b).Nodup :=
  List.nodup_dedup _

private theorem flatMap_bound {A B : Type} (xs : List A) (F : A → List B) (n : Nat)
    (bounds : ∀ x ∈ xs, (F x).length ≤ n) : (xs.flatMap F).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have tail := ih (fun z hz => bounds z (List.mem_cons_of_mem _ hz))
    have head := bounds x List.mem_cons_self
    omega

theorem regions_count (f : CNF Nat) : (regions f).length ≤ f.numVars ^ 4 := by
  rw [regions,show f.numVars ^ 4 = f.numVars ^ 3 * f.numVars from rfl]
  apply le_trans (flatMap_bound _ _ f.numVars (fun b _ => by simpa using interiors_count f b))
  exact Nat.mul_le_mul_right _ (borders_count f)

end CanonicalResidual.ProjectionWidth.RelativeBorder.Search
