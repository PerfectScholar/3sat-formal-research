import ResidualChoiceBundleSelection

/-! Eliminate color commitments that cannot affect other groups, and discard larger commitments
when a smaller offered set suffices for the same group. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Interface

open ConflictTransversal.ClassRelaxation

abbrev Cell := Group × List Bundle

def reserveElsewhere (cells : Family) (g : Group) (c : Color) : Bool :=
  cells.any (fun a => (a.1 != g) && a.2.all (fun b => b.contains c))

def forceFilter (cells : Family) : Family :=
  cells.map (fun a => (a.1,a.2.filter (fun b => b.all (fun c => !reserveElsewhere cells a.1 c))))

def shared (cells : Family) (g : Group) (c : Color) : Bool :=
  cells.any (fun a => (a.1 != g) && a.2.flatten.contains c)

def erasePrivate (cells : Family) (g : Group) (b : Bundle) : Bundle := b.filter (shared cells g)

def project (cells : Family) : Family :=
  cells.map (fun a => (a.1,a.2.map (erasePrivate cells a.1)))

def contained (a b : Bundle) : Bool := a.all b.contains

def proper (a b : Bundle) : Bool := contained a b && !contained b a

def minimal (opts : List Bundle) : List Bundle :=
  opts.filter (fun b => !opts.any (fun a => proper a b))

def trimMenus (cells : Family) : Family :=
  cells.map (fun a => (a.1,minimal a.2.dedup))

def step (cells : Family) : Family := trimMenus (project (forceFilter cells))

private theorem lift_groupwise {cells : Family} (unique : (cells.map Prod.fst).Nodup)
    (P : Cell → Bundle → Prop) (existsLocal : ∀ a ∈ cells, ∃ b ∈ a.2, P a b) :
    ∃ choose : Group → Bundle, ∀ a ∈ cells, choose a.1 ∈ a.2 ∧ P a (choose a.1) := by
  classical
  let Seen (g : Group) := ∃ a ∈ cells, a.1 = g
  let cell (g : Group) (h : Seen g) := Classical.choose h
  have atCell (g : Group) (h : Seen g) : cell g h ∈ cells ∧ (cell g h).1 = g :=
    Classical.choose_spec h
  let pick (g : Group) : Bundle := if h : Seen g then
    Classical.choose (existsLocal (cell g h) (atCell g h).1) else []
  refine ⟨pick,fun a ha => ?_⟩
  let h : Seen a.1 := ⟨a,ha,rfl⟩
  have same : cell a.1 h = a := List.inj_on_of_nodup_map unique (atCell a.1 h).1 ha (atCell a.1 h).2
  have proof := Classical.choose_spec (existsLocal (cell a.1 h) (atCell a.1 h).1)
  have ready : pick a.1 ∈ (cell a.1 h).2 ∧ P (cell a.1 h) (pick a.1) := by
    simpa only [pick,dite_eq_left h] using proof
  simpa only [same] using ready

theorem forceFilter_exact (cells : Family) : Packable (forceFilter cells) ↔ Packable cells := by
  constructor
  · rintro ⟨pick,selected,apart⟩
    have each (a : Cell) (ha : a ∈ cells) :
        pick a.1 ∈ a.2.filter (fun b => b.all (fun c => !reserveElsewhere cells a.1 c)) :=
      selected _ (List.mem_map_of_mem ha)
    refine ⟨pick,fun a ha => (List.mem_filter.mp (each a ha)).1,?_⟩
    intro a ha b hb ne
    exact apart
      (a.1,a.2.filter (fun b => b.all (fun c => !reserveElsewhere cells a.1 c))) (List.mem_map_of_mem ha)
      (b.1,b.2.filter (fun b' => b'.all (fun c => !reserveElsewhere cells b.1 c))) (List.mem_map_of_mem hb) ne
  · rintro ⟨pick,selected,apart⟩
    refine ⟨pick,?_,?_⟩
    · intro a listed
      obtain ⟨raw,found,rfl⟩ := List.mem_map.mp listed
      apply List.mem_filter.mpr
      refine ⟨selected raw found,List.all_eq_true.mpr ?_⟩
      intro c used
      simp only [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨other,present,check⟩ := List.any_eq_true.mp yes
      have facts : other.1 ≠ raw.1 ∧ ∀ b ∈ other.2, c ∈ b := by
        simpa only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true,List.contains_iff_mem] using check
      exact (List.disjoint_left.mp (apart other present raw found facts.1))
        (facts.2 _ (selected other present)) used
    · intro a ha b hb ne
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact apart x hx y hy ne

theorem project_exact {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable (project cells) ↔ Packable cells := by
  constructor
  · rintro ⟨pick,selected,apart⟩
    have witness (a : Cell) (ha : a ∈ cells) :
        ∃ b ∈ a.2, erasePrivate cells a.1 b = pick a.1 :=
      List.mem_map.mp (selected _ (List.mem_map_of_mem ha))
    obtain ⟨use,spec⟩ := lift_groupwise unique (fun a b => erasePrivate cells a.1 b = pick a.1) witness
    refine ⟨use,fun a ha => (spec a ha).1,?_⟩
    intro a ha b hb ne
    apply List.disjoint_left.mpr
    intro c first second
    have belongs (x : Cell) (hx : x ∈ cells) (h : c ∈ use x.1) : c ∈ x.2.flatten :=
      List.mem_flatten.mpr ⟨use x.1,(spec x hx).1,h⟩
    have shadowA : shared cells a.1 c = true :=
      List.any_eq_true.mpr ⟨b,hb,by simp [Ne.symm ne, belongs b hb second]⟩
    have shadowB : shared cells b.1 c = true :=
      List.any_eq_true.mpr ⟨a,ha,by simp [ne, belongs a ha first]⟩
    have first' : c ∈ pick a.1 := (spec a ha).2 ▸ List.mem_filter.mpr ⟨first,shadowA⟩
    have second' : c ∈ pick b.1 := (spec b hb).2 ▸ List.mem_filter.mpr ⟨second,shadowB⟩
    exact (List.disjoint_left.mp (apart _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) ne)) first' second'
  · rintro ⟨pick,selected,apart⟩
    let use (g : Group) := erasePrivate cells g (pick g)
    refine ⟨use,?_,?_⟩
    · intro a listed
      obtain ⟨raw,seen,rfl⟩ := List.mem_map.mp listed
      exact List.mem_map_of_mem (selected raw seen)
    · intro a ha b hb ne
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact List.disjoint_left.mpr fun _ hc hd =>
        (List.disjoint_left.mp (apart x hx y hy ne)) (List.mem_filter.mp hc).1 (List.mem_filter.mp hd).1

theorem contained_exact (a b : Bundle) : contained a b = true ↔ a ⊆ b := by
  simp only [contained,List.all_eq_true,List.contains_iff_mem,List.subset_def]

private theorem proper_exact (a b : Bundle) : proper a b = true ↔ a ⊆ b ∧ ¬ b ⊆ a := by
  simp only [proper,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr (contained_exact a b) (not_congr (contained_exact b a))

private theorem smallest_exists {opts : List Bundle} {b : Bundle} (offered : b ∈ opts) :
    ∃ a ∈ minimal opts, a ⊆ b := by
  classical
  let eligible (n : Nat) := ∃ a ∈ opts, a ⊆ b ∧ a.toFinset.card = n
  have some : ∃ n, eligible n := ⟨_,b,offered,List.Subset.refl _,rfl⟩
  obtain ⟨a,seen,sub,tight⟩ := Nat.find_spec some
  refine ⟨a,List.mem_filter.mpr ⟨seen,?_⟩,sub⟩
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hasBetter
  obtain ⟨x,hx,check⟩ := List.any_eq_true.mp hasBetter
  obtain ⟨within,strict⟩ := (proper_exact x a).mp check
  have includes : x.toFinset ⊆ a.toFinset :=
    fun c h => List.mem_toFinset.mpr (within (List.mem_toFinset.mp h))
  have different : x.toFinset ≠ a.toFinset := by
    intro eq
    exact strict (fun _ h => List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr h))
  have small := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨includes,different⟩)
  have minimum := Nat.find_min' some
    (show eligible x.toFinset.card from ⟨x,hx,(fun _ h => sub (within h)),rfl⟩)
  omega

theorem trimMenus_exact {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable (trimMenus cells) ↔ Packable cells := by
  constructor
  · rintro ⟨pick,selected,apart⟩
    have each (a : Cell) (ha : a ∈ cells) : pick a.1 ∈ minimal a.2.dedup :=
      selected _ (List.mem_map_of_mem ha)
    exact ⟨pick,fun a ha => List.mem_dedup.mp (List.mem_filter.mp (each a ha)).1,
      fun a ha b hb ne => apart (a.1,minimal a.2.dedup) (List.mem_map_of_mem ha)
        (b.1,minimal b.2.dedup) (List.mem_map_of_mem hb) ne⟩
  · rintro ⟨pick,selected,apart⟩
    have options (a : Cell) (ha : a ∈ trimMenus cells) :
        ∃ b ∈ a.2, b ⊆ pick a.1 := by
      obtain ⟨raw,seen,rfl⟩ := List.mem_map.mp ha
      exact smallest_exists (List.mem_dedup.mpr (selected raw seen))
    have keys : ((trimMenus cells).map Prod.fst).Nodup := by
      simpa [trimMenus,Function.comp_def] using unique
    obtain ⟨use,selectedUse⟩ := lift_groupwise keys (fun a b => b ⊆ pick a.1) options
    refine ⟨use,fun a ha => (selectedUse a ha).1,?_⟩
    intro a ha b hb ne
    have within := (selectedUse a ha).2
    have other := (selectedUse b hb).2
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact List.disjoint_left.mpr fun _ h k =>
      (List.disjoint_left.mp (apart x hx y hy ne)) (within h) (other k)

theorem step_keys (cells : Family) : (step cells).map Prod.fst = cells.map Prod.fst := by
  simp [step,trimMenus,project,forceFilter,Function.comp_def]

theorem step_exact {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable (step cells) ↔ Packable cells := by
  have trimmed : ((forceFilter cells).map Prod.fst).Nodup := by
    simpa [forceFilter,Function.comp_def] using unique
  have projected : ((project (forceFilter cells)).map Prod.fst).Nodup := by
    simpa [project,Function.comp_def] using trimmed
  exact (trimMenus_exact projected).trans ((project_exact trimmed).trans (forceFilter_exact cells))

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Interface
