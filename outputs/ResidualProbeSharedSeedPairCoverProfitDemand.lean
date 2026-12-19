import ResidualProbeSharedSeedPairCoverFreeProjection

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ProfitDemand

open DemandUnions (Names States)

abbrev Row := Names × Nat
abbrev Table := List Row

def keys (rows : Table) : States := rows.map Prod.fst

def newMasks (xs pins : Names) (rows : Table) : States :=
  (DemandUnions.grow xs (keys rows) pins).filter (fun p => !(keys rows).contains p)

def quote (price : Names → Nat) (high : Nat) (masks : States) : Table :=
  (masks.map (fun p => (p,price p))).filter (fun r => decide (r.2 < high))

def extend (xs pins : Names) (price : Names → Nat) (high : Nat) (rows : Table) : Table :=
  rows ++ quote price high (newMasks xs pins rows)

theorem mem_keys {rows : Table} {p : Names} : p ∈ keys rows ↔ ∃ r ∈ rows, r.1 = p :=
  List.mem_map

theorem mem_new {xs pins : Names} {rows : Table} {p : Names} :
    p ∈ newMasks xs pins rows ↔ p ∈ DemandUnions.grow xs (keys rows) pins ∧ p ∉ keys rows := by
  simp [newMasks,Bool.eq_false_iff]

theorem mem_quote {price : Names → Nat} {high : Nat} {masks : States} {r : Row} :
    r ∈ quote price high masks ↔ r.1 ∈ masks ∧ r.2 = price r.1 ∧ r.2 < high := by
  simp only [quote,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,cheap⟩
    exact ⟨hp,rfl,cheap⟩
  · rintro ⟨hp,eq,cheap⟩
    exact ⟨⟨r.1,hp,Prod.ext rfl eq.symm⟩,cheap⟩

theorem extend_preserves (xs pins : Names) (price : Names → Nat) (high : Nat) (rows : Table) :
    rows.Sublist (extend xs pins price high rows) := List.sublist_append_left _ _

theorem new_bound (xs pins : Names) (rows : Table) : (newMasks xs pins rows).length ≤ rows.length := by
  have onlyNew : (newMasks xs pins rows).toFinset ⊆
      ((keys rows).map (DemandUnions.merge xs pins)).toFinset := by
    intro a ha
    obtain ⟨made,absent⟩ := mem_new.mp (List.mem_toFinset.mp ha)
    rcases List.mem_append.mp (List.mem_dedup.mp made) with before | fresh
    · exact (absent before).elim
    · exact List.mem_toFinset.mpr fresh
  have distinct : (newMasks xs pins rows).Nodup := (List.nodup_dedup _).filter _
  have bound := (Finset.card_le_card onlyNew).trans (List.toFinset_card_le _)
  simpa only [List.toFinset_card_of_nodup distinct,List.length_map,keys] using bound

private theorem extend_keys {xs pins : Names} {price : Names → Nat} {high : Nat} {rows : Table}
    (unique : (keys rows).Nodup) : (keys (extend xs pins price high rows)).Nodup := by
  let masks := newMasks xs pins rows
  have distinct : masks.Nodup := (List.nodup_dedup _).filter _
  have sub : (keys (quote price high masks)).Sublist masks := by
    have inside : ((masks.map (fun p => (p,price p))).filter (fun r => decide (r.2 < high))).Sublist
        (masks.map (fun p => (p,price p))) := List.filter_sublist
    simpa only [keys,quote,List.map_map,Function.comp_def,List.map_id_fun',id_eq] using (inside.map Prod.fst)
  rw [show keys (extend xs pins price high rows) = keys rows ++ keys (quote price high masks) by
    simp only [extend,keys,List.map_append,masks]]
  apply List.nodup_append.mpr
  refine ⟨unique,sub.nodup distinct,?_⟩
  rintro x old _ new rfl
  exact (mem_new.mp (sub.subset new)).2 old

def Correct (xs : Names) (needs : States) (price : Names → Nat) (high : Nat) (rows : Table) : Prop :=
  (keys rows).Nodup ∧
    ∀ r : Row, r ∈ rows ↔ r.1 ∈ DemandUnions.full xs needs ∧ r.2 = price r.1 ∧ r.2 < high

def MonotonePrices (xs : Names) (price : Names → Nat) : Prop :=
  ∀ a b : Names, a ⊆ xs → b ⊆ xs → a.toFinset ⊆ b.toFinset → price a ≤ price b

private theorem full_scope {xs : Names} {needs : States} {p : Names}
    (h : p ∈ DemandUnions.full xs needs) : p ⊆ xs := by
  have eq := DemandUnions.full_canonical xs needs p h
  change xs.filter p.contains = p at eq
  exact eq ▸ (List.filter_sublist : (xs.filter p.contains).Sublist xs).subset

theorem extend_correct {xs pins : Names} {needs : States} {price : Names → Nat} {high : Nat} {rows : Table}
    (ordered : MonotonePrices xs price) (fit : pins ⊆ xs) (old : Correct xs needs price high rows) :
    Correct xs (pins::needs) price high (extend xs pins price high rows) := by
  refine ⟨extend_keys old.1,?_⟩
  intro r
  change r ∈ rows ++ quote price high (newMasks xs pins rows) ↔
    r.1 ∈ DemandUnions.grow xs (DemandUnions.full xs needs) pins ∧ r.2 = price r.1 ∧ r.2 < high
  constructor
  · intro h
    rcases List.mem_append.mp h with stored | added
    · obtain ⟨key,value,profitable⟩ := (old.2 _).mp stored
      exact ⟨DemandUnions.grow_includes _ _ _ key,value,profitable⟩
    · obtain ⟨found,value,profitable⟩ := mem_quote.mp added
      obtain ⟨source,notOld⟩ := mem_new.mp found
      rcases List.mem_append.mp (List.mem_dedup.mp source) with before | updated
      · exact (notOld before).elim
      · obtain ⟨p,hp,eq⟩ := List.mem_map.mp updated
        obtain ⟨r₀,hr₀,key⟩ := mem_keys.mp hp
        have present : p ∈ DemandUnions.full xs needs := key ▸ ((old.2 _).mp hr₀).1
        have joined : r.1 ∈ DemandUnions.grow xs (DemandUnions.full xs needs) pins :=
          List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨p,present,eq⟩))
        exact ⟨joined,value,profitable⟩
  · rintro ⟨key,value,profit⟩
    by_cases stored : r.1 ∈ keys rows
    · obtain ⟨r₀,hr₀,same⟩ := mem_keys.mp stored
      have eq : r₀ = r := Prod.ext same (((old.2 _).mp hr₀).2.1.trans (by rw [same,← value]))
      exact List.mem_append_left _ (eq ▸ hr₀)
    · have added : r.1 ∈ (DemandUnions.full xs needs).map (DemandUnions.merge xs pins) := by
        rcases List.mem_append.mp (List.mem_dedup.mp key) with prior | new
        · exact (stored (mem_keys.mpr ⟨(r.1,price r.1),(old.2 _).mpr
              ⟨prior,rfl,value ▸ profit⟩,rfl⟩)).elim
        · exact new
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp added
      have present := full_scope hp
      have nsub : (DemandUnions.merge xs pins p) ⊆ xs := (DemandUnions.merge_sublist xs pins p).subset
      have pinUnion := DemandUnions.merge_union fit present
      have le : price p ≤ price (DemandUnions.merge xs pins p) :=
        ordered p _ present nsub (pinUnion.symm ▸ Finset.subset_union_right)
      have good : price p < high := le.trans_lt (by simpa only [eq,← value] using profit)
      have inRows : p ∈ keys rows := mem_keys.mpr ⟨(p,price p),(old.2 _).mpr ⟨hp,rfl,good⟩,rfl⟩
      have candidate : r.1 ∈ newMasks xs pins rows :=
        mem_new.mpr ⟨List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨p,inRows,eq⟩)),stored⟩
      exact List.mem_append_right _ (mem_quote.mpr ⟨candidate,value,profit⟩)

def result (xs : Names) (needs : States) (price : Names → Nat) (high : Nat) : Table :=
  needs.foldr (fun p rows => extend xs p price high rows) (quote price high [[]])

theorem result_correct (xs : Names) (needs : States) (price : Names → Nat) (high : Nat)
    (fit : ∀ p ∈ needs, p ⊆ xs) (ordered : MonotonePrices xs price) :
    Correct xs needs price high (result xs needs price high) := by
  induction needs with
  | nil =>
    constructor
    · by_cases available : price [] < high <;> simp [result,quote,keys,available]
    · intro r
      exact mem_quote
  | cons head tail ih =>
    exact extend_correct ordered (fit _ (List.mem_cons_self ..))
      (ih (fun p hp => fit p (List.mem_cons_of_mem _ hp)))

theorem profitable_lower_bound {xs : Names} {needs : States} {price : Names → Nat} {high : Nat}
    (top : Names) (fit : ∀ p ∈ needs, p ⊆ xs) (ordered : MonotonePrices xs price)
    (privateName : ∀ p ∈ needs, ∃ v ∈ p, ∀ r ∈ needs, r ≠ p → v ∉ r)
    (proper : ∀ p ∈ DemandUnions.full xs needs, p ≠ top → price p < high) :
    2 ^ needs.toFinset.card ≤ (result xs needs price high).length + 1 := by
  let reachable := DemandUnions.full xs needs
  let kept := keys (result xs needs price high)
  have state := result_correct xs needs price high fit ordered
  have subs : reachable.toFinset ⊆ insert top kept.toFinset := by
    intro p hp
    by_cases eq : p = top
    · exact Finset.mem_insert.mpr (.inl eq)
    · have appears : p ∈ reachable := List.mem_toFinset.mp hp
      have row : (p,price p) ∈ result xs needs price high :=
        (state.2 _).mpr ⟨appears,rfl,proper p appears eq⟩
      have included := List.mem_toFinset.mpr (mem_keys.mpr ⟨_,row,rfl⟩)
      exact Finset.mem_insert.mpr (.inr included)
  have counts := (Finset.card_le_card subs).trans (Finset.card_insert_le top kept.toFinset)
  have beforeCard : reachable.toFinset.card = reachable.length :=
    List.toFinset_card_of_nodup (DemandUnions.full_nodup xs needs)
  have afterCard : kept.toFinset.card = kept.length := List.toFinset_card_of_nodup state.1
  rw [beforeCard,afterCard] at counts
  have upper : reachable.length ≤ (result xs needs price high).length + 1 := by
    simpa only [kept,keys,List.length_map] using counts
  exact (DemandUnions.independent_lower_bound fit privateName).trans upper

def capped (xs : Names) (rows : Table) : Option Table :=
  if rows.length ≤ xs.length then some rows else none

def step (xs pins : Names) (price : Names → Nat) (high : Nat) (state : Option Table) : Option Table :=
  state.bind (fun rows => capped xs (extend xs pins price high rows))

def collect (xs : Names) (needs : States) (price : Names → Nat) (high : Nat) : Option Table :=
  needs.foldr (fun p rows => step xs p price high rows) (capped xs (quote price high [[]]))

theorem collect_result (xs : Names) (needs : States) (price : Names → Nat) (high : Nat) :
    collect xs needs price high = capped xs (result xs needs price high) := by
  induction needs with
  | nil => rfl
  | cons pin tail ih =>
    change step xs pin price high (collect xs tail price high) =
      capped xs (extend xs pin price high (result xs tail price high))
    rw [ih]
    by_cases room : (result xs tail price high).length ≤ xs.length
    · simp [capped,step,room]
    · have tooBig : ¬ (extend xs pin price high (result xs tail price high)).length ≤ xs.length :=
        fun h => room ((extend_preserves xs pin price high _).length_le.trans h)
      simp [capped,step,room,tooBig]

theorem collected {xs : Names} {needs : States} {price : Names → Nat} {high : Nat} {r : Table}
    (h : collect xs needs price high = some r) :
    r = result xs needs price high ∧ r.length ≤ xs.length := by
  rw [collect_result] at h
  unfold capped at h
  split at h
  next fits =>
    obtain rfl := Option.some.inj h
    exact ⟨rfl,fits⟩
  next => contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ProfitDemand
