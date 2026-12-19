import ResidualNAEQuadraticCliqueFourRewrite

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select

set_option maxHeartbeats 4200000

abbrev Key := Int × Nat
abbrev Table (α : Type) := List (Key × List α)

def total (price : α → Key) (xs : List α) : Key :=
  ((xs.map fun x => (price x).1).sum,(xs.map fun x => (price x).2).sum)

def lookup (ts : Table α) (k : Key) : Option (List α) :=
  ts.findSome? (fun entry => if entry.1 == k then some entry.2 else none)

theorem lookup_hit {ts : Table α} {k : Key} {ws : List α} (h : lookup ts k = some ws) :
    (k,ws) ∈ ts := by
  obtain ⟨pre,entry,post,split,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  rcases entry with ⟨j,ys⟩
  dsimp only at hit
  by_cases eq : j = k
  · have values : ys = ws := by simpa [eq] using hit
    subst j
    subst ys
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  · simp [eq] at hit

theorem lookup_exists {ts : Table α} {k : Key} {ws : List α} (h : (k,ws) ∈ ts) :
    ∃ v, lookup ts k = some v := by
  cases hit : lookup ts k with
  | some v => exact ⟨v,rfl⟩
  | none =>
    have no := List.findSome?_eq_none_iff.mp hit (k,ws) h
    simp at no

def offer (price : α → Key) (ts : Table α) (x : α) (k : Key) : Option (List α) :=
  (lookup ts k).orElse (fun _ =>
    if (price x).2 ≤ k.2 then
      (lookup ts (k.1-(price x).1,k.2-(price x).2)).map (x::·)
    else none)

def step (price : α → Key) (box : List Key) (ts : Table α) (x : α) : Table α :=
  box.filterMap (fun k => (offer price ts x k).map (k,·))

def table (price : α → Key) (box : List Key) (xs : List α) : Table α :=
  xs.reverse.foldl (step price box) [((0,0),[])]

@[simp] theorem table_cons (price : α → Key) (box : List Key) (x : α) (xs : List α) :
    table price box (x::xs) = step price box (table price box xs) x := by
  simp [table,List.foldl_append]

theorem step_hit {price : α → Key} {box : List Key} {ts : Table α} {x : α}
    {k : Key} {ws : List α} (h : (k,ws) ∈ step price box ts x) :
    k ∈ box ∧ ((k,ws) ∈ ts ∨
      ∃ tail, ws = x::tail ∧ (price x).2 ≤ k.2 ∧
        ((k.1-(price x).1,k.2-(price x).2),tail) ∈ ts) := by
  obtain ⟨j,hj,hit⟩ := List.mem_filterMap.mp h
  cases same : lookup ts j with
  | some old =>
    have eq : (j,old) = (k,ws) := by simpa [offer,same] using hit
    cases eq
    exact ⟨hj,Or.inl (lookup_hit same)⟩
  | none =>
    by_cases fits : (price x).2 ≤ j.2
    · cases found : lookup ts (j.1-(price x).1,j.2-(price x).2) with
      | none => simp [offer,same,fits,found] at hit
      | some tail =>
        have eq : (j,x::tail) = (k,ws) := by simpa [offer,same,fits,found] using hit
        cases eq
        exact ⟨hj,Or.inr ⟨tail,rfl,fits,lookup_hit found⟩⟩
    · simp [offer,same,fits] at hit

theorem table_sound {price : α → Key} {box : List Key} {xs ws : List α} {k : Key}
    (h : (k,ws) ∈ table price box xs) : ws.Sublist xs ∧ total price ws = k := by
  induction xs generalizing k ws with
  | nil =>
    have eq : (k,ws) = ((0,0),[]) := by simpa [table] using h
    cases eq
    exact ⟨List.Sublist.slnil,rfl⟩
  | cons x xs ih =>
    rw [table_cons] at h
    rcases (step_hit h).2 with skip | ⟨tail,rfl,fits,take⟩
    · obtain ⟨sub,eq⟩ := ih skip
      exact ⟨sub.cons x,eq⟩
    · obtain ⟨sub,eq⟩ := ih take
      refine ⟨sub.cons_cons x,Prod.ext ?_ ?_⟩
      · have z := congrArg Prod.fst eq
        simp only [total,List.map_cons,List.sum_cons] at z ⊢
        omega
      · have z := congrArg Prod.snd eq
        simp only [total,List.map_cons,List.sum_cons] at z ⊢
        omega

def ContainsTotals (price : α → Key) (box : List Key) (xs : List α) : Prop :=
  ∀ ws, ws.Sublist xs → total price ws ∈ box

theorem table_complete {price : α → Key} {box : List Key} {xs ws : List α}
    (fits : ContainsTotals price box xs) (sub : ws.Sublist xs) :
    ∃ v, (total price ws,v) ∈ table price box xs := by
  induction xs generalizing ws with
  | nil =>
    have eq := List.sublist_nil.mp sub
    subst ws
    exact ⟨[],by simp [table,total]⟩
  | cons x xs ih =>
    let k := total price ws
    have here : k ∈ box := fits ws sub
    have smaller : ContainsTotals price box xs := fun v h => fits v (h.cons x)
    rw [table_cons]
    have enter {v : List α} (h : offer price (table price box xs) x k = some v) :
        (k,v) ∈ step price box (table price box xs) x :=
      List.mem_filterMap.mpr ⟨k,here,by simp [h]⟩
    cases skip : lookup (table price box xs) k with
    | some v => exact ⟨v,enter (by simp [offer,skip])⟩
    | none =>
      rcases List.sublist_cons_iff.mp sub with absent | ⟨tail,rfl,small⟩
      · obtain ⟨v,h⟩ := lookup_exists (ih smaller absent).choose_spec
        rw [skip] at h
        contradiction
      · obtain ⟨v,h⟩ := lookup_exists (ih smaller small).choose_spec
        have price_le : (price x).2 ≤ k.2 := by simp [k,total]
        have eq : (k.1-(price x).1,k.2-(price x).2) = total price tail := by
          simp [k,total]
        exact ⟨x::v,enter (by simp [offer,skip,price_le,eq,h])⟩

def improve (best next : Key × List α) : Key × List α :=
  if next.1.1 == 0 && decide (best.1.2 < next.1.2) then next else best

def best (price : α → Key) (box : List Key) (xs : List α) : List α :=
  ((table price box xs).foldl improve ((0,0),[])).2

private theorem fold_best {xs : Table α} {start : Key × List α} (zero : start.1.1 = 0) :
    let out := xs.foldl improve start
    (out = start ∨ out ∈ xs) ∧ out.1.1 = 0 ∧ start.1.2 ≤ out.1.2 ∧
      ∀ row ∈ xs, row.1.1 = 0 → row.1.2 ≤ out.1.2 := by
  induction xs generalizing start with
  | nil => simp [zero]
  | cons row rows ih =>
    let new := improve start row
    have info : (new = start ∨ new = row) ∧ new.1.1 = 0 ∧ start.1.2 ≤ new.1.2 ∧
        (row.1.1 = 0 → row.1.2 ≤ new.1.2) := by
      by_cases z : row.1.1 = 0
      · by_cases better : start.1.2 < row.1.2
        · simp [new,improve,z,better,better.le]
        · simp [new,improve,z,better,Nat.le_of_not_gt better,zero]
      · simp [new,improve,z,zero]
    obtain ⟨source,zeroOut,nondecreasing,maximal⟩ := ih info.2.1
    simp only [List.foldl_cons]
    change (rows.foldl improve new = start ∨ rows.foldl improve new ∈ row::rows) ∧ _ = _ ∧ _ ≤ _ ∧ _
    refine ⟨?_,zeroOut,info.2.2.1.trans nondecreasing,?_⟩
    · rcases source with same | other
      · rcases info.1 with old | head
        · exact Or.inl (same.trans old)
        · exact Or.inr (by rw [same,head]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ other)
    · intro item inside z
      rcases List.mem_cons.mp inside with rfl | later
      · exact (info.2.2.2 z).trans nondecreasing
      · exact maximal item later z

theorem best_sound (price : α → Key) (box : List Key) (xs : List α) :
    (best price box xs).Sublist xs ∧ (total price (best price box xs)).1 = 0 := by
  let out := (table price box xs).foldl improve ((0,0),[])
  obtain ⟨old | picked,zero,_⟩ := fold_best (xs := table price box xs) (start := ((0,0),[])) rfl
  · change out = _ at old
    change out.2.Sublist xs ∧ (total price out.2).1 = 0
    simp [old,total]
  · have h := table_sound (k := out.1) (ws := out.2) (by simpa only [Prod.eta] using picked)
    exact ⟨h.1,(congrArg Prod.fst h.2).trans zero⟩

theorem best_optimal {price : α → Key} {box : List Key} {xs ws : List α}
    (fits : ContainsTotals price box xs) (sub : ws.Sublist xs) (zero : (total price ws).1 = 0) :
    (total price ws).2 ≤ (total price (best price box xs)).2 := by
  let out := (table price box xs).foldl improve ((0,0),[])
  obtain ⟨v,h⟩ := table_complete fits sub
  obtain ⟨used,_,_,optimal⟩ := fold_best (xs := table price box xs) (start := ((0,0),[])) rfl
  have bound : (total price ws).2 ≤ out.1.2 := optimal (total price ws,v) h zero
  have value : total price out.2 = out.1 := by
    rcases used with old | picked
    · change out = _ at old
      rw [old]
      rfl
    · exact (table_sound (by simpa only [Prod.eta] using picked : (out.1,out.2) ∈ table price box xs)).2
  change _ ≤ (total price out.2).2
  rwa [value]

#print axioms table_sound
#print axioms table_complete
#print axioms best_sound
#print axioms best_optimal

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select
