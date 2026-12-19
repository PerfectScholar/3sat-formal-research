import ResidualProbeSharedSeedPairTwinQuotientNative

/-! A common exterior gives two weighted cover states, even if the pair has an edge. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.WeightedTwins

open Cslib.Logic.PL Cslib.Complexity
open DoubleCover.Tie.FixedPoint (Adjoins)
open TwinQuotient (WeightedQuery weightedWithin readWeight)

structure Twins (g : Edges) (a b : Nat) : Prop where
  distinct : a ≠ b
  loopA : ¬ Adjoins g a a
  loopB : ¬ Adjoins g b b
  shared : ∀ z, z ≠ a → z ≠ b → (Adjoins g a z ↔ Adjoins g b z)

theorem adjacent_iff {g : Edges} {a b : Nat} :
    adjacent g a b = true ↔ Adjoins g a b := by
  simp [adjacent,Adjoins]

def test (g : Edges) (a b : Nat) : Bool :=
  (a != b) && !(adjacent g a a) && !(adjacent g b b) &&
    (vertices g).all fun z => (z == a) || (z == b) || (adjacent g a z == adjacent g b z)

private theorem active_of_adj {g : Edges} {x z : Nat} (h : Adjoins g x z) :
    z ∈ vertices g :=
  vertices_iff.mpr (h.elim (fun he => ⟨(x,z),he,.inr rfl⟩) (fun he => ⟨(z,x),he,.inl rfl⟩))

private theorem absent_of_inactive {g : Edges} {x z : Nat} (hz : z ∉ vertices g) :
    ¬ Adjoins g x z := fun h => hz (active_of_adj h)

theorem test_iff {g : Edges} {a b : Nat} : test g a b = true ↔ Twins g a b := by
  have noAdj (x : Nat) : (!(adjacent g x x)) = true ↔ ¬ Adjoins g x x := by
    rw [← adjacent_iff]
    cases adjacent g x x <;> decide
  simp only [test,Bool.and_eq_true,bne_iff_ne,noAdj,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨ne,la⟩,lb⟩,rows⟩
    refine ⟨ne,la,lb,?_⟩
    intro z za zb
    by_cases hz : z ∈ vertices g
    · have eq := (rows z hz).resolve_left (fun either => either.elim za zb)
      exact adjacent_iff.symm.trans ((Bool.eq_iff_iff.mp eq).trans adjacent_iff)
    · simp [absent_of_inactive (x := a) hz,absent_of_inactive (x := b) hz]
  · intro t
    refine ⟨⟨⟨t.distinct,t.loopA⟩,t.loopB⟩,?_⟩
    intro z _
    by_cases za : z = a
    · exact .inl (.inl za)
    by_cases zb : z = b
    · exact .inl (.inr zb)
    exact .inr (Bool.eq_iff_iff.mpr (adjacent_iff.trans ((t.shared z za zb).trans adjacent_iff.symm)))

def outside (a b : Nat) (s : Finset Nat) : Finset Nat := (s.erase a).erase b

theorem mem_outside {a b x : Nat} {s : Finset Nat} :
    x ∈ outside a b s ↔ x ≠ a ∧ x ≠ b ∧ x ∈ s := by
  simp [outside, and_left_comm]

def exteriorCover (g : Edges) (a b : Nat) (s : Finset Nat) : Prop :=
  ∀ e ∈ g, e.1 ≠ a → e.1 ≠ b → e.2 ≠ a → e.2 ≠ b → e.1 ∈ s ∨ e.2 ∈ s

def boundaryCover (g : Edges) (a b : Nat) (s : Finset Nat) : Prop :=
  ∀ z, z ≠ a → z ≠ b → Adjoins g a z → z ∈ s

def exterior (g : Edges) (b : Nat) : Edges := Pivot.drop g [b]

private theorem exterior_mem {g : Edges} {b : Nat} {e : Nat × Nat} :
    e ∈ exterior g b ↔ e ∈ g ∧ e.1 ≠ b ∧ e.2 ≠ b := by
  simp [exterior,Pivot.drop_iff]

private theorem exterior_adj {g : Edges} {b x z : Nat} (hx : x ≠ b) (hz : z ≠ b) :
    Adjoins (exterior g b) x z ↔ Adjoins g x z := by
  simp [Adjoins,exterior_mem,hx,hz]

private theorem cover_adj {g : Edges} {s : Finset Nat} (hit : edgeCover g s) {x z : Nat} :
    Adjoins g x z → x ∈ s ∨ z ∈ s :=
  fun h => h.elim (hit (x,z)) (fun he => Or.symm (hit (z,x) he))

theorem original_cover {g : Edges} {a b : Nat} (t : Twins g a b) {s : Finset Nat} :
    edgeCover g s ↔ exteriorCover g a b s ∧ (Adjoins g a b → a ∈ s ∨ b ∈ s) ∧
      ((a ∈ s ∧ b ∈ s) ∨ boundaryCover g a b s) := by
  constructor
  · intro hit
    refine ⟨fun e he _ _ _ _ => hit e he,cover_adj hit,?_⟩
    by_cases both : a ∈ s ∧ b ∈ s
    · exact .inl both
    right
    intro z za zb hz
    by_cases haveA : a ∈ s
    · exact (cover_adj hit ((t.shared z za zb).mp hz)).resolve_left (fun hb => both ⟨haveA,hb⟩)
    · exact (cover_adj hit hz).resolve_left haveA
  · rintro ⟨outer,internal,boundary⟩ ⟨u,v⟩ he
    change u ∈ s ∨ v ∈ s
    have meet {x z : Nat} (inside : x = a ∨ x = b) (za : z ≠ a) (zb : z ≠ b)
        (h : Adjoins g x z) : x ∈ s ∨ z ∈ s := by
      rcases boundary with both | all
      · exact .inl (inside.elim (fun eq => eq ▸ both.1) (fun eq => eq ▸ both.2))
      · exact .inr (all z za zb (inside.elim (fun eq => eq ▸ h)
          (fun eq => (t.shared z za zb).mpr (eq ▸ h))))
    by_cases uIn : u = a ∨ u = b
    · by_cases vIn : v = a ∨ v = b
      · rcases uIn with rfl | rfl <;> rcases vIn with rfl | rfl
        · exact (t.loopA (.inl he)).elim
        · exact internal (.inl he)
        · exact Or.symm (internal (.inr he))
        · exact (t.loopB (.inl he)).elim
      · exact meet uIn (fun h => vIn (.inl h)) (fun h => vIn (.inr h)) (.inl he)
    · by_cases vIn : v = a ∨ v = b
      · exact Or.symm (meet vIn (fun h => uIn (.inl h)) (fun h => uIn (.inr h)) (.inr he))
      · exact outer (u,v) he (fun h => uIn (.inl h)) (fun h => uIn (.inr h))
          (fun h => vIn (.inl h)) (fun h => vIn (.inr h))

theorem exterior_cover {g : Edges} {a b : Nat} (t : Twins g a b) {s : Finset Nat} :
    edgeCover (exterior g b) s ↔ exteriorCover g a b s ∧ (a ∈ s ∨ boundaryCover g a b s) := by
  constructor
  · intro hit
    refine ⟨fun e he _ ub _ vb => hit e (exterior_mem.mpr ⟨he,ub,vb⟩),?_⟩
    by_cases ha : a ∈ s
    · exact .inl ha
    · exact .inr fun z _ zb adj => (cover_adj hit ((exterior_adj t.distinct zb).mpr adj)).resolve_left ha
  · rintro ⟨outer,boundary⟩ ⟨u,v⟩ he
    obtain ⟨edge,ub,vb⟩ := exterior_mem.mp he
    change u ∈ s ∨ v ∈ s
    by_cases ua : u = a
    · by_cases va : v = a
      · subst u
        subst v
        exact (t.loopA (.inl edge)).elim
      · subst u
        exact boundary.imp id (fun h => h v va vb (.inl edge))
    · by_cases va : v = a
      · subst v
        exact (boundary.imp id (fun h => h u ua ub (.inr edge))).symm
      · exact outer (u,v) edge ua ub va vb

def toll (g table : Edges) (a b : Nat) : Nat :=
  if adjacent g a b then min (readWeight table a) (readWeight table b) else 0

def bundled (g table : Edges) (a b : Nat) : Nat :=
  readWeight table a + readWeight table b - toll g table a b

def retable (g table : Edges) (a b : Nat) : Edges :=
  (a,bundled g table a b) :: table.filter fun p => p.1 != b

theorem toll_le (g table : Edges) (a b : Nat) :
    toll g table a b ≤ readWeight table a ∧ toll g table a b ≤ readWeight table b := by
  unfold toll
  split <;> simp

private theorem readWeight_filter {table : Edges} {b x : Nat} (xb : x ≠ b) :
    readWeight (table.filter fun p => p.1 != b) x = readWeight table x := by
  induction table with
  | nil => rfl
  | cons p ps ih =>
    by_cases px : p.1 = x
    · simp [readWeight,px,xb]
    · by_cases pb : p.1 = b <;> simpa [readWeight,List.find?_cons,pb,px,xb.symm] using ih

theorem retable_at (g table : Edges) (a b : Nat) :
    readWeight (retable g table a b) a = bundled g table a b := by
  simp [retable,readWeight]

theorem retable_else {g table : Edges} {a b x : Nat} (xa : x ≠ a) (xb : x ≠ b) :
    readWeight (retable g table a b) x = readWeight table x := by
  calc
    _ = readWeight (table.filter fun p => p.1 != b) x := by
      simp [retable,readWeight,Ne.symm xa]
    _ = _ := readWeight_filter xb

private theorem sum_erase (w : Nat → Nat) (s : Finset Nat) (x : Nat) :
    (∑ z ∈ s,w z) = (∑ z ∈ s.erase x,w z) + if x ∈ s then w x else 0 := by
  by_cases hx : x ∈ s
  · simpa [hx] using (Finset.sum_erase_add _ _ hx).symm
  · simp [hx]

theorem cost_split (w : Nat → Nat) {a b : Nat} (ab : a ≠ b) (s : Finset Nat) :
    (∑ z ∈ s,w z) = (∑ z ∈ outside a b s,w z) +
      (if a ∈ s then w a else 0) + (if b ∈ s then w b else 0) := by
  rw [sum_erase w s a,sum_erase w (s.erase a) b]
  have keep : b ∈ s.erase a ↔ b ∈ s := by simp [ab.symm]
  simp only [keep,outside]
  omega

private theorem cost_outside (g table : Edges) (a b : Nat) (s : Finset Nat) :
    (∑ z ∈ outside a b s,readWeight (retable g table a b) z) =
      ∑ z ∈ outside a b s,readWeight table z :=
  Finset.sum_congr rfl (fun _ h => retable_else (mem_outside.mp h).1 (mem_outside.mp h).2.1)

private theorem toll_for_cover {g table : Edges} {a b : Nat} {s : Finset Nat}
    (inner : Adjoins g a b → a ∈ s ∨ b ∈ s) :
    toll g table a b ≤ (if a ∈ s then readWeight table a else 0) +
      (if b ∈ s then readWeight table b else 0) := by
  by_cases link : adjacent g a b
  · rcases inner (adjacent_iff.mp link) with ha | hb
    · rw [ite_eq_left ha]
      exact (toll_le g table a b).1.trans (Nat.le_add_right ..)
    · rw [ite_eq_left hb]
      exact (toll_le g table a b).2.trans (Nat.le_add_left ..)
  · simp [toll,link]

def forward (a b : Nat) (s : Finset Nat) : Finset Nat :=
  if a ∈ s ∧ b ∈ s then insert a (outside a b s) else outside a b s

def backward (g table : Edges) (a b : Nat) (u : Finset Nat) : Finset Nat :=
  let s := outside a b u
  if a ∈ u then insert a (insert b s)
  else if adjacent g a b then
    if readWeight table a ≤ readWeight table b then insert a s else insert b s
  else s

private theorem exterior_mono {g : Edges} {a b : Nat} {s u : Finset Nat}
    (h : exteriorCover g a b s) (keep : ∀ x, x ≠ a → x ≠ b → x ∈ s → x ∈ u) :
    exteriorCover g a b u :=
  fun e he ea eb fa fb => (h e he ea eb fa fb).imp (keep _ ea eb) (keep _ fa fb)

private theorem cover_forward {g : Edges} {a b : Nat} (t : Twins g a b)
    {s : Finset Nat} (h : edgeCover g s) : edgeCover (exterior g b) (forward a b s) := by
  obtain ⟨outer,_,shared⟩ := (original_cover t).mp h
  have keep (x : Nat) (xa : x ≠ a) (xb : x ≠ b) (inS : x ∈ s) :
      x ∈ forward a b s := by
    have h := mem_outside.mpr ⟨xa,xb,inS⟩
    unfold forward
    split
    · exact Finset.mem_insert_of_mem h
    · exact h
  apply (exterior_cover t).mpr
  refine ⟨exterior_mono outer keep,?_⟩
  rcases shared with both | all
  · exact .inl (by simp [forward,both])
  · exact .inr fun z za zb adj => keep z za zb (all z za zb adj)

private theorem cover_backward {g table : Edges} {a b : Nat} (t : Twins g a b)
    {u : Finset Nat} (h : edgeCover (exterior g b) u) : edgeCover g (backward g table a b u) := by
  obtain ⟨outer,shared⟩ := (exterior_cover t).mp h
  have keep (x : Nat) (xa : x ≠ a) (xb : x ≠ b) (inU : x ∈ u) :
      x ∈ backward g table a b u := by
    have here := mem_outside.mpr ⟨xa,xb,inU⟩
    unfold backward
    split
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem here)
    · split
      · split <;> exact Finset.mem_insert_of_mem here
      · exact here
  apply (original_cover t).mpr
  refine ⟨exterior_mono outer keep,?_,?_⟩
  · intro adj
    have hit := adjacent_iff.mpr adj
    unfold backward
    by_cases hu : a ∈ u
    · simp [hu]
    · by_cases weight : readWeight table a ≤ readWeight table b <;> simp [hu,hit,weight]
  · rcases shared with ha | all
    · exact .inl (by simp [backward,ha])
    · exact .inr fun z za zb adj => keep z za zb (all z za zb adj)

private theorem erase_outside (a b : Nat) (s : Finset Nat) : outside a b (outside a b s) = outside a b s := by
  ext x
  simp +contextual [mem_outside]

private theorem outside_insert_left (a b : Nat) (s : Finset Nat) :
    outside a b (insert a s) = outside a b s := by
  ext x
  simp +contextual [mem_outside]

private theorem outside_insert_right (a b : Nat) (s : Finset Nat) :
    outside a b (insert b s) = outside a b s := by
  ext x
  simp +contextual [mem_outside]

theorem cost_forward {g table : Edges} {a b : Nat} (t : Twins g a b)
    {s : Finset Nat} (cover : edgeCover g s) :
    toll g table a b + (∑ x ∈ forward a b s, readWeight (retable g table a b) x) ≤
      ∑ x ∈ s,readWeight table x := by
  let charge := toll g table a b
  have bounded : charge ≤ readWeight table a := (toll_le g table a b).1
  have minimum : charge ≤ _ := toll_for_cover (table := table) ((original_cover t).mp cover).2.1
  rw [cost_split (readWeight table) t.distinct s]
  rw [cost_split (readWeight (retable g table a b)) t.distinct (forward a b s),
    cost_outside,retable_at]
  by_cases both : a ∈ s ∧ b ∈ s
  · simp [forward,both,outside_insert_left,erase_outside,mem_outside,t.distinct.symm,
      bundled]
    change charge + (_ + (_ + _ - charge)) ≤ _
    omega
  · simp [forward,both,erase_outside,mem_outside]
    dsimp [charge] at minimum
    omega

theorem cost_backward {g table : Edges} {a b : Nat} (t : Twins g a b) (u : Finset Nat) :
    (∑ x ∈ backward g table a b u, readWeight table x) ≤
      toll g table a b + (∑ x ∈ u,readWeight (retable g table a b) x) := by
  rw [cost_split (readWeight table) t.distinct (backward g table a b u),
    cost_split (readWeight (retable g table a b)) t.distinct u,cost_outside,retable_at]
  have bounded := (toll_le g table a b).1
  by_cases ha : a ∈ u
  · simp [backward,ha,outside_insert_left,outside_insert_right,erase_outside,bundled]
    omega
  · by_cases link : adjacent g a b
    · by_cases le : readWeight table a ≤ readWeight table b
      · simp [backward,ha,link,le,outside_insert_left,erase_outside,mem_outside,t.distinct.symm,toll]
        omega
      · have le' : readWeight table b ≤ readWeight table a := by omega
        simp [backward,ha,link,le,outside_insert_right,erase_outside,mem_outside,t.distinct,
          toll,Nat.min_eq_right le']
        omega
    · simp [backward,ha,link,erase_outside,mem_outside,toll]

def reduced (q : WeightedQuery) (a b : Nat) : WeightedQuery :=
  ((exterior q.1.1 b,retable q.1.1 q.1.2 a b),q.2 - toll q.1.1 q.1.2 a b)

theorem reduced_exact (q : WeightedQuery) {a b : Nat} (t : Twins q.1.1 a b) :
    weightedWithin q ↔ toll q.1.1 q.1.2 a b ≤ q.2 ∧ weightedWithin (reduced q a b) := by
  constructor
  · rintro ⟨s,hit,lim⟩
    have bound := (cost_forward (table := q.1.2) t hit).trans lim
    refine ⟨by omega, forward a b s,cover_forward t hit,?_⟩
    change (∑ x ∈ forward a b s,readWeight (retable q.1.1 q.1.2 a b) x) ≤
      q.2 - toll q.1.1 q.1.2 a b
    omega
  · rintro ⟨budget,u,hit,lim⟩
    refine ⟨backward q.1.1 q.1.2 a b u,cover_backward t hit,?_⟩
    have bound := cost_backward (table := q.1.2) t u
    change (∑ x ∈ u,readWeight (retable q.1.1 q.1.2 a b) x) ≤
      q.2 - toll q.1.1 q.1.2 a b at lim
    omega

def pairs (g : Edges) : Edges :=
  let vs := vertices g
  vs.flatMap fun a => vs.map (a, ·)

theorem mem_pairs {g : Edges} {p : Nat × Nat} :
    p ∈ pairs g ↔ p.1 ∈ vertices g ∧ p.2 ∈ vertices g := by
  obtain ⟨a,b⟩ := p
  simp [pairs]

def pick (g : Edges) : Option (Nat × Nat) :=
  (pairs g).find? fun p => test g p.1 p.2

theorem pick_some {g : Edges} {p : Nat × Nat} (h : pick g = some p) :
    p.1 ∈ vertices g ∧ p.2 ∈ vertices g ∧ Twins g p.1 p.2 :=
  ⟨(mem_pairs.mp (List.mem_of_find?_eq_some h)).1,(mem_pairs.mp (List.mem_of_find?_eq_some h)).2,
    test_iff.mp (List.find?_some (p := fun p : Nat × Nat => test g p.1 p.2) h)⟩

theorem pick_none {g : Edges} :
    pick g = none ↔ ∀ a ∈ vertices g, ∀ b ∈ vertices g, ¬ Twins g a b := by
  rw [pick,List.find?_eq_none]
  constructor
  · intro h a ha b hb valid
    exact h (a,b) (mem_pairs.mpr ⟨ha,hb⟩) (test_iff.mpr valid)
  · intro h p hp accepted
    obtain ⟨ha,hb⟩ := mem_pairs.mp hp
    exact h p.1 ha p.2 hb (test_iff.mp accepted)

def rejected : WeightedQuery := (([(0,0)],[(0,1)]),0)

theorem rejected_false : ¬ weightedWithin rejected := by
  rintro ⟨s,cover,lim⟩
  have must : 0 ∈ s := (cover (0,0) (by simp [rejected])).elim id id
  have one : readWeight rejected.1.2 0 = 1 := rfl
  have bound := Finset.single_le_sum (f := readWeight rejected.1.2)
    (fun _ _ => Nat.zero_le _) must
  rw [one] at bound
  change _ ≤ 0 at lim
  omega

def applyPair (q : WeightedQuery) (p : Nat × Nat) : WeightedQuery :=
  if toll q.1.1 q.1.2 p.1 p.2 ≤ q.2 then reduced q p.1 p.2 else rejected

def step (q : WeightedQuery) : Option WeightedQuery :=
  (pick q.1.1).map (applyPair q)

theorem step_exact {q next : WeightedQuery} (h : step q = some next) :
    weightedWithin q ↔ weightedWithin next := by
  unfold step at h
  cases found : pick q.1.1 with
  | none => simp [found] at h
  | some p =>
    have twins := (pick_some found).2.2
    have eq : applyPair q p = next := by simpa [found] using h
    rw [← eq,applyPair,reduced_exact q twins]
    by_cases room : toll q.1.1 q.1.2 p.1 p.2 ≤ q.2
    · simp [room]
    · simp [room,rejected_false]

theorem step_none {q : WeightedQuery} :
    step q = none ↔ ∀ a ∈ vertices q.1.1, ∀ b ∈ vertices q.1.1, ¬ Twins q.1.1 a b := by
  rw [step,Option.map_eq_none_iff,pick_none]

theorem exterior_decreases {g : Edges} {b : Nat} (hb : b ∈ vertices g) :
    (vertices (exterior g b)).toFinset.card < (vertices g).toFinset.card := by
  have sub : (vertices (exterior g b)).toFinset ⊆ ((vertices g).toFinset.erase b) := by
    intro x hx
    obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp hx)
    obtain ⟨edge,left,right⟩ := exterior_mem.mp he
    refine Finset.mem_erase.mpr ⟨?_,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,edge,side⟩)⟩
    exact side.elim (fun h => h ▸ left) (fun h => h ▸ right)
  exact (Finset.card_le_card sub).trans_lt (Finset.card_erase_lt_of_mem (List.mem_toFinset.mpr hb))

theorem step_decreases {q next : WeightedQuery} (h : step q = some next) :
    (vertices next.1.1).toFinset.card < (vertices q.1.1).toFinset.card := by
  unfold step at h
  cases found : pick q.1.1 with
  | none => simp [found] at h
  | some p =>
    have valid := pick_some found
    have eq : applyPair q p = next := by simpa [found] using h
    rw [← eq,applyPair]
    split
    · exact exterior_decreases valid.2.1
    · have contains : {p.1,p.2} ⊆ (vertices q.1.1).toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | other
        · exact List.mem_toFinset.mpr valid.1
        · obtain rfl := Finset.mem_singleton.mp other
          exact List.mem_toFinset.mpr valid.2.1
      have count := Finset.card_le_card contains
      rw [Finset.card_pair valid.2.2.distinct] at count
      change 1 < _
      omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.WeightedTwins
