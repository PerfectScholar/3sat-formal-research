import ResidualSemanticSupportPrivateWitnessFusionLookaheadNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History

open Join (Holds)
open TwoTerminal (Names)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

abbrev Block := List Cell
abbrev Entry := Block × Cell
abbrev Layout := List Entry

def key (e : Entry) : Nat := e.2.2
def scope (e : Entry) : Names := e.2.1.1
def state (es : Layout) : State := es.map Prod.snd

def occurs (bs : Block) (v : Nat) : Prop := ∃ c ∈ bs, v ∈ c.1.1

theorem occurs_append {as bs : Block} {v : Nat} :
    occurs (as ++ bs) v ↔ occurs as v ∨ occurs bs v := by
  simp only [occurs,List.mem_append]
  exact ⟨fun ⟨c,h,on⟩ => h.imp (fun l => ⟨c,l,on⟩) (fun r => ⟨c,r,on⟩),
    fun h => h.elim (fun ⟨c,l,on⟩ => ⟨c,Or.inl l,on⟩) (fun ⟨c,r,on⟩ => ⟨c,Or.inr r,on⟩)⟩

def outside (es : Layout) (k v : Nat) : Prop :=
  ∃ e ∈ es, key e ≠ k ∧ occurs e.1 v

def Single (bs : Block) : Prop :=
  ∀ x ∈ bs, ∀ y ∈ bs, x = y

def Projects (bs : Block) (ports : Names) (a : Nat → Bool) : Prop :=
  ∃ w : Nat → Bool, (∀ v ∈ ports, w v = a v) ∧ ∀ c ∈ bs, Holds w c.1

def Leader (e : Entry) : Prop :=
  (∃ c ∈ e.1, c.2 = key e) ∧ ∀ c ∈ e.1, key e ≤ c.2

def Clean (f : Join.Factor) : Prop :=
  f.1.Nodup ∧ f.2.Nodup ∧ ∀ row ∈ f.2, row.Sublist f.1

structure Describes (es : Layout) (e : Entry) : Prop where
  leader : Leader e
  scope_exact : ∀ v, v ∈ scope e ↔ occurs e.1 v ∧ (Single e.1 ∨ outside es (key e) v)
  table_exact : ∀ a, Holds a e.2.1 ↔ Projects e.1 (scope e) a
  single_payload : Single e.1 → ∀ c ∈ e.1, e.2 = c
  merged_clean : ¬ Single e.1 → Clean e.2.1

def Valid (es : Layout) : Prop :=
  Keyed (state es) ∧ ∀ e ∈ es, Describes es e

def seed (ts : State) : Layout := ts.map fun c => ([c],c)

theorem seed_state (ts : State) : state (seed ts) = ts := by
  rw [state,seed,List.map_map]
  change ts.map id = ts
  simp

private theorem holds_congr {a b : Nat → Bool} {f : Join.Factor} (h : ∀ v ∈ f.1, a v = b v)
    (well : Holds b f) : Holds a f := by
  obtain ⟨w,hw,ok⟩ := well
  exact ⟨w,hw,fun v hv => (h v hv).trans (ok v hv)⟩

theorem seed_valid {ts : State} (keyed : Keyed ts) : Valid (seed ts) := by
  refine ⟨by rwa [seed_state],?_⟩
  intro e he
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
  have one : Single [c] := by
    intro x hx y hy
    have a : x = c := by simpa using hx
    have b : y = c := by simpa using hy
    exact a.trans b.symm
  refine ⟨?_,?_,?_,?_,fun bad => (bad one).elim⟩
  · refine ⟨⟨c,List.mem_cons_self,rfl⟩,?_⟩
    intro x hx
    have eq : x = c := by simpa using hx
    subst x
    rfl
  · intro v
    simp [scope,occurs,one]
  · intro a
    constructor
    · intro holds
      refine ⟨a,fun _ _ => rfl,?_⟩
      intro x hx
      have same : x = c := by simpa using hx
      subst x
      exact holds
    · rintro ⟨u,agrees,holds⟩
      exact holds_congr (fun v hv => (agrees v hv).symm) (holds c List.mem_cons_self)
  · intro _ x hx
    exact (show x = c from by simpa using hx).symm

def kept (es : Layout) (a b : Entry) : Layout :=
  es.filter fun e => (key e != key a) && (key e != key b)

theorem mem_kept {es : Layout} {a b e : Entry} :
    e ∈ kept es a b ↔ e ∈ es ∧ key e ≠ key a ∧ key e ≠ key b := by
  simp only [kept,List.mem_filter,Bool.and_eq_true,bne_iff_ne]

def mergeHead (es : Layout) (a b : Entry) : Entry :=
  (a.1 ++ b.1,summary (state es) (a.2,b.2))

def merge (es : Layout) (a b : Entry) : Layout :=
  mergeHead es a b :: kept es a b

theorem kept_state (es : Layout) (a b : Entry) :
    state (kept es a b) = rest (state es) (a.2,b.2) := by
  unfold state rest cut
  rw [List.filter_filter,List.filter_map]
  rw [kept]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [key,Bool.and_comm,Function.comp_apply]

theorem merge_state (es : Layout) (a b : Entry) :
    state (merge es a b) = replace (state es) (a.2,b.2) := by
  change summary (state es) (a.2,b.2) :: state (kept es a b) =
    summary (state es) (a.2,b.2) :: rest (state es) (a.2,b.2)
  rw [kept_state]

private theorem occurs_of_scope {es : Layout} {e : Entry} {v : Nat}
    (valid : Valid es) (he : e ∈ es) (on : v ∈ scope e) : occurs e.1 v :=
  ((valid.2 e he).scope_exact v |>.mp on).1

private theorem scope_of_other {es : Layout} {e other : Entry} {v : Nat}
    (valid : Valid es) (he : e ∈ es) (ho : other ∈ es) (apart : key other ≠ key e)
    (here : occurs e.1 v) (there : occurs other.1 v) : v ∈ scope e :=
  ((valid.2 e he).scope_exact v).mpr ⟨here,Or.inr ⟨other,ho,apart,there⟩⟩

private theorem key_injective {es : Layout} {a b : Entry} (keyed : Keyed (state es))
    (ha : a ∈ es) (hb : b ∈ es) (same : key a = key b) : a = b := by
  have nodup : (es.map key).Nodup := by
    change (es.map (fun e : Entry => e.2.2)).Nodup
    simpa [Keyed,state,List.map_map,Function.comp_def] using keyed
  clear keyed
  induction es with
  | nil => simp at ha
  | cons x tail ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp ha with rfl | atA
    · rcases List.mem_cons.mp hb with rfl | atB
      · rfl
      · exact (absent (List.mem_map.mpr ⟨b,atB,same.symm⟩)).elim
    · rcases List.mem_cons.mp hb with rfl | atB
      · exact (absent (List.mem_map.mpr ⟨a,atA,same⟩)).elim
      · exact ih atA atB unique

private theorem outside_survivor {es : Layout} {a b e : Entry} {v : Nat}
    (valid : Valid es) (ha : a ∈ es) (hb : b ∈ es) (he : e ∈ kept es a b) :
    outside (merge es a b) (key e) v ↔ outside es (key e) v := by
  obtain ⟨_,offA,offB⟩ := mem_kept.mp he
  constructor
  · rintro ⟨x,hx,apart,seen⟩
    rcases List.mem_cons.mp hx with rfl | old
    · rcases occurs_append.mp seen with onA | onB
      · exact ⟨a,ha,Ne.symm offA,onA⟩
      · exact ⟨b,hb,Ne.symm offB,onB⟩
    · exact ⟨x,(mem_kept.mp old).1,apart,seen⟩
  · rintro ⟨x,hx,apart,seen⟩
    by_cases ka : key x = key a
    · have same := key_injective valid.1 hx ha ka
      subst x
      exact ⟨mergeHead es a b,List.mem_cons_self,Ne.symm offA,occurs_append.mpr (Or.inl seen)⟩
    · by_cases kb : key x = key b
      · have same := key_injective valid.1 hx hb kb
        subst x
        exact ⟨mergeHead es a b,List.mem_cons_self,Ne.symm offA,occurs_append.mpr (Or.inr seen)⟩
      · exact ⟨x,List.mem_cons_of_mem _ (mem_kept.mpr ⟨hx,ka,kb⟩),apart,seen⟩

private theorem merged_outside {es : Layout} {a b : Entry} {v : Nat} :
    outside (merge es a b) (key a) v ↔ ∃ e ∈ kept es a b, occurs e.1 v := by
  constructor
  · rintro ⟨x,hx,apart,on⟩
    rcases List.mem_cons.mp hx with rfl | old
    · exact (apart rfl).elim
    · exact ⟨x,old,on⟩
  · rintro ⟨x,hx,on⟩
    exact ⟨x,List.mem_cons_of_mem _ hx,(mem_kept.mp hx).2.1,on⟩

theorem frontier_exact {es : Layout} {a b : Entry} (valid : Valid es)
    (ha : a ∈ es) (hb : b ∈ es) (v : Nat) :
    v ∈ frontier (state es) (a.2,b.2) ↔
      occurs (a.1 ++ b.1) v ∧ ∃ e ∈ kept es a b, occurs e.1 v := by
  rw [mem_frontier,← kept_state]
  constructor
  · rintro ⟨inside,w,hw,on⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    refine ⟨occurs_append.mpr (inside.imp (occurs_of_scope valid ha) (occurs_of_scope valid hb)),
      z,hz,occurs_of_scope valid (mem_kept.mp hz).1 on⟩
  · rintro ⟨inside,z,hz,there⟩
    obtain ⟨hz₀,za,zb⟩ := mem_kept.mp hz
    have pair : v ∈ scope a ∨ v ∈ scope b := (occurs_append.mp inside).imp
      (fun on => scope_of_other valid ha hz₀ za on there)
      (fun on => scope_of_other valid hb hz₀ zb on there)
    have zScope : v ∈ scope z := (occurs_append.mp inside).elim
      (fun on => scope_of_other valid hz₀ ha (Ne.symm za) there on)
      (fun on => scope_of_other valid hz₀ hb (Ne.symm zb) there on)
    exact ⟨pair,z.2,List.mem_map.mpr ⟨z,hz,rfl⟩,zScope⟩

private theorem both_scopes {es : Layout} {a b : Entry} {v : Nat}
    (valid : Valid es) (ha : a ∈ es) (hb : b ∈ es) (apart : key a ≠ key b)
    (insideA : occurs a.1 v) (insideB : occurs b.1 v) : v ∈ scope a ∧ v ∈ scope b :=
  ⟨scope_of_other valid ha hb (Ne.symm apart) insideA insideB,
    scope_of_other valid hb ha apart insideB insideA⟩

theorem merge_projection {es : Layout} {a b : Entry} (valid : Valid es)
    (ha : a ∈ es) (hb : b ∈ es) (apart : key a ≠ key b) (m : Nat → Bool) :
    Holds m (mergeHead es a b).2.1 ↔ Projects (a.1 ++ b.1) (scope (mergeHead es a b)) m := by
  let port := frontier (state es) (a.2,b.2)
  have inside (v : Nat) (on : v ∈ port) : v ∈ scope a ∨ v ∈ scope b :=
    (mem_frontier.mp on).1
  change Holds m (Sparse.fuse port (a.2.1,b.2.1)) ↔ Projects (a.1 ++ b.1) port m
  rw [Sparse.fuse_exact inside]
  constructor
  · rintro ⟨mid,border,holdsA,holdsB⟩
    obtain ⟨u,readA,modelA⟩ := ((valid.2 a ha).table_exact mid).mp holdsA
    obtain ⟨w,readB,modelB⟩ := ((valid.2 b hb).table_exact mid).mp holdsB
    classical
    let combined (v : Nat) : Bool := if occurs a.1 v then u v else w v
    have onA (v : Nat) (h : occurs a.1 v) : combined v = u v := ite_eq_left h
    have onB (v : Nat) (h : occurs b.1 v) : combined v = w v := by
      by_cases both : occurs a.1 v
      · obtain ⟨l,r⟩ := both_scopes valid ha hb apart both h
        exact (onA v both).trans ((readA v l).trans (readB v r).symm)
      · exact ite_eq_right both
    refine ⟨combined,?_,?_⟩
    · intro v hv
      rcases inside v hv with l | r
      · exact (onA v (occurs_of_scope valid ha l)).trans ((readA v l).trans (border v hv))
      · exact (onB v (occurs_of_scope valid hb r)).trans ((readB v r).trans (border v hv))
    · intro x hx
      rcases List.mem_append.mp hx with l | r
      · exact holds_congr (fun v hv => onA v ⟨x,l,hv⟩) (modelA x l)
      · exact holds_congr (fun v hv => onB v ⟨x,r,hv⟩) (modelB x r)
  · rintro ⟨w,border,source⟩
    refine ⟨w,border,?_,?_⟩
    · exact ((valid.2 a ha).table_exact w).mpr ⟨w,fun _ _ => rfl,
        fun x hx => source x (List.mem_append_left _ hx)⟩
    · exact ((valid.2 b hb).table_exact w).mpr ⟨w,fun _ _ => rfl,
        fun x hx => source x (List.mem_append_right _ hx)⟩

theorem summary_clean (ts : State) (p : Job) : Clean (summary ts p).1 := by
  let border := frontier ts p
  have unique : border.Nodup := List.Nodup.filter _ (List.nodup_dedup _)
  change Clean (Sparse.fuse border (p.1.1,p.2.1))
  refine ⟨unique,List.nodup_dedup _,?_⟩
  intro row h
  obtain ⟨_,_,_,_,_,rfl⟩ := Sparse.mem_combine.mp h
  exact List.filter_sublist

theorem merge_valid {es : Layout} {a b : Entry} (valid : Valid es)
    (ha : a ∈ es) (hb : b ∈ es) (ordered : key a < key b) :
    Valid (merge es a b) := by
  refine ⟨by rw [merge_state]; exact keyed_replace valid.1 _,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | old
  · obtain ⟨a₀,aMem,aKey⟩ := (valid.2 a ha).leader.1
    obtain ⟨b₀,bMem,bKey⟩ := (valid.2 b hb).leader.1
    have multi : ¬ Single (a.1 ++ b.1) := by
      intro one
      have same := one a₀ (List.mem_append_left _ aMem) b₀ (List.mem_append_right _ bMem)
      exact Nat.ne_of_lt ordered (aKey.symm.trans ((congrArg Prod.snd same).trans bKey))
    refine ⟨?_,?_,merge_projection valid ha hb (Nat.ne_of_lt ordered),
      fun one => (multi one).elim,fun _ => summary_clean _ _⟩
    · refine ⟨⟨a₀,List.mem_append_left _ aMem,aKey⟩,?_⟩
      intro x hx
      rcases List.mem_append.mp hx with l | r
      · exact (valid.2 a ha).leader.2 x l
      · exact ordered.le.trans ((valid.2 b hb).leader.2 x r)
    · intro v
      change v ∈ frontier (state es) (a.2,b.2) ↔
        occurs (a.1 ++ b.1) v ∧ (Single (a.1 ++ b.1) ∨ outside (merge es a b) (key a) v)
      rw [frontier_exact valid ha hb,merged_outside]
      simp [multi]
  · have before := valid.2 e (mem_kept.mp old).1
    refine ⟨before.leader,?_ ,before.table_exact,before.single_payload,before.merged_clean⟩
    intro v
    rw [outside_survivor valid ha hb old]
    exact before.scope_exact v

inductive From (root : State) : Layout → Prop where
  | initial : Keyed root → From root (seed root)
  | fusion {es a b} : From root es → a ∈ es → b ∈ es → key a < key b → From root (merge es a b)

theorem history_valid {ts : State} {es : Layout} (h : From ts es) : Valid es := by
  induction h with
  | initial keyed => exact seed_valid keyed
  | fusion _ ha hb ordered ih => exact merge_valid ih ha hb ordered

theorem root_keyed {ts : State} {es : Layout} (h : From ts es) : Keyed ts := by
  induction h with
  | initial keyed => exact keyed
  | fusion _ _ _ _ ih => exact ih

theorem root_cell_eq {ts : State} {a b : Cell} (unique : Keyed ts)
    (ha : a ∈ ts) (hb : b ∈ ts) (same : a.2 = b.2) : a = b := by
  have aHit : ([a],a) ∈ seed ts := List.mem_map.mpr ⟨a,ha,rfl⟩
  have bHit : ([b],b) ∈ seed ts := List.mem_map.mpr ⟨b,hb,rfl⟩
  exact congrArg Prod.snd (key_injective (seed_valid unique).1 aHit bHit same)

def origins (es : Layout) : State := es.flatMap Prod.fst

private theorem merge_origins {es : Layout} {a b : Entry} (valid : Valid es)
    (ha : a ∈ es) (hb : b ∈ es) (lt : key a < key b) :
    (origins (merge es a b)).Perm (origins es) := by
  have uniqueKeys : (es.map key).Nodup := by
    change (es.map (fun e : Entry => e.2.2)).Nodup
    simpa [Keyed,state,List.map_map,Function.comp_def] using valid.1
  have unique := List.Nodup.of_map key uniqueKeys
  have survives : (kept es a b).Nodup := unique.sublist List.filter_sublist
  have laid : (a :: b :: kept es a b).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,survives⟩⟩
    · intro hits
      rcases List.mem_cons.mp hits with eq | live
      · exact (Nat.ne_of_lt lt) (congrArg key eq)
      · exact (mem_kept.mp live).2.1 rfl
    · intro hits
      exact (mem_kept.mp hits).2.2 rfl
  have rearranged : (a :: b :: kept es a b).Perm es := by
    apply (List.perm_ext_iff_of_nodup laid unique).mpr
    intro e
    simp only [List.mem_cons]
    refine ⟨fun h => h.elim (fun eq => eq.symm ▸ ha) (fun h =>
      h.elim (fun eq => eq.symm ▸ hb) (fun h => (mem_kept.mp h).1)),?_⟩
    intro he
    by_cases left : key e = key a
    · exact Or.inl (key_injective valid.1 he ha left)
    · by_cases right : key e = key b
      · exact Or.inr (Or.inl (key_injective valid.1 he hb right))
      · exact Or.inr (Or.inr (mem_kept.mpr ⟨he,left,right⟩))
  have relation := rearranged.flatMap_right (f := Prod.fst)
  simpa only [origins,merge,mergeHead,List.flatMap_cons,List.append_assoc] using relation

theorem origins_preserved {ts : State} {es : Layout} (h : From ts es) :
    (origins es).Perm ts := by
  induction h with
  | initial keyed =>
    clear keyed
    have seedOrigins : origins (seed ts) = ts := by
      induction ts with
      | nil => rfl
      | cons c rest ih => change c :: origins (seed rest) = c :: rest; rw [ih]
    rw [seedOrigins]
  | fusion step ha hb ordered ih =>
    exact (merge_origins (history_valid step) ha hb ordered).trans ih

theorem lift_offer {ts : State} {es : Layout} (h : From ts es) {p : Job} (offered : p ∈ Forecast.offers (state es)) :
    ∃ next, From ts next ∧ state next = replace (state es) p := by
  obtain ⟨first,eligible⟩ := List.mem_filter.mp offered
  obtain ⟨l,r⟩ := mem_proposals.mp first
  obtain ⟨a,ha,eqA⟩ := List.mem_map.mp l
  obtain ⟨b,hb,eqB⟩ := List.mem_map.mp r
  have ordered : p.1.2 < p.2.2 := by
    simp only [candidate,Bool.and_eq_true,decide_eq_true_eq] at eligible
    exact eligible.1
  have eq : (a.2,b.2) = p := Prod.ext eqA eqB
  have lt : key a < key b := by
    change (a.2,b.2).1.2 < (a.2,b.2).2.2
    rw [eq]
    exact ordered
  exact ⟨merge es a b,.fusion h ha hb lt,(merge_state es a b).trans (congrArg (replace (state es)) eq)⟩

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History
