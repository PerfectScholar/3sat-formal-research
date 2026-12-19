import ResidualPhaseUnaryPair

/-! Recover the shared co-occurrence components of the restricted pair phases. -/
namespace CanonicalResidual.PhaseProfiles.ComponentPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input)
open TwoTerminal (Names Closed grow flood)

def unionRows (p : Input) : CNF Nat := (JointPivot.pool p).flatten

theorem row_in_union {p : Input} {f : CNF Nat} (hf : f ∈ JointPivot.pool p)
    {r : Clause Nat} (hr : r ∈ f) : r ∈ unionRows p :=
  List.mem_flatten.mpr ⟨f,hf,hr⟩

theorem avoids {p : Input} {v : Nat} (hv : v ∈ (unionRows p).distinctVars) :
    v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  obtain ⟨f,hf,inside⟩ := List.mem_flatten.mp hr
  exact (JointPivot.pool_literals p hf (List.mem_flatten.mpr ⟨r,inside,lit⟩)).2

def normalize (g : CNF Nat) (b : Names) : Names :=
  g.distinctVars.filter b.contains

def offer (k : Nat) (p : Input) (v : Nat) : Names :=
  normalize (unionRows p) (flood k (unionRows p) p.2 v)

def blocks (k : Nat) (p : Input) : List Names :=
  [] :: ((unionRows p).distinctVars.map (offer k p)).dedup

def stable (p : Input) (b : Names) : Bool :=
  (grow (unionRows p) p.2 b).all b.contains

def ready (k : Nat) (p : Input) : Bool :=
  (blocks k p).all fun b => decide (b.length ≤ k) && stable p b

def Bounded (k : Nat) (p : Input) : Prop :=
  ∀ v ∈ (unionRows p).distinctVars, ∃ b : Names,
    v ∈ b ∧ b ⊆ (unionRows p).distinctVars ∧ b.length ≤ k ∧ Closed (unionRows p) p.2 b

private theorem normalize_mem {g : CNF Nat} {b : Names} (sub : b ⊆ g.distinctVars) {v : Nat} :
    v ∈ normalize g b ↔ v ∈ b :=
  ⟨fun h => List.contains_iff_mem.mp (List.mem_filter.mp h).2,
    fun h => List.mem_filter.mpr ⟨sub h,List.contains_iff_mem.mpr h⟩⟩

private theorem normalize_congr {g : CNF Nat} {b c : Names}
    (equiv : ∀ v, v ∈ b ↔ v ∈ c) : normalize g b = normalize g c := by
  apply List.filter_congr
  intro v _
  exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans ((equiv v).trans List.contains_iff_mem.symm))

private theorem closed_congr {p : Input} {b c : Names} (same : ∀ v, v ∈ b ↔ v ∈ c)
    (closed : Closed (unionRows p) p.2 b) : Closed (unionRows p) p.2 c := by
  intro r hr l hl
  obtain ⟨source,w,hit,inC⟩ := TwoTerminal.mem_local.mp hr
  have inB : r ∈ TwoTerminal.localRows (unionRows p) b :=
    TwoTerminal.mem_local.mpr ⟨source,w,hit,(same _).mpr inC⟩
  exact (closed r inB l hl).imp (same _).mp id

private theorem offer_mem {k : Nat} {p : Input} {v x : Nat}
    (hv : v ∈ (unionRows p).distinctVars) :
    x ∈ offer k p v ↔ x ∈ flood k (unionRows p) p.2 v :=
  normalize_mem (TwoTerminal.flood_spec (k := k) hv (avoids hv)).2.1

theorem block_cases {k : Nat} {p : Input} {b : Names} (hb : b ∈ blocks k p) :
    b = [] ∨ ∃ v ∈ (unionRows p).distinctVars, offer k p v = b := by
  rcases List.mem_cons.mp hb with rfl | rest
  · exact .inl rfl
  · exact .inr (List.mem_map.mp (List.mem_dedup.mp rest))

theorem block_nodup {k : Nat} {p : Input} {b : Names} (hb : b ∈ blocks k p) : b.Nodup := by
  rcases block_cases hb with rfl | ⟨v,hv,rfl⟩
  · simp
  · exact (CNF.nodup_distinctVars _).filter _

theorem block_active {k : Nat} {p : Input} {b : Names} (hb : b ∈ blocks k p) :
    b ⊆ (unionRows p).distinctVars := by
  rcases block_cases hb with rfl | ⟨v,hv,rfl⟩
  · exact List.nil_subset _
  · exact fun _ hx => (List.mem_filter.mp hx).1

theorem block_cover {k : Nat} {p : Input} {v : Nat} (hv : v ∈ (unionRows p).distinctVars) :
    ∃ b ∈ blocks k p, v ∈ b :=
  ⟨offer k p v,List.mem_cons_of_mem _ (List.mem_dedup.mpr (List.mem_map_of_mem hv)),
    (offer_mem hv).mpr (TwoTerminal.flood_spec (k := k) hv (avoids hv)).1⟩

private theorem block_condition {k : Nat} {p : Input} (yes : ready k p = true)
    {b : Names} (hb : b ∈ blocks k p) : b.length ≤ k ∧ Closed (unionRows p) p.2 b := by
  have tests := List.all_eq_true.mp yes b hb
  simp only [Bool.and_eq_true,decide_eq_true_eq,stable,List.all_eq_true,List.contains_iff_mem] at tests
  exact ⟨tests.1,TwoTerminal.closed_of_grow_subset tests.2⟩

theorem block_small {k : Nat} {p : Input} (yes : ready k p = true) {b : Names} (hb : b ∈ blocks k p) :
    b.length ≤ k := (block_condition yes hb).1

theorem block_closed {k : Nat} {p : Input} (yes : ready k p = true) {b : Names} (hb : b ∈ blocks k p) :
    Closed (unionRows p) p.2 b := (block_condition yes hb).2

private theorem closed_empty (p : Input) : Closed (unionRows p) p.2 [] := by
  intro r h _ _
  obtain ⟨_,_,_,never⟩ := TwoTerminal.mem_local.mp h
  exact (List.not_mem_nil never).elim

private theorem offer_small_closed {k : Nat} {p : Input} (good : Bounded k p)
    {v : Nat} (hv : v ∈ (unionRows p).distinctVars) :
    (offer k p v).length ≤ k ∧ Closed (unionRows p) p.2 (offer k p v) := by
  obtain ⟨b,start,_,size,closed⟩ := good v hv
  have within := TwoTerminal.flood_least (k := k) closed start
  have stays := (TwoTerminal.flood_spec (k := k) hv (avoids hv)).2.1
  have closedFlood := TwoTerminal.grow_enough closed k [v]
    (by simpa using start) (by simpa using hv)
    (by have cap := (List.toFinset_card_le b).trans size; omega)
  have included : (offer k p v).toFinset ⊆ b.toFinset := fun x hx =>
    List.mem_toFinset.mpr (within ((offer_mem hv).mp (List.mem_toFinset.mp hx)))
  have count := (Finset.card_le_card included).trans (List.toFinset_card_le b)
  have unique : (offer k p v).Nodup := (CNF.nodup_distinctVars _).filter _
  rw [List.toFinset_card_of_nodup unique] at count
  exact ⟨count.trans size,closed_congr (fun _ => (normalize_mem stays).symm) closedFlood⟩

theorem ready_iff (k : Nat) (p : Input) : ready k p = true ↔ Bounded k p := by
  constructor
  · intro yes v hv
    obtain ⟨b,hb,here⟩ := block_cover (k := k) hv
    exact ⟨b,here,block_active hb,block_small yes hb,block_closed yes hb⟩
  · intro good
    apply List.all_eq_true.mpr
    intro b hb
    have facts : b.length ≤ k ∧ Closed (unionRows p) p.2 b := by
      rcases block_cases hb with rfl | ⟨v,hv,rfl⟩
      · exact ⟨Nat.zero_le _,closed_empty p⟩
      · exact offer_small_closed good hv
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true facts.1,List.all_eq_true.mpr ?_⟩
    exact fun x hx => List.contains_iff_mem.mpr (TwoTerminal.grow_inside facts.2 (fun _ h => h) hx)

private theorem no_entry {p : Input} {b : Names} (closed : Closed (unionRows p) p.2 b)
    (v fuel : Nat) {x : Nat}
    (hit : x ∈ flood fuel (unionRows p) p.2 v) (other : x ∈ b) : v ∈ b := by
  induction fuel generalizing x with
  | zero =>
    have eq : x = v := List.mem_singleton.mp hit
    exact eq ▸ other
  | succ fuel ih =>
    have next : x ∈ grow (unionRows p) p.2 (flood fuel (unionRows p) p.2 v) := by
      simpa only [flood,Function.iterate_succ_apply'] using hit
    rcases (TwoTerminal.mem_grow.mp next).2 with before | ⟨_,near⟩
    · exact ih before other
    · obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
      obtain ⟨raw,w,hW,seen⟩ := TwoTerminal.mem_local.mp hr
      have on : r ∈ TwoTerminal.localRows (unionRows p) b :=
        TwoTerminal.mem_local.mpr ⟨raw,(x,s),lit,other⟩
      have active : w.1 ∈ (unionRows p).distinctVars :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,raw,w.2,hW⟩)
      have off := avoids active
      exact ih seen ((closed r on w hW).resolve_right (fun ends => ends.elim off.1 off.2))

theorem blocks_eq_of_hit {k : Nat} {p : Input} (yes : ready k p = true) {b c : Names}
    (hb : b ∈ blocks k p) (hc : c ∈ blocks k p) {x : Nat} (inB : x ∈ b) (inC : x ∈ c) : b = c := by
  rcases block_cases hb with rfl | ⟨v,hv,rfl⟩
  · exact (List.not_mem_nil inB).elim
  rcases block_cases hc with rfl | ⟨u,hu,rfl⟩
  · exact (List.not_mem_nil inC).elim
  have closedB := block_closed yes hb
  have closedC := block_closed yes hc
  have crossB := no_entry closedB u k ((offer_mem hu).mp inC) inB
  have crossC := no_entry closedC v k ((offer_mem hv).mp inB) inC
  apply normalize_congr
  intro y
  exact ⟨fun h => (offer_mem hu).mp (TwoTerminal.flood_least closedC crossC h),
    fun h => (offer_mem hv).mp (TwoTerminal.flood_least closedB crossB h)⟩

theorem blocks_nodup (k : Nat) (p : Input) : (blocks k p).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_dedup _⟩
  intro gone
  obtain ⟨v,hv,empty⟩ := List.mem_map.mp (List.mem_dedup.mp gone)
  have seed := (offer_mem hv).mpr (TwoTerminal.flood_spec (k := k) hv (avoids hv)).1
  exact List.not_mem_nil (empty ▸ seed)

private abbrev encInput := PairProjection.encInput
private abbrev encEnds := encPair encNat encNat
private abbrev encNames := encList encNat
private abbrev encBlocks := encList encNames
private abbrev encPool := encList encCNF

theorem unionRows_poly : ComputableInPolyTime unionRows encInput encCNF := by
  have flat : ComputableInPolyTime (fun fs : List (CNF Nat) => fs.flatten)
      encPool (encList BatchBinary.encRow) := by
    simpa only [List.flatMap_id'] using
      (flatMapWithInput (f := fun (_ : List (CNF Nat)) f => f) id' (snd encPool encCNF))
  have combined := flat.comp JointPivot.pool_poly
  exact combined.of_enc_eq (fun _ => rfl)

private theorem normalize_poly : ComputableInPolyTime (fun p : CNF Nat × Names => normalize p.1 p.2)
    (encPair encCNF encNames) encNames := by
  let enc := encPair encCNF encNames
  exact filterWithInput (test := fun (p : CNF Nat × Names) v => p.2.contains v)
    ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encNames))
    (contains (fst enc encNat).snd' (snd enc encNat))

set_option maxHeartbeats 800000 in
theorem blocks_poly (k : Nat) : ComputableInPolyTime (blocks k) encInput encBlocks := by
  let ctx := fst encInput encNat
  let base := unionRows_poly.comp ctx
  have growSeed := TwoTerminal.flood_poly k |>.comp
    (base.prod (ctx.snd'.prod (snd encInput encNat)))
  have get := normalize_poly.comp (base.prod growSeed)
  have allOffers := mapWithInput (f := fun p v => offer k p v)
    ((CNF.computableInPolyTime_distinctVars encNat).comp unionRows_poly) get
  exact cons' (const []) ((AutarkyProfile.dedup_poly encNames).comp allOffers)

set_option maxHeartbeats 900000 in
theorem ready_poly (k : Nat) : ComputableInPolyTime (ready k) encInput encBool := by
  let ctx := fst encInput encNames
  let b := snd encInput encNames
  let q := encPair encInput encNames
  have grown := TwoTerminal.grow_poly.comp ((unionRows_poly.comp ctx).prod (ctx.snd'.prod b))
  have fixed : ComputableInPolyTime (fun p : Input × Names => stable p.1 p.2) q encBool :=
    allWithInput (test := fun (p : Input × Names) v => p.2.contains v) grown
      (contains (fst q encNat).snd' (snd q encNat))
  have size := unary_le' ((length_list encNat).comp b) (const k)
  exact allWithInput (test := fun p b => decide (b.length ≤ k) && stable p b)
    (blocks_poly k) (bool_and' size fixed)

end CanonicalResidual.PhaseProfiles.ComponentPair

#print axioms CanonicalResidual.PhaseProfiles.ComponentPair.ready_iff
#print axioms CanonicalResidual.PhaseProfiles.ComponentPair.blocks_eq_of_hit
#print axioms CanonicalResidual.PhaseProfiles.ComponentPair.ready_poly
