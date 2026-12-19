import ResidualColourPaletteBoundaryGateWitnessDominanceClosure

/-! Compute the ordered compatible-neighbor obstructions once. Restricting
a demand alphabet preserves incidence between survivors; thereafter only
the live blockers of each comparison can change. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

abbrev Arrow := Lit × Lit
abbrev ArrowRank := Lit × Nat
abbrev Record := Arrow × Clause Nat
abbrev Book := List Record
abbrev Iteration := Closure.State × Book

def alphabet (rs : CNF Nat) : Clause Nat := rs.flatten.dedup

def cooccur (r : Clause Nat) : List Arrow := r.flatMap fun x => r.map fun y => (y,x)

def hits (rs : CNF Nat) (p : Arrow) : Bool :=
  rs.all fun r => !r.contains p.2 || r.contains p.1

def candidates (rs : CNF Nat) : List Arrow :=
  (rs.flatMap cooccur).dedup.filter (fun p => p.1 != p.2 && hits rs p)

def blocked (o : Oracle) (p : Arrow) (t : Lit) : Bool :=
  !conflict (o,p.2,t) && conflict (o,p.1,t)

def record (o : Oracle) (ls : Clause Nat) (p : Arrow) : Record :=
  (p,ls.filter (blocked o p))

def prepare (p : Oracle × CNF Nat) : Book :=
  let ls := alphabet p.2
  (candidates p.2).map (record p.1 ls)

def restrictRecord (live : Clause Nat) (e : Record) : Record :=
  (e.1,e.2.filter live.contains)

def restrict (live : Clause Nat) (cs : Book) : Book :=
  (cs.filter (fun e => live.contains e.1.1 && live.contains e.1.2)).map (restrictRecord live)

def ready (cs : Book) : List Arrow := (cs.filter (fun e => e.2.isEmpty)).map Prod.fst

def ranked (rs : CNF Nat) : List Row :=
  (alphabet rs).zipIdx.map fun v => ([v.1],v.2)

def label (v : Row) : Lit := v.1.headD (0,false)

def relation (ok : List Arrow) (u v : Row) : Bool :=
  (label u == label v) || ok.contains (label u,label v)

def selected (ok : List Arrow) (rs : CNF Nat) : Clause Nat :=
  (Roots.minimal (relation ok) (ranked rs)).map label

def project (cs : Book) (rs : CNF Nat) : CNF Nat :=
  let ls := selected (ready cs) rs
  rs.map (fun r => narrowRow (ls,r))

def Correct (o : Oracle) (rs : CNF Nat) (cs : Book) : Prop :=
  (∀ p bs, (p,bs) ∈ cs →
    p.1 ∈ alphabet rs ∧ p.2 ∈ alphabet rs ∧ p.1 ≠ p.2 ∧ hits rs p = true ∧
      (∀ t, t ∈ bs ↔ t ∈ alphabet rs ∧ blocked o p t = true)) ∧
  (∀ p, p.1 ∈ alphabet rs → p.2 ∈ alphabet rs → p.1 ≠ p.2 → hits rs p = true →
    ∃ bs, (p,bs) ∈ cs)

theorem alphabet_exact {r : CNF Nat} {l : Lit} : l ∈ alphabet r ↔ l ∈ r.flatten :=
  List.mem_dedup

theorem hits_exact {rs : CNF Nat} {p : Arrow} :
    hits rs p = true ↔ ∀ r ∈ rs,p.2 ∈ r → p.1 ∈ r := by
  simp only [hits,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro key r hr old
    rcases key r hr with misses | here
    · rw [List.contains_iff_mem.mpr old] at misses
      contradiction
    · exact List.contains_iff_mem.mp here
  · intro key r hr
    by_cases old : p.2 ∈ r
    · exact .inr (List.contains_iff_mem.mpr (key _ hr old))
    · exact .inl (Bool.eq_false_iff.mpr fun yes => old (List.contains_iff_mem.mp yes))

theorem cooccur_exact {r : Clause Nat} {p : Arrow} :
    p ∈ cooccur r ↔ p.1 ∈ r ∧ p.2 ∈ r := by
  constructor
  · intro hp
    obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
    exact ⟨hy,hx⟩
  · rintro ⟨hy,hx⟩
    exact List.mem_flatMap.mpr ⟨p.2,hx,List.mem_map.mpr ⟨p.1,hy,rfl⟩⟩

theorem candidates_exact {rs : CNF Nat} {p : Arrow} :
    p ∈ candidates rs ↔
      p.1 ∈ alphabet rs ∧ p.2 ∈ alphabet rs ∧ p.1 ≠ p.2 ∧ hits rs p = true := by
  simp only [candidates,List.mem_filter,List.mem_dedup,List.mem_flatMap,Bool.and_eq_true,
    bne_iff_ne]
  constructor
  · rintro ⟨⟨r,hr,match_⟩,apart,cover⟩
    obtain ⟨hy,hx⟩ := cooccur_exact.mp match_
    exact ⟨alphabet_exact.mpr (List.mem_flatten.mpr ⟨r,hr,hy⟩),
      alphabet_exact.mpr (List.mem_flatten.mpr ⟨r,hr,hx⟩),apart,cover⟩
  · rintro ⟨_,live,apart,cover⟩
    obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp (alphabet_exact.mp live)
    exact ⟨⟨r,hr,cooccur_exact.mpr ⟨hits_exact.mp cover _ hr hx,hx⟩⟩,apart,cover⟩

theorem prepare_correct (o : Oracle) (rs : CNF Nat) : Correct o rs (prepare (o,rs)) := by
  constructor
  · intro p bs member
    obtain ⟨q,hq,same⟩ := List.mem_map.mp member
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    obtain ⟨hy,hx,near,cover⟩ := candidates_exact.mp hq
    exact ⟨hy,hx,near,cover,fun _ => List.mem_filter⟩
  · intro p y x distinct cover
    exact ⟨_,List.mem_map_of_mem (candidates_exact.mpr ⟨y,x,distinct,cover⟩)⟩

private def narrow (live : Clause Nat) (rs : CNF Nat) : CNF Nat :=
  rs.map (fun r => narrowRow (live,r))

theorem alphabet_narrow {rs : CNF Nat} {live : Clause Nat} {t : Lit} :
    t ∈ alphabet (narrow live rs) ↔ t ∈ alphabet rs ∧ t ∈ live := by
  rw [alphabet_exact,alphabet_exact]
  constructor
  · intro found
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp found
    obtain ⟨old,had,rfl⟩ := List.mem_map.mp hr
    obtain ⟨here,kept⟩ := narrowRow_exact.mp used
    exact ⟨List.mem_flatten.mpr ⟨old,had,here⟩,kept⟩
  · rintro ⟨found,kept⟩
    obtain ⟨r,hr,here⟩ := List.mem_flatten.mp found
    exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hr,narrowRow_exact.mpr ⟨here,kept⟩⟩

theorem hits_narrow {rs : CNF Nat} {live : Clause Nat} {p : Arrow}
    (hy : p.1 ∈ live) (hx : p.2 ∈ live) :
    hits (narrow live rs) p = true ↔ hits rs p = true := by
  rw [hits_exact,hits_exact]
  constructor
  · intro new r hr old
    exact (narrowRow_exact.mp
      (new _ (List.mem_map_of_mem hr) (narrowRow_exact.mpr ⟨old,hx⟩))).1
  · intro old r hr present
    obtain ⟨prior,had,rfl⟩ := List.mem_map.mp hr
    exact narrowRow_exact.mpr ⟨old _ had (narrowRow_exact.mp present).1,hy⟩

private theorem restrict_exact {live : Clause Nat} {cs : Book} {p : Arrow} {bs : Clause Nat} :
    (p,bs) ∈ restrict live cs ↔
      p.1 ∈ live ∧ p.2 ∈ live ∧ ∃ prior, (p,prior) ∈ cs ∧ prior.filter live.contains = bs := by
  simp only [restrict,List.mem_map,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨q,prior⟩,⟨had,y,x⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨y,x,prior,had,rfl⟩
  · rintro ⟨y,x,prior,had,rfl⟩
    exact ⟨(p,prior),⟨had,y,x⟩,rfl⟩

theorem restrict_correct {o : Oracle} {rs : CNF Nat} {cs : Book}
    (valid : Correct o rs cs) (live : Clause Nat) :
    Correct o (narrow live rs) (restrict (alphabet (narrow live rs)) cs) := by
  constructor
  · intro p bs current
    obtain ⟨yy,xx,prior,had,rfl⟩ := restrict_exact.mp current
    obtain ⟨_,_,apart,cover,blockers⟩ := valid.1 _ _ had
    refine ⟨yy,xx,apart,(hits_narrow (alphabet_narrow.mp yy).2
      (alphabet_narrow.mp xx).2).mpr cover,?_⟩
    intro t
    rw [List.mem_filter,List.contains_iff_mem,blockers]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(alphabet_narrow.mp h.1).1,h.2⟩,h.1⟩⟩
  · intro p yy xx apart cover
    obtain ⟨stored,hy⟩ := alphabet_narrow.mp yy
    obtain ⟨present,hx⟩ := alphabet_narrow.mp xx
    obtain ⟨bs,had⟩ := valid.2 p stored present apart ((hits_narrow hy hx).mp cover)
    exact ⟨_,restrict_exact.mpr ⟨yy,xx,bs,had,rfl⟩⟩

theorem replaces_iff {o : Oracle} {rs : CNF Nat} {p : Arrow} :
    Replaces (Exchange.Quotient.census (o,rs)) p.1 p.2 ↔
      hits rs p = true ∧ ∀ t ∈ alphabet rs,blocked o p t = false := by
  rw [hits_exact]
  constructor
  · intro good
    refine ⟨good.1,fun t ht => ?_⟩
    cases hx : conflict (o,p.2,t) with
    | true => simp [blocked,hx]
    | false =>
      have hy : conflict (o,p.1,t) = false := good.2 t ht hx
      simpa [blocked,hx] using hy
  · rintro ⟨hit,clear⟩
    refine ⟨hit,fun t ht hx => ?_⟩
    change conflict (o,p.2,t) = false at hx
    change conflict (o,p.1,t) = false
    simpa [blocked,hx] using clear t ht

theorem ready_exact {o : Oracle} {rs : CNF Nat} {cs : Book}
    (valid : Correct o rs cs) {p : Arrow} :
    p ∈ ready cs ↔ p.1 ∈ alphabet rs ∧ p.2 ∈ alphabet rs ∧ p.1 ≠ p.2 ∧
      Replaces (Exchange.Quotient.census (o,rs)) p.1 p.2 := by
  constructor
  · intro available
    obtain ⟨⟨q,bs⟩,stored,rfl⟩ := List.mem_map.mp available
    obtain ⟨had,empty⟩ := List.mem_filter.mp stored
    have no : bs = [] := List.isEmpty_iff.mp empty
    obtain ⟨hy,hx,apart,hit,contents⟩ := valid.1 q bs had
    refine ⟨hy,hx,apart,replaces_iff.mpr ⟨hit,fun t ht => ?_⟩⟩
    apply Bool.eq_false_iff.mpr
    intro h
    have found := (contents t).mpr ⟨ht,h⟩
    simp [no] at found
  · rintro ⟨hy,hx,apart,replace⟩
    obtain ⟨hit,clear⟩ := replaces_iff.mp replace
    obtain ⟨bs,had⟩ := valid.2 p hy hx apart hit
    have empty : bs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t member
      obtain ⟨ht,clash⟩ := (valid.1 p bs had).2.2.2.2 t |>.mp member
      rw [clear _ ht] at clash
      contradiction
    exact List.mem_map.mpr ⟨(p,bs),List.mem_filter.mpr ⟨had,by simp [empty]⟩,rfl⟩

theorem ranked_exact {rs : CNF Nat} {v : Row} :
    v ∈ ranked rs ↔ ∃ p : ArrowRank, (alphabet rs)[p.2]? = some p.1 ∧ ([p.1],p.2) = v := by
  simp only [ranked,List.mem_map,List.mem_zipIdx_iff_getElem?]

private theorem edge_exact {o : Oracle} {rs : CNF Nat} {cs : Book}
    (valid : Correct o rs cs) {y x : Lit} (hy : y ∈ alphabet rs) (hx : x ∈ alphabet rs)
    (j i : Nat) :
    relation (ready cs) ([y],j) ([x],i) = dominates
      (profile (Exchange.Quotient.census (o,rs),y),j)
      (profile (Exchange.Quotient.census (o,rs),x),i) := by
  apply Bool.eq_iff_iff.mpr
  change ((y == x) || (ready cs).contains (y,x)) = true ↔ _ = true
  rw [dominates_exact,profile_exact,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem]
  by_cases same : y = x
  · subst y
    exact ⟨fun _ => ⟨fun _ _ h => h,fun _ _ h => h⟩,fun _ => .inl rfl⟩
  · exact ⟨fun arg => (ready_exact valid |>.mp (arg.resolve_left same)).2.2.2,
      fun good => .inr ((ready_exact valid).mpr ⟨hy,hx,same,good⟩)⟩

private theorem strict_exact {o : Oracle} {rs : CNF Nat} {cs : Book}
    (valid : Correct o rs cs) {y x : Lit} (hy : y ∈ alphabet rs) (hx : x ∈ alphabet rs)
    (j i : Nat) :
    Roots.strict (relation (ready cs)) ([y],j) ([x],i) =
    Roots.strict dominates (profile (Exchange.Quotient.census (o,rs),y),j)
      (profile (Exchange.Quotient.census (o,rs),x),i) := by
  unfold Roots.strict
  rw [edge_exact valid hy hx j i,edge_exact valid hx hy i j]

theorem selected_exact {o : Oracle} {rs : CNF Nat} {cs : Book}
    (valid : Correct o rs cs) {l : Lit} :
    l ∈ selected (ready cs) rs ↔ l ∈ kept (Exchange.Quotient.census (o,rs)) := by
  let q := Exchange.Quotient.census (o,rs)
  have lift {x : Lit} {i : Nat} (seen : (alphabet rs)[i]? = some x) :
      ([x],i) ∈ Roots.minimal (relation (ready cs)) (ranked rs) ↔
        (profile (q,x),i) ∈ roots q := by
    have base : (profile (q,x),i) ∈ bank q := bank_exact.mpr ⟨x,seen,rfl⟩
    have slot : ([x],i) ∈ ranked rs := ranked_exact.mpr ⟨(x,i),seen,rfl⟩
    have hx := List.mem_of_getElem? seen
    constructor
    · intro top
      apply Roots.minimal_exact.mpr
      refine ⟨base,fun u hu edge => ?_⟩
      obtain ⟨y,atY,keys⟩ := bank_exact.mp hu
      have same : (profile (q,y),u.2) = u := Prod.ext keys rfl
      have rankedY : ([y],u.2) ∈ ranked rs := ranked_exact.mpr ⟨(y,u.2),atY,rfl⟩
      exact (Roots.minimal_exact.mp top).2 _ rankedY
        ((strict_exact valid (List.mem_of_getElem? atY) hx u.2 i).trans
          (by
            change Roots.strict dominates (profile (q,y),u.2) (profile (q,x),i) = true
            rw [same]
            exact edge))
    · intro top
      apply Roots.minimal_exact.mpr
      refine ⟨slot,fun u hu edge => ?_⟩
      obtain ⟨⟨y,j⟩,atY,rfl⟩ := ranked_exact.mp hu
      have inBank : (profile (q,y),j) ∈ bank q := bank_exact.mpr ⟨y,atY,rfl⟩
      exact (Roots.minimal_exact.mp top).2 _ inBank
        ((strict_exact valid (List.mem_of_getElem? atY) hx j i).symm.trans edge)
  constructor
  · intro found
    obtain ⟨v,hv,read⟩ := List.mem_map.mp found
    obtain ⟨⟨x,i⟩,seen,rfl⟩ := ranked_exact.mp (Roots.minimal_subset _ _ hv)
    change x = l at read
    subst l
    exact kept_exact.mpr ⟨_,(lift seen).mp hv,seen⟩
  · intro found
    obtain ⟨v,hv,seen⟩ := kept_exact.mp found
    obtain ⟨x,atX,keys⟩ := bank_exact.mp (Roots.minimal_subset _ _ hv)
    have eq := Option.some.inj (atX.symm.trans seen)
    subst x
    have same : (profile (q,l),v.2) = v := Prod.ext keys rfl
    exact List.mem_map.mpr ⟨([l],v.2),(lift seen).mpr (by rw [same]; exact hv),rfl⟩

theorem project_eq {o : Oracle} {rs : CNF Nat} {cs : Book} (valid : Correct o rs cs) :
    project cs rs = Closure.step o rs := by
  unfold project Closure.step Dominance.project
  apply List.map_inj_left.mpr
  intro r _
  unfold narrowRow
  congr 1
  apply List.filter_congr
  intro l _
  apply Bool.eq_iff_iff.mpr
  simpa only [List.contains_iff_mem] using (selected_exact valid (l := l))

def start (mode : Bool) (q : Oracle × CNF Nat) : Iteration :=
  (Closure.initial mode q.2,prepare q)

def tick (mode : Bool) (s : Iteration) : Iteration :=
  if s.1.2 then s else
    let next := project s.2 s.1.1
    ((next,(next == s.1.1) || (mode && Closure.shortTest next)),
      restrict (alphabet next) s.2)

theorem tick_correct {o : Oracle} {s : Iteration} (valid : Correct o s.1.1 s.2) (mode : Bool) :
    Correct o (tick mode s).1.1 (tick mode s).2 ∧ (tick mode s).1 = Closure.tick (o,mode) s.1 := by
  by_cases finished : s.1.2 = true
  · simpa [tick,Closure.tick,finished] using valid
  · have miss : s.1.2 = false := Bool.eq_false_iff.mpr finished
    simp only [tick,Closure.tick,miss,Bool.false_eq_true,↓reduceIte]
    exact ⟨restrict_correct valid _,by rw [project_eq valid]⟩

theorem iteration_correct (mode : Bool) (q : Oracle × CNF Nat) (i : Nat) :
    let s := (tick mode)^[i] (start mode q)
    Correct q.1 s.1.1 s.2 ∧ s.1 = (Closure.tick (q.1,mode))^[i] (Closure.initial mode q.2) := by
  induction i with
  | zero => exact ⟨prepare_correct q.1 q.2,rfl⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    obtain ⟨valid,match_⟩ := tick_correct ih.1 mode
    exact ⟨valid,match_.trans (congrArg (Closure.tick (q.1,mode)) ih.2)⟩

def execute (mode : Bool) (q : Oracle × CNF Nat) : CNF Nat :=
  if (Closure.initial mode q.2).2 then q.2 else
    ((tick mode)^[Closure.alphabetCount q.2+1] (start mode q)).1.1

theorem execute_eq (mode : Bool) (q : Oracle × CNF Nat) : execute mode q = Closure.execute mode q := by
  unfold execute Closure.execute
  by_cases done : (Closure.initial mode q.2).2 = true
  · simp only [done,ite_true]
    have same : Closure.tick (q.1,mode) (Closure.initial mode q.2) = Closure.initial mode q.2 := by
      simp [Closure.tick,done]
    rw [Function.iterate_fixed same]
    rfl
  · simp only [done]
    exact congrArg Prod.fst (iteration_correct mode q _).2

theorem execute_exact {b rs : CNF Nat} (thin : Binary b) (mode : Bool) :
    (b ++ execute mode (build b,rs)).Satisfiable ↔ (b ++ rs).Satisfiable := by
  rw [execute_eq]
  exact Closure.execute_exact thin mode

theorem cooccur_length (r : Clause Nat) : (cooccur r).length = r.length*r.length := by
  simp [cooccur,List.length_flatMap,List.map_const',List.sum_replicate]

theorem candidate_count {rs : CNF Nat} (width : ∀ r ∈ rs,r.length ≤ 3) :
    (candidates rs).length ≤ 9*rs.length := by
  have sub : (candidates rs).Sublist (rs.flatMap cooccur) :=
    List.filter_sublist.trans (List.dedup_sublist _)
  refine sub.length_le.trans ?_
  clear sub
  simpa [List.length_flatMap] using
    (show (rs.map fun r => (cooccur r).length).sum ≤ 9*rs.length from by
      induction rs with
      | nil => simp
      | cons r tail ih =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
        have small : r.length ≤ 3 := width r List.mem_cons_self
        have square : r.length*r.length ≤ 3*3 := Nat.mul_le_mul small small
        have rest : (tail.map fun s => (cooccur s).length).sum ≤ 9*tail.length :=
          ih (fun s known => width s (List.mem_cons_of_mem _ known))
        rw [cooccur_length,Nat.add_comm (9*tail.length)]
        exact Nat.add_le_add square rest)

def stored (cs : Book) : Nat := (cs.map fun e => e.2.length).sum

theorem prepare_storage (o : Oracle) (rs : CNF Nat) :
    stored (prepare (o,rs)) ≤ (candidates rs).length*(alphabet rs).length := by
  let ls := alphabet rs
  have bound (ps : List Arrow) : stored (ps.map (record o ls)) ≤ ps.length*ls.length := by
    induction ps with
    | nil => simp [stored]
    | cons p ps ih =>
      simp only [stored,List.map_cons,List.sum_cons] at ih ⊢
      have first : ((ls.filter (blocked o p))).length ≤ ls.length := List.length_filter_le _ _
      change (ls.filter (blocked o p)).length + _ ≤ _
      rw [List.length_cons,Nat.succ_mul]
      omega
  exact bound _

theorem width_three_storage (o : Oracle) {rs : CNF Nat} (width : ∀ r ∈ rs,r.length ≤ 3) :
    stored (prepare (o,rs)) ≤ (9*rs.length)*(alphabet rs).length :=
  (prepare_storage o rs).trans (Nat.mul_le_mul_right _ (candidate_count width))

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers
