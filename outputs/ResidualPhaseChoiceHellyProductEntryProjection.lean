import ResidualPhaseChoiceHellyProductEntry

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.Entry

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice Domain State offer options allowed others support joint)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact)

def liftVal (w : Lit) : Lit := (key (0,w),true)

def liftTriple (t : Triple) : Triple := (liftOffer t.1,liftOffer t.2.1,liftOffer t.2.2)

def liftWitnesses (z : Witnesses) : Witnesses := (liftVal z.1,liftVal z.2.1,liftVal z.2.2)

def initialData (f : CNF Nat) : Data :=
  let s := initial f
  let r := liftDomain (pivot f)
  let after := ChoiceHelly.project s r
  ((s.2,r),after.2,options after.1)

def initialQuery (f : CNF Nat) : Data :=
  narrow (trim (initialData f)) (liftTriple anchors) (liftWitnesses privateTriple)

set_option maxHeartbeats 4600000
set_option maxRecDepth 13000
attribute [local irreducible] initial

theorem lift_value_injective : Function.Injective liftVal := fun _ _ eq =>
  congrArg Prod.snd (key_injective (congrArg Prod.fst eq))

private theorem filter_lift {α β : Type} {xs : List α} {lift : α → β} {p : α → Bool} {q : β → Bool}
    (agree : ∀ x ∈ xs, q (lift x) = p x) : (xs.map lift).filter q = (xs.filter p).map lift := by
  rw [List.filter_map]
  exact congrArg (List.map lift) (List.filter_congr (p := q ∘ lift) agree)

theorem any_agree {α : Type} {xs : List α} {p q : α → Bool} (agree : ∀ x ∈ xs, p x = q x) :
    xs.any p = xs.any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x,hx,h⟩ => ⟨x,hx,(agree x hx).symm.trans h⟩,fun ⟨x,hx,h⟩ => ⟨x,hx,(agree x hx).trans h⟩⟩

theorem all_agree {α : Type} {xs : List α} {p q : α → Bool} (agree : ∀ x ∈ xs, p x = q x) :
    xs.all p = xs.all q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h x hx => (agree x hx).symm.trans (h x hx),fun h x hx => (agree x hx).trans (h x hx)⟩

private theorem old_link {f : CNF Nat} {pool : List Choice} {a b : Choice} :
    (a,b) ∈ links f pool ↔ a ∈ pool ∧ b ∈ pool ∧ admitsEdge f (a,b) = true := by
  constructor
  · intro seen
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp seen
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp rest
    cases eq
    exact ⟨hx,(List.mem_filter.mp hy).1,(List.mem_filter.mp hy).2⟩
  · rintro ⟨ha,hb,pass⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,pass⟩)⟩

private theorem same_allowed {f : CNF Nat} {a b : Choice} (ha : a ∈ options (rows f)) (hb : b ∈ options (rows f))
    (apart : a.1 ≠ b.1) : allowed (initial f).2 (liftOffer a) (liftOffer b) = allowed (state f).2 a b := by
  have symmetry : admitsEdge f (a,b) = admitsEdge f (b,a) := by
    have eq : (!admitsEdge f (a,b)) = (!admitsEdge f (b,a)) := by
      simpa only [rejects,bne_iff_ne.mpr apart,bne_iff_ne.mpr (Ne.symm apart),Bool.true_and] using rejects_symm f a b
    simpa only [Bool.not_not] using congrArg Bool.not eq
  apply Bool.eq_iff_iff.mpr
  rw [allowed_initial ha hb]
  change rejects f a b = false ↔ allowed (links f (options (rows f))) a b = true
  simp [rejects,bne_iff_ne.mpr apart,allowed,old_link,ha,hb,← symmetry]

private theorem rest_in {f : CNF Nat} {d : Domain} (hd : d ∈ others (rows f) (pivot f)) : d ∈ rows f :=
  (List.mem_filter.mp hd).1

private theorem rest_nonpivot {f : CNF Nat} {a : Choice} (ha : a ∈ options (others (rows f) (pivot f))) : a.1 ≠ 0 := by
  obtain ⟨d,hd,live⟩ := List.mem_flatMap.mp ha
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp live
  exact bne_iff_ne.mp (List.mem_filter.mp hd).2

private theorem rest_offer {f : CNF Nat} {a : Choice} (ha : a ∈ options (others (rows f) (pivot f))) :
    a ∈ options (rows f) := by
  obtain ⟨d,hd,seen⟩ := List.mem_flatMap.mp ha
  exact List.mem_flatMap.mpr ⟨d,rest_in hd,seen⟩

private theorem pivot_offer {f : CNF Nat} {w : Lit} (hw : w ∈ (pivot f).1) : offer (pivot f) w ∈ options (rows f) :=
  ChoicePair.offer_mem List.mem_cons_self hw

private theorem same_support {f : CNF Nat} {w : Lit} (hw : w ∈ (pivot f).1)
    {a : Choice} (ha : a ∈ options (others (rows f) (pivot f))) :
    supports (initialData f).1 (liftVal w) (liftOffer a) = supports (data f).1 w a :=
  same_allowed (pivot_offer hw) (rest_offer ha) (Ne.symm (rest_nonpivot ha))

private theorem restrict_lift {f : CNF Nat} {d : Domain} (hd : d ∈ others (rows f) (pivot f)) :
    ChoicePair.restrict (initial f).2 (liftDomain (pivot f)) (liftDomain d) =
      liftDomain (ChoicePair.restrict (state f).2 (pivot f) d) := by
  refine Prod.ext ?_ ?_
  swap
  · rfl
  apply filter_lift
  intro l hl
  have ha := ChoicePair.offer_mem hd hl
  change support (initial f).2 (liftDomain (pivot f)) (liftOffer (offer d l)) =
    support (state f).2 (pivot f) (offer d l)
  simp only [support,liftDomain,List.any_map]
  exact any_agree (fun w hw => same_support hw ha)

private theorem rest_lift (f : CNF Nat) : others (initial f).1 (liftDomain (pivot f)) =
    (others (rows f) (pivot f)).map liftDomain := by
  rw [initial_rows]
  exact filter_lift (fun _ _ => rfl)

theorem projected_rows_lift (f : CNF Nat) : (ChoiceHelly.project (initial f) (liftDomain (pivot f))).1 =
    ((ChoiceHelly.project (state f) (pivot f)).1).map liftDomain := by
  simp only [ChoiceHelly.project,rest_lift,List.map_map]
  exact List.map_congr_left (fun d hd => restrict_lift hd)

private theorem projected_is_rest {f : CNF Nat} {a : Choice} (ha : a ∈ (data f).2.2) :
    a ∈ options (others (rows f) (pivot f)) :=
  (Local.projected_option.mp ha).1

private theorem same_joint {f : CNF Nat} {a b : Choice} (ha : a ∈ options (others (rows f) (pivot f)))
    (hb : b ∈ options (others (rows f) (pivot f))) :
    joint (initial f).2 (liftDomain (pivot f)) (liftOffer a) (liftOffer b) = joint (state f).2 (pivot f) a b := by
  simp only [joint,liftDomain,List.any_map]
  apply any_agree
  intro w hw
  change (supports (initialData f).1 (liftVal w) (liftOffer a) && supports (initialData f).1 (liftVal w) (liftOffer b)) =
    (supports (data f).1 w a && supports (data f).1 w b)
  rw [same_support hw ha,same_support hw hb]

private theorem projected_allowed_lift {f : CNF Nat} {a b : Choice}
    (ha : a ∈ (data f).2.2) (hb : b ∈ (data f).2.2) (apart : a.1 ≠ b.1) :
    allowed (initialData f).2.1 (liftOffer a) (liftOffer b) = allowed (data f).2.1 a b := by
  have ax := projected_is_rest ha
  have bx := projected_is_rest hb
  apply Bool.eq_iff_iff.mpr
  change allowed (constrain (initial f).2 (liftDomain (pivot f))) (liftOffer a) (liftOffer b) = true ↔
    allowed (constrain (state f).2 (pivot f)) a b = true
  rw [allowed_constrain,allowed_constrain,same_allowed (rest_offer ax) (rest_offer bx) apart,same_joint ax bx]

theorem projected_coherent_lift {f : CNF Nat} {a b : Choice} (ha : a ∈ (data f).2.2) (hb : b ∈ (data f).2.2) :
    coherent (initialData f).2.1 (liftOffer a) (liftOffer b) = coherent (data f).2.1 a b := by
  by_cases same : a.1 = b.1
  · have codes : ((liftOffer a).2 == (liftOffer b).2) = (a.2 == b.2) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun eq => congrArg Prod.snd (lift_offer_injective (Prod.ext same eq)),
        fun e => congrArg Prod.snd (congrArg liftOffer (Prod.ext same e))⟩
    have test : ((liftOffer a).1 == (liftOffer b).1) = true := beq_iff_eq.mpr same
    simp only [coherent,test,beq_iff_eq.mpr same,ite_true,codes]
  · have test : ((liftOffer a).1 == (liftOffer b).1) = false := beq_eq_false_iff_ne.mpr same
    simp only [coherent,test,beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,ite_false]
    exact projected_allowed_lift ha hb same

/-- The four observations used by the local extension test survive an
injective relabeling of its choices and candidate witnesses. -/
structure Match (src dst : Data) : Prop where
  menu : dst.1.2.1 = src.1.2.1.map liftVal
  pool : dst.2.2 = src.2.2.map liftOffer
  together : ∀ a ∈ src.2.2, ∀ b ∈ src.2.2,
    coherent dst.2.1 (liftOffer a) (liftOffer b) = coherent src.2.1 a b
  permits : ∀ w ∈ src.1.2.1, ∀ a ∈ src.2.2,
    supports dst.1 (liftVal w) (liftOffer a) = supports src.1 w a

theorem initial_matches (f : CNF Nat) : Match (data f) (initialData f) := by
  refine ⟨rfl,?_,fun _ ha _ hb => projected_coherent_lift ha hb,
    fun _ hw _ ha => same_support hw (projected_is_rest ha)⟩
  change options (ChoiceHelly.project (initial f) (liftDomain (pivot f))).1 =
    (options (ChoiceHelly.project (state f) (pivot f)).1).map liftOffer
  rw [projected_rows_lift,options_lift]

theorem Match.trim {src dst : Data} (h : Match src dst) : Match (trim src) (trim dst) := by
  have same (a : Choice) (ha : a ∈ src.2.2) : constraining dst (liftOffer a) = constraining src a := by
    simp only [constraining,h.menu,List.any_map]
    exact any_agree (fun w hw => congrArg Bool.not (h.permits w hw a ha))
  refine ⟨h.menu,?_,?_,?_⟩
  · change dst.2.2.filter (constraining dst) = (src.2.2.filter (constraining src)).map liftOffer
    rw [h.pool]
    exact filter_lift same
  · intro a ha b hb
    exact h.together a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
  · intro w hw a ha
    exact h.permits w hw a (List.mem_filter.mp ha).1

theorem Match.narrow {src dst : Data} (h : Match src dst) {t : Triple} {z : Witnesses}
    (ta : t.1 ∈ src.2.2) (tb : t.2.1 ∈ src.2.2) (tc : t.2.2 ∈ src.2.2)
    (za : z.1 ∈ src.1.2.1) (zb : z.2.1 ∈ src.1.2.1) (zc : z.2.2 ∈ src.1.2.1) :
    Match (narrow src t z) (narrow dst (liftTriple t) (liftWitnesses z)) := by
  refine ⟨?_,?_,?_,?_⟩
  · change dst.1.2.1.filter (fun w => fitsTriple dst.1 w (liftTriple t)) = _
    rw [h.menu]
    apply filter_lift
    intro w hw
    simp only [fitsTriple,liftTriple,h.permits w hw _ ta,h.permits w hw _ tb,h.permits w hw _ tc]
  · change dst.2.2.filter (keepTail dst (liftTriple t) (liftWitnesses z)) = _
    rw [h.pool]
    apply filter_lift
    intro a ha
    simp only [keepTail,Anchored.around,meets,liftTriple,liftWitnesses,h.together _ ta a ha,
      h.together _ tb a ha,h.together _ tc a ha,h.permits _ za a ha,h.permits _ zb a ha,h.permits _ zc a ha]
  · intro a ha b hb
    exact h.together a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
  · intro w hw a ha
    exact h.permits w (List.mem_filter.mp hw).1 a (List.mem_filter.mp ha).1

theorem query_matches (f : CNF Nat) : Match (localQuery f) (initialQuery f) := by
  obtain ⟨a,b,c⟩ := anchors_in_trim f
  apply (initial_matches f).trim.narrow a b c
  all_goals simp [trim,data,pivot,privateVals,privateTriple]

theorem initial_event (f : CNF Nat) :
    let d := trim (initialData f)
    let t := liftTriple anchors
    t.1 ∈ d.2.2 ∧ t.2.1 ∈ d.2.2 ∧ t.2.2 ∈ d.2.2 ∧
      Anchored.linked d.2.1 t = true ∧ privateWitnesses d.1 t (liftWitnesses privateTriple) = true := by
  have h := (initial_matches f).trim
  obtain ⟨a,b,c⟩ := anchors_in_trim f
  have order {x y : Choice} (hx : x ∈ (trim (data f)).2.2) (hy : y ∈ (trim (data f)).2.2) :
      Anchored.distinctLink (trim (initialData f)).2.1 (liftOffer x) (liftOffer y) =
        Anchored.distinctLink (trim (data f)).2.1 x y := by
    by_cases eq : x.1 = y.1
    · simp [Anchored.distinctLink,liftOffer,eq]
    · have same := h.together x hx y hy
      simpa [Anchored.distinctLink,coherent,liftOffer,eq,bne_iff_ne.mpr eq] using same
  have ha : privateTriple.1 ∈ (trim (data f)).1.2.1 := by simp [trim,data,pivot,privateVals,privateTriple]
  have hb : privateTriple.2.1 ∈ (trim (data f)).1.2.1 := by simp [trim,data,pivot,privateVals,privateTriple]
  have hc : privateTriple.2.2 ∈ (trim (data f)).1.2.1 := by simp [trim,data,pivot,privateVals,privateTriple]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h.pool]; exact List.mem_map_of_mem a
  · rw [h.pool]; exact List.mem_map_of_mem b
  · rw [h.pool]; exact List.mem_map_of_mem c
  · simpa only [Anchored.linked,liftTriple,order a b,order a c,order b c] using anchors_linked f
  · simpa only [privateWitnesses,excludes,liftTriple,liftWitnesses,h.permits _ ha _ a,h.permits _ ha _ b,
      h.permits _ ha _ c,h.permits _ hb _ a,h.permits _ hb _ b,h.permits _ hb _ c,
      h.permits _ hc _ a,h.permits _ hc _ b,h.permits _ hc _ c] using anchors_private f

theorem Match.all_coherent {src dst : Data} (h : Match src dst) : AllCoherent dst ↔ AllCoherent src := by
  constructor
  · intro all q live fit
    have liveLift (x : Choice) (hx : x ∈ q.map liftOffer) : x ∈ dst.2.2 := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      rw [h.pool]
      exact List.mem_map_of_mem (live a ha)
    have fitLift (x : Choice) (hx : x ∈ q.map liftOffer) (y : Choice) (hy : y ∈ q.map liftOffer) :
        coherent dst.2.1 x y = true := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact (h.together a (live a ha) b (live b hb)).trans (fit a ha b hb)
    obtain ⟨v,hv,witness⟩ := all (q.map liftOffer) liveLift fitLift
    rw [h.menu] at hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    refine ⟨w,hw,fun a ha => ?_⟩
    exact (h.permits w hw a (live a ha)).symm.trans (witness _ (List.mem_map_of_mem ha))
  · intro all q live fit
    let old := src.2.2.filter (fun a => q.contains (liftOffer a))
    have kept {a : Choice} (ha : a ∈ old) := List.mem_filter.mp ha
    have good (a : Choice) (ha : a ∈ old) (b : Choice) (hb : b ∈ old) : coherent src.2.1 a b = true := by
      exact (h.together a (kept ha).1 b (kept hb).1).symm.trans
        (fit _ (List.contains_iff_mem.mp (kept ha).2) _ (List.contains_iff_mem.mp (kept hb).2))
    obtain ⟨w,hw,witness⟩ := all old (fun _ ha => (kept ha).1) good
    refine ⟨liftVal w,by rw [h.menu]; exact List.mem_map_of_mem hw,fun x hx => ?_⟩
    have here := live x hx
    rw [h.pool] at here
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp here
    exact (h.permits w hw a ha).trans (witness a (List.mem_filter.mpr ⟨ha,List.contains_iff_mem.mpr hx⟩))

theorem initial_query_exact (f : CNF Nat) : ¬ AllCoherent (initialQuery f) ↔ f.Satisfiable :=
  (not_congr (query_matches f).all_coherent).trans (uncovered_iff_satisfiable f)

def reduceEntry (f : CNF Nat) : Data := initialQuery (padded (legalize f))

theorem reduce_entry_exact (f : CNF Nat) : ¬ AllCoherent (reduceEntry f) ↔ f ∈ ThreeSAT :=
  (initial_query_exact _).trans ((padded_satisfiable _).trans (legalize_exact f))

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.Entry
