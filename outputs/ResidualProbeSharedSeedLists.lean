import ResidualProbeSharedSeedTableCoverage
import ResidualConsequenceClosureNative

/-! List code for the bounded signed support table, with a projection to the set semantics. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.ListTable

open Cslib.Logic.PL
open CanonicalResidual.ConsequenceClosure (shortWords mem_shortWords)

abbrev Entry := Lit × Clause Nat
abbrev Rows := List Entry
abbrev Input := CNF Nat × CNF Nat
abbrev Network := Clause Nat × List Rule
abbrev State := Rows × Bool

def supports (rows : CNF Nat) : Finset Support := (rows.map List.toFinset).toFinset

def view (rows : Rows) : Table := (rows.map fun e => (e.1,e.2.toFinset)).toFinset

theorem supports_iff {rows : CNF Nat} {s : Support} : s ∈ supports rows ↔ ∃ r ∈ rows,r.toFinset = s := by
  simp [supports]

theorem view_iff {rows : Rows} {l : Lit} {s : Support} : (l,s) ∈ view rows ↔ ∃ r : Clause Nat, (l,r) ∈ rows ∧ r.toFinset = s := by
  simp only [view,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨head,body⟩,used,equal⟩
    cases equal
    exact ⟨_,used,rfl⟩
  · rintro ⟨r,used,rfl⟩
    exact ⟨(l,r),used,rfl⟩

def names (q : Input) : Clause Nat := (q.1.flatten ++ q.2.flatten).dedup

def rulesOf (f : CNF Nat) : List Rule := f.flatMap fun r => r.map fun l => (l,body r l)

def prepare (q : Input) : Network := (names q,rulesOf q.1)

def normalize (vocab values : Clause Nat) : Clause Nat := vocab.filter values.contains

theorem normalize_subset (vocab values : Clause Nat) : normalize vocab values ⊆ vocab := List.filter_sublist.subset

theorem normalize_set {vocab values : Clause Nat} (inside : values ⊆ vocab) :
    (normalize vocab values).toFinset = values.toFinset := by
  ext x
  simp only [normalize,List.mem_toFinset,List.mem_filter,List.contains_iff_mem]
  exact ⟨And.right,fun h => ⟨inside h,h⟩⟩

theorem normalize_card {vocab : Clause Nat} (distinct : vocab.Nodup) (values : Clause Nat) :
    (normalize vocab values).toFinset.card = (normalize vocab values).length :=
  List.toFinset_card_of_nodup (distinct.filter _)

def bucketOf (rows : Rows) (l : Lit) : CNF Nat := ((rows.filter fun e => e.1 == l).map Prod.snd).dedup

theorem bucket_view (rows : Rows) (l : Lit) : supports (bucketOf rows l) = bucket (view rows) l := by
  ext s
  rw [supports_iff,bucket_iff,view_iff]
  simp only [bucketOf,List.mem_dedup,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨⟨x,r⟩,⟨used,rfl⟩,rfl⟩,rfl⟩
    exact ⟨r,used,rfl⟩
  · rintro ⟨r,used,rfl⟩
    exact ⟨r,⟨(l,r),⟨used,rfl⟩,rfl⟩,rfl⟩

def join (cap : Nat) (vocab : Clause Nat) (left right : CNF Nat) : CNF Nat :=
  ((left.flatMap fun p => right.map fun q => normalize vocab (p ++ q)).filter
    fun r => decide (r.length ≤ cap)).dedup

theorem join_shape (cap : Nat) (vocab : Clause Nat) (left right : CNF Nat) :
    (join cap vocab left right).Nodup ∧ ∀ s ∈ join cap vocab left right,s.length ≤ cap ∧ s ⊆ vocab := by
  refine ⟨List.nodup_dedup _,?_⟩
  intro s hs
  obtain ⟨raw,small⟩ := List.mem_filter.mp (List.mem_dedup.mp hs)
  obtain ⟨p,_,found⟩ := List.mem_flatMap.mp raw
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp found
  exact ⟨of_decide_eq_true small,normalize_subset ..⟩

theorem join_view {cap : Nat} {vocab : Clause Nat} (distinct : vocab.Nodup)
    {left right : CNF Nat} (includesLeft : ∀ s ∈ left,s ⊆ vocab) (includesRight : ∀ s ∈ right,s ⊆ vocab) :
    supports (join cap vocab left right) =
      (((supports left) ×ˢ (supports right)).image fun p => p.1 ∪ p.2).filter (fun s => s.card ≤ cap) := by
  ext s
  simp only [supports_iff,join,List.mem_dedup,List.mem_filter,List.mem_flatMap,List.mem_map,decide_eq_true_eq,
    Finset.mem_filter,Finset.mem_image,Finset.mem_product]
  have resolves {p q : Clause Nat} (hp : p ∈ left) (hq : q ∈ right) :
      (normalize vocab (p ++ q)).toFinset = p.toFinset ∪ q.toFinset := by
    rw [normalize_set (List.append_subset.mpr ⟨includesLeft p hp,includesRight q hq⟩),List.toFinset_append]
  constructor
  · rintro ⟨_,⟨⟨p,hp,q,hq,rfl⟩,small⟩,rfl⟩
    refine ⟨⟨(p.toFinset,q.toFinset),⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩,
      (resolves hp hq).symm⟩,?_⟩
    simpa only [normalize_card distinct] using small
  · rintro ⟨⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩,small⟩
    obtain ⟨p,hp,rfl⟩ := ha
    obtain ⟨q,hq,rfl⟩ := hb
    refine ⟨normalize vocab (p ++ q),⟨⟨p,hp,q,hq,rfl⟩,?_⟩,resolves hp hq⟩
    rw [← resolves hp hq,normalize_card distinct] at small
    exact small

def combineOf (cap : Nat) (vocab : Clause Nat) (rows : Rows) (premises : Clause Nat) : CNF Nat :=
  premises.reverse.foldl (fun known l => join cap vocab (bucketOf rows l) known) [[]]

theorem combine_cons (cap : Nat) (vocab : Clause Nat) (rows : Rows) (l : Lit) (tail : Clause Nat) :
    combineOf cap vocab rows (l :: tail) = join cap vocab (bucketOf rows l) (combineOf cap vocab rows tail) := by
  simp [combineOf,List.foldl_append]

theorem combine_shape (cap : Nat) (vocab : Clause Nat) (rows : Rows) (premises : Clause Nat) :
    (combineOf cap vocab rows premises).Nodup ∧ ∀ s ∈ combineOf cap vocab rows premises,s.length ≤ cap ∧ s ⊆ vocab := by
  cases premises with
  | nil => simp [combineOf,List.nil_subset]
  | cons l rest => rw [combine_cons]; exact join_shape ..

theorem combine_view {cap : Nat} {vocab : Clause Nat} {rows : Rows} (distinct : vocab.Nodup)
    (inside : ∀ e ∈ rows,e.2 ⊆ vocab) (premises : Clause Nat) :
    supports (combineOf cap vocab rows premises) = combine cap (view rows) premises := by
  induction premises with
  | nil => simp [combineOf,combine,supports]
  | cons l tail ih =>
    have inBucket (s : Clause Nat) (hs : s ∈ bucketOf rows l) : s ⊆ vocab := by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
      exact inside e (List.mem_filter.mp he).1
    rw [combine_cons,join_view distinct inBucket (fun s hs => ((combine_shape ..).2 s hs).2),bucket_view,ih,combine]

def lineBank (cap : Nat) (vocab : Clause Nat) : Rows := vocab.flatMap fun l => (shortWords vocab cap).map fun r => (l,r)

theorem bank_iff {cap : Nat} {vocab : Clause Nat} {e : Entry} :
    e ∈ lineBank cap vocab ↔ e.1 ∈ vocab ∧ e.2.length ≤ cap ∧ e.2 ⊆ vocab := by
  rcases e with ⟨l,p⟩
  simp [lineBank,Prod.mk.injEq,mem_shortWords]

def startOf (cap : Nat) (vocab : Clause Nat) : Rows :=
  if cap = 0 then [] else (vocab.map fun l => (l,[l])).dedup

theorem start_shape (cap : Nat) (vocab : Clause Nat) :
    (startOf cap vocab).Nodup ∧ startOf cap vocab ⊆ lineBank cap vocab := by
  by_cases small : cap = 0
  · simp [startOf,small,List.nil_subset]
  · rw [startOf,ite_eq_right small]
    refine ⟨List.nodup_dedup _,fun e used => bank_iff.mpr ?_⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    exact ⟨hl,by simp; omega,fun _ h => (List.mem_singleton.mp h).symm ▸ hl⟩

theorem start_view (cap : Nat) (vocab : Clause Nat) : view (startOf cap vocab) = start cap vocab.toFinset := by
  ext ⟨l,s⟩
  rw [view_iff]
  by_cases small : cap = 0
  · subst cap
    simp only [startOf,ite_true,List.not_mem_nil,false_and,exists_false,start,Finset.mem_filter]
    constructor
    · exact False.elim
    · rintro ⟨raw,bounded⟩
      obtain ⟨p,_,equal⟩ := Finset.mem_image.mp raw
      cases equal
      simp [fits] at bounded
  · rw [startOf,ite_eq_right small]
    rw [start,Finset.mem_filter]
    constructor
    · rintro ⟨r,found,rfl⟩
      obtain ⟨p,hp,equal⟩ := List.mem_map.mp (List.mem_dedup.mp found)
      cases equal
      exact ⟨Finset.mem_image.mpr ⟨l,List.mem_toFinset.mpr hp,by simp⟩,List.mem_toFinset.mpr hp,
        by simpa using hp,by simp; omega⟩
    · rintro ⟨raw,_⟩
      obtain ⟨p,hp,equal⟩ := Finset.mem_image.mp raw
      cases equal
      exact ⟨[l],List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hp)),by simp⟩

def generate (cap : Nat) (net : Network) (rows : Rows) : Rows :=
  (net.2.filter fun rule => net.1.contains rule.1).flatMap fun rule =>
    (combineOf cap net.1 rows rule.2).map fun r => (rule.1,r)

def advanceOf (cap : Nat) (net : Network) (rows : Rows) : Rows := (rows ++ generate cap net rows).dedup

theorem advance_shape {cap : Nat} {net : Network} {rows : Rows} (inside : rows ⊆ lineBank cap net.1) :
    (advanceOf cap net rows).Nodup ∧ advanceOf cap net rows ⊆ lineBank cap net.1 := by
  refine ⟨List.nodup_dedup _,?_⟩
  intro e used
  rcases List.mem_append.mp (List.mem_dedup.mp used) with old | new
  · exact inside old
  · obtain ⟨rule,offered,h⟩ := List.mem_flatMap.mp new
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact bank_iff.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp offered).2,(combine_shape ..).2 p hp⟩

theorem advance_grows (cap : Nat) (net : Network) (rows : Rows) : rows ⊆ advanceOf cap net rows :=
  fun _ used => List.mem_dedup.mpr (List.mem_append_left _ used)

private theorem generated_iff {cap : Nat} {net : Network} {rows : Rows} {l : Lit} {p : Clause Nat} :
    (l,p) ∈ generate cap net rows ↔ l ∈ net.1 ∧ ∃ bs,(l,bs) ∈ net.2 ∧ p ∈ combineOf cap net.1 rows bs := by
  simp only [generate,List.mem_flatMap,List.mem_filter,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨⟨x,bs⟩,⟨used,inVocab⟩,r,seen,equal⟩
    cases equal
    exact ⟨inVocab,bs,used,seen⟩
  · rintro ⟨h,bs,used,seen⟩
    exact ⟨(l,bs),⟨used,h⟩,p,seen,rfl⟩

theorem advance_view {cap : Nat} {net : Network} {rows : Rows} (distinct : net.1.Nodup)
    (inside : rows ⊆ lineBank cap net.1) :
    view (advanceOf cap net rows) = advance cap net.1.toFinset net.2.toFinset (view rows) := by
  ext ⟨l,s⟩
  have rowInside (e : Entry) (he : e ∈ rows) := (bank_iff.mp (inside he)).2.2
  simp only [advance,advanceOf,view_iff,List.mem_dedup,List.mem_append,Finset.mem_union,Finset.mem_filter,
    Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨p,old | new,rfl⟩
    · exact .inl ⟨p,old,rfl⟩
    · obtain ⟨hv,bs,hr,hp⟩ := generated_iff.mp new
      obtain ⟨length,subset⟩ := (combine_shape ..).2 p hp
      have seen : p.toFinset ∈ combine cap (view rows) bs :=
        combine_view distinct rowInside bs ▸ supports_iff.mpr ⟨p,hp,rfl⟩
      refine .inr ⟨⟨(l,bs),List.mem_toFinset.mpr hr,p.toFinset,seen,rfl⟩,List.mem_toFinset.mpr hv,?_,
        (List.toFinset_card_le _).trans length⟩
      exact fun _ h => List.mem_toFinset.mpr (subset (List.mem_toFinset.mp h))
  · rintro (⟨p,h,rfl⟩ | ⟨⟨⟨x,bs⟩,hr,t,ht,equal⟩,hv⟩)
    · exact ⟨p,.inl h,rfl⟩
    · cases equal
      have seen : s ∈ supports (combineOf cap net.1 rows bs) := (combine_view distinct rowInside bs).symm ▸ ht
      obtain ⟨p,hp,rfl⟩ := supports_iff.mp seen
      exact ⟨p,.inr (generated_iff.mpr ⟨List.mem_toFinset.mp hv.1,bs,List.mem_toFinset.mp hr,hp⟩),rfl⟩

def tick (cap : Nat) (net : Network) (state : State) : State :=
  if state.2 then state else
    let next := advanceOf cap net state.1
    (next,next.length == state.1.length)

def init (cap : Nat) (net : Network) : State := (startOf cap net.1,false)

def fuel (cap : Nat) (net : Network) : Nat := capacity cap net.1.length

def compiled (cap : Nat) (net : Network) : Rows := ((tick cap net)^[fuel cap net] (init cap net)).1

private theorem view_set_eq {left right : Rows} (same : left.toFinset = right.toFinset) : view left = view right := by
  ext ⟨l,s⟩
  simp only [view_iff,← List.mem_toFinset,same]

private theorem advance_view_fixed_of_length {cap : Nat} {net : Network} {rows : Rows}
    (unique : rows.Nodup) (same : (advanceOf cap net rows).length = rows.length) :
    view (advanceOf cap net rows) = view rows := by
  apply view_set_eq
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le (fun _ h => List.mem_toFinset.mpr (advance_grows cap net rows (List.mem_toFinset.mp h)))
  rw [List.toFinset_card_of_nodup unique]
  exact (List.toFinset_card_le _).trans_eq same

theorem tick_shape {cap : Nat} {net : Network} {s : State} (unique : s.1.Nodup) (inside : s.1 ⊆ lineBank cap net.1) :
    (tick cap net s).1.Nodup ∧ (tick cap net s).1 ⊆ lineBank cap net.1 := by
  unfold tick
  split
  · exact ⟨unique,inside⟩
  · exact advance_shape inside

private theorem tick_trace (cap : Nat) (net : Network) (distinct : net.1.Nodup) (n : Nat) :
    let s := (tick cap net)^[n] (init cap net)
    s.1.Nodup ∧ s.1 ⊆ lineBank cap net.1 ∧
      view s.1 = (advance cap net.1.toFinset net.2.toFinset)^[n] (start cap net.1.toFinset) ∧
      (s.2 = true → advance cap net.1.toFinset net.2.toFinset (view s.1) = view s.1) := by
  induction n with
  | zero => exact ⟨(start_shape ..).1,(start_shape ..).2,start_view ..,by simp [init]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    let s := (tick cap net)^[k] (init cap net)
    obtain ⟨unique,inside,simulates,stable⟩ := ih
    refine ⟨(tick_shape unique inside).1,(tick_shape unique inside).2,?_,?_⟩
    · change view (tick cap net s).1 = advance cap net.1.toFinset net.2.toFinset _
      rw [← simulates]
      by_cases done : s.2 = true
      · simpa only [tick,done,ite_true] using (stable done).symm
      · simpa only [tick,ite_eq_right done] using advance_view distinct inside
    · change (tick cap net s).2 = true →
        advance cap net.1.toFinset net.2.toFinset (view (tick cap net s).1) = view (tick cap net s).1
      by_cases done : s.2 = true
      · intro _
        simpa only [tick,done,ite_true] using stable done
      · simp only [tick,ite_eq_right done,beq_iff_eq]
        intro same
        have unchanged := advance_view_fixed_of_length (rows := s.1) unique same
        rw [unchanged]
        exact (advance_view distinct inside).symm.trans unchanged

theorem compiled_view (cap : Nat) (q : Input) :
    view (compiled cap (prepare q)) = compile cap (vocabulary q.1 q.2) q.1 := by
  rw [compile,sweep_iterate]
  have nd : (prepare q).1.Nodup := List.nodup_dedup _
  have projected := (tick_trace cap (prepare q) nd (fuel cap (prepare q))).2.2.1
  have namesSet : (prepare q).1.toFinset = vocabulary q.1 q.2 := by simp [prepare,names,vocabulary]
  have ruleSet : (prepare q).2.toFinset = rules q.1 := rfl
  change view (compiled cap (prepare q)) = _ at projected
  rw [namesSet,ruleSet] at projected
  unfold fuel at projected
  rw [← List.toFinset_card_of_nodup nd,namesSet] at projected
  exact projected

theorem compiled_in_bank (cap : Nat) (net : Network) (distinct : net.1.Nodup) :
    compiled cap net ⊆ lineBank cap net.1 := (tick_trace cap net distinct (fuel cap net)).2.1

private theorem normalize_of_sublist {vocab values : Clause Nat} (distinct : vocab.Nodup) (sub : values.Sublist vocab) :
    normalize vocab values = values := by
  have retained : values.filter values.contains = values :=
    List.filter_eq_self.mpr (fun _ h => List.contains_iff_mem.mpr h)
  have part := sub.filter values.contains
  rw [retained] at part
  have size : values.length = (normalize vocab values).length := by
    rw [← normalize_card distinct,normalize_set sub.subset,List.toFinset_card_of_nodup (sub.nodup distinct)]
  exact (part.eq_of_length size).symm

private theorem normalize_eq_of_support {vocab a b : Clause Nat} (same : a.toFinset = b.toFinset) :
    normalize vocab a = normalize vocab b := by
  apply List.filter_congr
  intro l _
  rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem,← List.mem_toFinset,same,List.mem_toFinset]

private theorem combine_sublist {cap : Nat} {vocab prefixes : Clause Nat} {rows : Rows} {s : Clause Nat}
    (used : s ∈ combineOf cap vocab rows prefixes) : s.Sublist vocab := by
  cases prefixes with
  | nil =>
    change s ∈ ([[]] : CNF Nat) at used
    rw [List.mem_singleton.mp used]
    exact List.nil_sublist _
  | cons l tail =>
    rw [combine_cons] at used
    obtain ⟨raw,_⟩ := List.mem_filter.mp (List.mem_dedup.mp used)
    obtain ⟨p,_,h⟩ := List.mem_flatMap.mp raw
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact List.filter_sublist

private theorem normalized_rows (cap : Nat) (net : Network) (rounds : Nat) :
    ∀ e ∈ ((tick cap net)^[rounds] (init cap net)).1,e.2.Sublist net.1 := by
  induction rounds with
  | zero =>
    intro e he
    change e ∈ startOf cap net.1 at he
    by_cases h : cap = 0
    · simp [startOf,h] at he
    · rw [startOf,ite_eq_right h] at he
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp he)
      exact List.singleton_sublist.mpr hl
  | succ k ih =>
    let prior := (tick cap net)^[k] (init cap net)
    rw [Function.iterate_succ_apply']
    intro e he
    change e ∈ (tick cap net prior).1 at he
    by_cases h : prior.2 = true
    · exact ih e (by simpa only [tick,h,ite_true] using he)
    · simp only [tick,ite_eq_right h,advanceOf,List.mem_dedup,List.mem_append] at he
      rcases he with old | added
      · exact ih e old
      · obtain ⟨rule,_,h⟩ := List.mem_flatMap.mp added
        obtain ⟨s,used,rfl⟩ := List.mem_map.mp h
        exact combine_sublist used

/-- The binary encodable rows carry exactly one representation for each retained fact. -/
theorem compiled_count_eq (cap : Nat) (q : Input) :
    (compiled cap (prepare q)).length = (compile cap (vocabulary q.1 q.2) q.1).card := by
  let net := prepare q
  let rows := compiled cap net
  have distinct : net.1.Nodup := List.nodup_dedup _
  have unique : rows.Nodup := (tick_trace cap net distinct (fuel cap net)).1
  have labels (e : Entry) (used : e ∈ rows) : e.2.Sublist net.1 := normalized_rows cap net _ e used
  let project (e : Entry) : Fact := (e.1,e.2.toFinset)
  have underlying : (rows.map project).Nodup := by
    apply unique.map_on
    intro a ha b hb same
    have lit := congrArg (fun x : Fact => x.1) same
    have label := congrArg (fun x : Fact => x.2) same
    change a.1 = b.1 at lit
    change a.2.toFinset = b.2.toFinset at label
    exact Prod.ext lit ((normalize_of_sublist distinct (labels a ha)).symm.trans
      ((normalize_eq_of_support label).trans (normalize_of_sublist distinct (labels b hb))))
  rw [← compiled_view cap q]
  change rows.length = (rows.map project).toFinset.card
  rw [List.toFinset_card_of_nodup underlying,List.length_map]

def conflictsOf (cap : Nat) (vocab : Clause Nat) (rows : Rows) : CNF Nat :=
  ((rows.flatMap fun e => (bucketOf rows (opposite e.1)).map fun r => normalize vocab (e.2 ++ r)).filter
    fun s => decide (s.length ≤ cap)).dedup

theorem conflicts_view {cap : Nat} {vocab : Clause Nat} {rows : Rows} (distinct : vocab.Nodup)
    (inside : ∀ e ∈ rows,e.2 ⊆ vocab) : supports (conflictsOf cap vocab rows) = conflicts cap (view rows) := by
  ext s
  rw [supports_iff,conflicts_iff]
  simp only [conflictsOf,List.mem_dedup,List.mem_filter,List.mem_flatMap,List.mem_map,decide_eq_true_eq]
  have subsetBucket {r : Clause Nat} {l : Lit} (hr : r ∈ bucketOf rows l) : r ⊆ vocab := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    exact inside e (List.mem_filter.mp he).1
  have unionSet {e : Entry} {r : Clause Nat} (he : e ∈ rows) (hr : r ∈ bucketOf rows (opposite e.1)) :
      (normalize vocab (e.2 ++ r)).toFinset = e.2.toFinset ∪ r.toFinset := by
    rw [normalize_set (List.append_subset.mpr ⟨inside e he,subsetBucket hr⟩),List.toFinset_append]
  constructor
  · rintro ⟨_,⟨⟨⟨l,p⟩,he,r,hr,rfl⟩,small⟩,rfl⟩
    have oppositeSeen : r.toFinset ∈ bucket (view rows) (opposite l) :=
      bucket_view rows _ ▸ supports_iff.mpr ⟨r,hr,rfl⟩
    exact ⟨(normalize_card distinct _).trans_le small,l,p.toFinset,r.toFinset,
      view_iff.mpr ⟨p,he,rfl⟩,bucket_iff.mp oppositeSeen,(unionSet he hr).symm⟩
  · rintro ⟨small,l,a,b,positive,negative,rfl⟩
    obtain ⟨p,hp,rfl⟩ := view_iff.mp positive
    obtain ⟨r,hr,rfl⟩ := view_iff.mp negative
    have inBucket : r ∈ bucketOf rows (opposite l) := by
      apply List.mem_dedup.mpr
      exact List.mem_map.mpr ⟨(opposite l,r),List.mem_filter.mpr ⟨hr,by simp⟩,rfl⟩
    have eq := unionSet hp inBucket
    refine ⟨normalize vocab (p ++ r),⟨⟨(l,p),hp,r,inBucket,rfl⟩,?_⟩,eq⟩
    rw [← eq,normalize_card distinct] at small
    exact small

def decision (empty : Bool) (bad : CNF Nat) (p : Clause Nat) : Bool :=
  empty || bad.any (fun s => s.all p.contains)

theorem decision_eq (empty : Bool) (bad : CNF Nat) (p : Clause Nat) :
    decision empty bad p = decided empty (supports bad) p := by
  rw [Bool.eq_iff_iff]
  simp only [decision,decided,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq,supports_iff]
  apply or_congr_right
  constructor
  · rintro ⟨s,hs,sub⟩
    exact ⟨s.toFinset,⟨s,hs,rfl⟩,fun _ h => List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp h))⟩
  · rintro ⟨_,⟨s,hs,rfl⟩,sub⟩
    exact ⟨s,hs,fun _ h => List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h))⟩

def cache (cap : Nat) (q : Input) : Bool × CNF Nat :=
  (Probe.emptyRow q.1,conflictsOf cap (names q) (compiled cap (prepare q)))

def batchOf (cap : Nat) (q : Input) : List Bool :=
  let done := cache cap q
  q.2.map (decision done.1 done.2)

theorem batch_view (cap : Nat) (q : Input) : batchOf cap q = batch cap q.1 q.2 := by
  have distinct : (names q).Nodup := List.nodup_dedup _
  have inside := (tick_trace cap (prepare q) distinct (fuel cap (prepare q))).2.1
  change compiled cap (prepare q) ⊆ lineBank cap (names q) at inside
  apply List.map_congr_left
  intro p _
  rw [decision_eq]
  change decided (Probe.emptyRow q.1) (supports (conflictsOf cap (names q) (compiled cap (prepare q)))) p = _
  rw [conflicts_view distinct (fun _ h => (bank_iff.mp (inside h)).2.2),compiled_view]

end CanonicalResidual.Probe.SharedSeedConsequences.ListTable
