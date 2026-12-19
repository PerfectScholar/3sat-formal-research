import ResidualChoiceHallSearch

/-! A branch using an exceptional pair must pass a padded ordinary matching test after pinning it. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationRank

open ConflictTransversal ConflictTransversal.ClassRelaxation
open SemanticSupport.ChoiceMatching (Choice Lists Matchable decideMatch decideMatch_exact)
open Finset

def spare (i : Nat) : Choice := (0,i,true)

def spares (k : Nat) : List Choice := (List.range k).map spare

private theorem spare_injective : Function.Injective spare := by
  intro a b h
  exact congrArg (fun x : Choice => x.2.1) h

@[simp] private theorem ticket_ne_spare (a b : Nat) : ticket a ≠ spare b := by simp [ticket,spare]
@[simp] private theorem spare_ne_ticket (a b : Nat) : spare a ≠ ticket b := Ne.symm (ticket_ne_spare b a)
@[simp] private theorem spare_ne_code (a : Nat) (c : Color) : spare a ≠ code c := by
  cases c <;> simp [spare,code]
@[simp] private theorem code_ne_spare (c : Color) (a : Nat) : code c ≠ spare a := Ne.symm (spare_ne_code a c)

def paddedPlan (q : Input) (es : Plan) (k : Nat) : Lists :=
  (reserved q es).map (fun row => spares k ++ row)

def planProbe (q : Input) (es : Plan) (k : Nat) : Bool := decideMatch (paddedPlan q es k)

def paddedReservation (q : Input) (e : Pair) (k : Nat) : Lists := paddedPlan q [e] k

def probe (q : Input) (e : Pair) (k : Nat) : Bool := planProbe q [e] k

private theorem occupied_iff {es : Plan} {r : Nat} :
    r ∈ occupied es ↔ ∃ e ∈ es, r = e.1.1 ∨ r = e.2.1 := by
  simp only [occupied,pins,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨x,⟨e,he,hx⟩,rfl⟩
    have found : x = e.1 ∨ x = e.2 := by simpa using hx
    exact ⟨e,he,found.imp (congrArg Prod.fst) (congrArg Prod.fst)⟩
  · rintro ⟨e,he,h⟩
    rcases h with eq | eq
    · exact ⟨e.1,⟨e,he,by simp⟩,eq.symm⟩
    · exact ⟨e.2,⟨e,he,by simp⟩,eq.symm⟩

private theorem length_padded (q : Input) (es : Plan) (k : Nat) :
    (paddedPlan q es k).length = q.1.1.length := by simp [paddedPlan,reserved]

private theorem padded_row (q : Input) (es : Plan) (k : Nat) (i : At q) :
    (paddedPlan q es k)[i.val]'((length_padded q es k).symm ▸ i.isLt) =
      spares k ++ reserveRow q es (q.1.1[i.val],i.val) := by
  simp only [paddedPlan,reserved,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]

private theorem offer_with_pin {q : Input} (shape : Shape q) (es : Plan) (k : Nat) (i : At q) :
    (i.val ∈ occupied es → ticket i.val ∈ (paddedPlan q es k)[i.val]'((length_padded q es k).symm ▸ i.isLt)) ∧
    (∀ a < k, spare a ∈ (paddedPlan q es k)[i.val]'((length_padded q es k).symm ▸ i.isLt)) ∧
    (∀ x : OptionLabel, i.val ∉ occupied es → x.2 ∉ consumed es → (system q shape).offers i x →
      code x.2 ∈ (paddedPlan q es k)[i.val]'((length_padded q es k).symm ▸ i.isLt)) := by
  rw [padded_row]
  refine ⟨fun h => List.mem_append_right _ ?_,fun a ha => ?_,fun x notPinned avoid available => ?_⟩
  · simp [reserveRow,h]
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr ha))
  · apply List.mem_append_right
    have off : (occupied es).contains i.val = false := Bool.eq_false_iff.mpr
      (fun h => notPinned (List.contains_iff_mem.mp h))
    simp only [reserveRow,off,Bool.false_eq_true,ite_false]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨(menu_exact shape i x).mpr available,by simp [avoid]⟩)

private theorem fiber_pair {q : Input} (shape : Shape q) {w : At q → OptionLabel}
    (valid : Valid (system q shape) w) {i j : At q} (distinct : i ≠ j) {c : Color}
    (hi : (w i).2 = c) (hj : (w j).2 = c) : fiber (system q shape) w c = {i,j} := by
  have cover : ({i,j} : Finset (At q)) ⊆ fiber (system q shape) w c := by
    intro r hit
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _,hi⟩
    · exact mem_filter.mpr ⟨mem_univ _,hj⟩
  have size : ({i,j} : Finset (At q)).card = 2 := card_eq_two.mpr ⟨i,j,distinct,rfl⟩
  exact (eq_of_subset_of_card_le cover (size.symm ▸ at_most_two_per_class shape valid c)).symm

private theorem pinned_color {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) {e : Pair} (eligible : e ∈ pool q) (usedPair : Realized pick e)
    (i : At q) : (i.val = e.1.1 ∨ i.val = e.2.1) ↔ (pick i).2 = key e := by
  obtain ⟨a,b,ha,hb,va,vb⟩ := usedPair
  have ne : a ≠ b := fun eq => Nat.ne_of_lt (pool_exact.mp eligible).2.2.1
    (ha.symm.trans ((congrArg Fin.val eq).trans hb))
  have ca : (pick a).2 = key e := congrArg Prod.snd va
  have cb : (pick b).2 = key e := (congrArg Prod.snd vb).trans (pool_exact.mp eligible).2.2.2.1.symm
  have known : (i ∈ fiber (system q shape) pick (key e)) ↔ (pick i).2 = key e := by
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  rw [fiber_pair shape valid ne ca cb] at known
  rw [← ha,← hb]
  have rowsMatch : (i.val = a.val ∨ i.val = b.val) ↔ i = a ∨ i = b :=
    or_congr ⟨Fin.ext,congrArg Fin.val⟩ ⟨Fin.ext,congrArg Fin.val⟩
  have member : (i = a ∨ i = b) ↔ i ∈ ({a,b} : Finset (At q)) := by simp only [mem_insert,mem_singleton]
  exact rowsMatch.trans (member.trans known)

theorem planProbe_keeps_realized {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) {es : Plan} (eligible : es ⊆ pool q) (cleanPlan : Clean es)
    (realized : ∀ e ∈ es, Realized pick e) :
    planProbe q es ((doubled (system q shape) pick).card - es.length) = true := by
  classical
  let p := system q shape
  let scope := doubled p pick
  let k := scope.card - es.length
  let removed := (consumed es).toFinset
  have removed_sub : removed ⊆ scope := by
    intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact realized_twice shape valid (eligible he) (realized e he)
  have removed_size : removed.card = es.length := by
    rw [show removed = (consumed es).toFinset from rfl,List.toFinset_card_of_nodup cleanPlan.2]
    simp [consumed]
  have pinned (i : At q) : i.val ∈ occupied es ↔ (pick i).2 ∈ consumed es := by
    rw [occupied_iff]
    change _ ↔ (pick i).2 ∈ es.map key
    rw [List.mem_map]
    exact exists_congr (fun e => and_congr_right (fun he =>
      (pinned_color shape valid (eligible he) (realized e he) i).trans eq_comm))
  let pending := scope \ removed
  have slots : pending.card = k := by
    change (scope \ removed).card = _
    rw [card_sdiff_of_subset removed_sub,removed_size]
  let order := Fintype.equivFin {x // x ∈ pending}
  have enough : Fintype.card {x // x ∈ pending} = k := by simpa only [Fintype.card_coe] using slots
  have occurs (t : {x // x ∈ pending}) : ∃ i : At q, (pick i).2 = t.val := by
    have h := (mem_sdiff.mp t.property).1
    exact (mem_used p).mp (mem_filter.mp h).1
  let dropRow (t : {x // x ∈ pending}) := Classical.choose (occurs t)
  have dropped (t : {x // x ∈ pending}) : (pick (dropRow t)).2 = t.val := Classical.choose_spec (occurs t)
  let Drop (i : At q) := ∃ t : {x // x ∈ pending}, dropRow t = i
  let select (i : At q) : Choice := if i.val ∈ occupied es then ticket i.val
    else if h : Drop i then spare (order (Classical.choose h)).val else code (pick i).2
  have realDistinct {i j : At q} (notPin : i.val ∉ occupied es) (noI : ¬ Drop i) (noJ : ¬ Drop j)
      (eq : (pick i).2 = (pick j).2) : i = j := by
    by_contra different
    let label := (pick i).2
    have members := fiber_pair shape valid different (rfl : (pick i).2 = label) eq.symm
    have card : (fiber p pick label).card = 2 := by rw [members]; exact card_eq_two.mpr ⟨i,j,different,rfl⟩
    have used : label ∈ scope := mem_filter.mpr ⟨(mem_used p).mpr ⟨i,rfl⟩,card⟩
    have other : label ∉ removed := fun h => notPin ((pinned i).mpr (List.mem_toFinset.mp h))
    let t : {x // x ∈ pending} := ⟨label,mem_sdiff.mpr ⟨used,other⟩⟩
    have inFiber : dropRow t ∈ fiber p pick label := mem_filter.mpr ⟨mem_univ _,dropped t⟩
    rw [members] at inFiber
    simp only [mem_insert,mem_singleton] at inFiber
    exact inFiber.elim (fun h => noI ⟨t,h⟩) (fun h => noJ ⟨t,h⟩)
  have selected : Function.Injective select := by
    intro i j eq
    by_cases pi : i.val ∈ occupied es <;> by_cases pj : j.val ∈ occupied es
    · exact Fin.ext (ticket_injective (by simpa [select,pi,pj] using eq))
    · by_cases dj : Drop j <;> simp [select,pi,pj,dj] at eq
    · by_cases di : Drop i <;> simp [select,pi,pj,di] at eq
    · by_cases di : Drop i <;> by_cases dj : Drop j
      · have same : (order (Classical.choose di)).val = (order (Classical.choose dj)).val := spare_injective
          (by simpa only [select,pi,pj,ite_false,dite_eq_left di,dite_eq_left dj] using eq)
        have keys := order.injective (Fin.ext same)
        exact (Classical.choose_spec di).symm.trans (keys ▸ Classical.choose_spec dj)
      · simp [select,pi,pj,di,dj] at eq
      · simp [select,pi,pj,di,dj] at eq
      · exact realDistinct pi di dj (code_injective (by simpa [select,pi,pj,di,dj] using eq))
  have rowFits (i : At q) : select i ∈ (paddedPlan q es k)[i.val]'((length_padded q es k).symm ▸ i.isLt) := by
    have offers := offer_with_pin shape es k i
    by_cases pin : i.val ∈ occupied es
    · simpa only [select,pin,ite_true] using offers.1 pin
    · by_cases off : Drop i
      · have fits : (order (Classical.choose off)).val < k := enough ▸ (order (Classical.choose off)).isLt
        simpa only [select,pin,ite_false,dite_eq_left off] using offers.2.1 _ fits
      · have color : (pick i).2 ∉ consumed es := fun same => pin ((pinned i).mpr same)
        simpa only [select,pin,ite_false,dite_eq_right off] using offers.2.2 (pick i) pin color (valid.1 i)
  change decideMatch (paddedPlan q es k) = true
  apply (decideMatch_exact _).mpr
  let castIndex := Fin.cast (length_padded q es k)
  exact ⟨select ∘ castIndex,fun _ _ eq => Fin.ext (congrArg (fun i : At q => i.val) (selected eq)),
    fun i => rowFits (castIndex i)⟩

private theorem clean_single {q : Input} {e : Pair} (eligible : e ∈ pool q) : Clean [e] := by
  have distinct := Nat.ne_of_lt (pool_exact.mp eligible).2.2.1
  simp [Clean,occupied,pins,consumed,distinct]

theorem probe_keeps_realized {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) {e : Pair} (eligible : e ∈ pool q) (usedPair : Realized pick e) :
    probe q e ((doubled (system q shape) pick).card - 1) = true :=
  planProbe_keeps_realized shape valid (es := [e]) (fun _ he => (List.mem_singleton.mp he).symm ▸ eligible)
    (clean_single eligible) (fun _ he => (List.mem_singleton.mp he).symm ▸ usedPair)

@[simp] theorem planProbe_zero (q : Input) (es : Plan) : planProbe q es 0 = decideMatch (reserved q es) := by
  simp [planProbe,paddedPlan,spares]

theorem probe_zero_sound {q : Input} (shape : Shape q) {e : Pair} (eligible : e ∈ pool q)
    (yes : probe q e 0 = true) : HasTransversal q.1 := by
  have matched : Matchable (reserved q [e]) := (decideMatch_exact _).mp
    (by simpa [probe] using yes)
  exact reserve_sound shape (fun _ h => (List.mem_singleton.mp h).symm ▸ eligible) (clean_single eligible) matched

def viable (q : Input) (d : Nat) : List Pair :=
  (HallProbe.candidates q d).filter (fun e => probe q e (d-1))

theorem viable_exact {q : Input} {d : Nat} {e : Pair} : e ∈ viable q d ↔
    e ∈ HallProbe.candidates q d ∧ probe q e (d-1) = true := by
  simp only [viable,List.mem_filter]

def search (q : Input) (d : Nat) : Bool :=
  if d = 1 then (HallProbe.candidates q d).any (fun e => probe q e 0)
  else searchWith q (viable q d) d

theorem search_exact {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ m' : Matching (system q shape), m'.colors.card ≤ m.colors.card) :
    search q (q.1.1.length - m.colors.card) = true ↔ HasTransversal q.1 := by
  let d := q.1.1.length - m.colors.card
  have build (sat : HasTransversal q.1) : ∃ es : Plan, es.length = d ∧ es ⊆ viable q d ∧
      Clean es ∧ Matchable (reserved q es) := by
    obtain ⟨pick,valid,minimum⟩ := (minimum_exceptions shape sat m largest).1
    obtain ⟨es,count,sub,clean,matched,each⟩ := extract_plan_realized shape valid
    refine ⟨es,count.trans minimum,fun e seen => ?_,clean,matched⟩
    have included := sub seen
    have used := each e seen
    have tested := probe_keeps_realized shape valid included used
    have doubled := realized_twice shape valid included used
    obtain ⟨i,j,hi,hj,left,right⟩ := used
    have first : (pick i).2 = key e := congrArg Prod.snd left
    have second : (pick j).2 = key e := (congrArg Prod.snd right).trans (pool_exact.mp included).2.2.2.1.symm
    have active := HallProbe.optimum_inside shape m largest valid minimum
    apply viable_exact.mpr
    refine ⟨HallProbe.candidates_exact.mpr ⟨included,?_,?_⟩,?_⟩
    · exact hi ▸ active i (first.symm ▸ doubled)
    · exact hj ▸ active j (second.symm ▸ doubled)
    · rw [minimum] at tested
      exact tested
  change search q d = true ↔ HasTransversal q.1
  by_cases one : d = 1
  · rw [search,ite_eq_left one,List.any_eq_true]
    constructor
    · rintro ⟨e,seen,hit⟩
      exact probe_zero_sound shape (HallProbe.candidates_exact.mp seen).1 hit
    · intro sat
      obtain ⟨es,size,sub,_,_⟩ := build sat
      have nonempty : es ≠ [] := by rintro rfl; simp [one] at size
      obtain ⟨e,seen⟩ := List.exists_mem_of_ne_nil _ nonempty
      obtain ⟨eligible,hit⟩ := viable_exact.mp (sub seen)
      exact ⟨e,eligible,by simpa only [one,Nat.sub_self] using hit⟩
  · rw [search,ite_eq_right one,searchWith_exact]
    refine ⟨?_,build⟩
    rintro ⟨es,_,sub,clean,matched⟩
    exact reserve_sound shape (fun _ h => (HallProbe.candidates_exact.mp (viable_exact.mp (sub h)).1).1) clean matched

def solve (cap : Nat) (q : Input) : Option Bool := (measure q cap).map (search q)

theorem solve_same {q : Input} (shape : Shape q) (cap : Nat) : solve cap q = Deficit.solve cap q := by
  obtain ⟨m,largest⟩ := exists_maximum shape
  let d := q.1.1.length - m.colors.card
  by_cases fits : d ≤ cap
  · have count : measure q cap = some d := (measure_exact shape m largest cap).trans (ite_eq_left fits)
    have same : search q d = Deficit.search q d := Bool.eq_iff_iff.mpr
      ((search_exact shape m largest).trans (Deficit.search_exact shape m largest).symm)
    simp [solve,Deficit.solve,count,same]
  · have count : measure q cap = none := (measure_exact shape m largest cap).trans (ite_eq_right fits)
    simp [solve,Deficit.solve,count]

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationRank
