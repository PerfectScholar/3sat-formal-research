import ResidualChoiceReservationRank

/-! Search the least Hall core, rejecting infeasible partial reservations before opening their subtrees. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationPrefixes

open ConflictTransversal ConflictTransversal.ClassRelaxation
open SemanticSupport.ChoiceMatching (Matchable decideMatch_exact)
open ReservationRank (planProbe planProbe_keeps_realized)

def passes (q : Input) (es : Plan) (left : Nat) : Bool :=
  clean es && planProbe q es left

/-- For clean plans, the rank test depends only on the reserved rows and consumed colors. -/
theorem passes_eq_of_same_state (q : Input) (left : Nat) {a b : Plan}
    (cleanA : Clean a) (cleanB : Clean b)
    (rows : ∀ i, i ∈ occupied a ↔ i ∈ occupied b)
    (colors : ∀ c, c ∈ consumed a ↔ c ∈ consumed b) :
    passes q a left = passes q b left := by
  have board : reserved q a = reserved q b := by
    unfold reserved
    apply List.map_congr_left
    intro row _
    have pinned : (occupied a).contains row.2 = (occupied b).contains row.2 :=
      Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using rows row.2)
    have same : ∀ x : OptionLabel, (consumed a).contains x.2 = (consumed b).contains x.2 :=
      fun x => Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using colors x.2)
    have filtered :
        (menu q row.1).filter (fun x => !(consumed a).contains x.2) =
          (menu q row.1).filter (fun x => !(consumed b).contains x.2) :=
      List.filter_congr (fun x _ => congrArg Bool.not (same x))
    simp only [reserveRow,pinned,filtered]
  simp only [passes,(clean_exact _).mpr cleanA,(clean_exact _).mpr cleanB,Bool.true_and]
  simp only [planProbe,ReservationRank.paddedPlan,board]


def walk (q : Input) (allowed chosen : Plan) : Nat → Bool
  | 0 => true
  | n + 1 => allowed.any fun e =>
    if passes q (e :: chosen) n then walk q allowed (e :: chosen) n else false

private theorem clean_cons (e : Pair) (es : Plan) :
    Clean (e :: es) ↔ Clean es ∧ e.1.1 ≠ e.2.1 ∧
      e.1.1 ∉ occupied es ∧ e.2.1 ∉ occupied es ∧ key e ∉ consumed es := by
  have rows : occupied (e :: es) = e.1.1 :: e.2.1 :: occupied es := by simp [occupied,pins]
  simp only [Clean,rows,consumed,List.map_cons,List.nodup_cons,List.mem_cons,not_or]
  tauto

/-- With the same remaining budget and candidate list, clean plans in the same state have equal continuation answers. -/
theorem walk_eq_of_same_state (q : Input) (allowed : Plan) (n : Nat) {a b : Plan}
    (cleanA : Clean a) (cleanB : Clean b)
    (rows : ∀ i, i ∈ occupied a ↔ i ∈ occupied b)
    (colors : ∀ c, c ∈ consumed a ↔ c ∈ consumed b) :
    walk q allowed a n = walk q allowed b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [walk]
    apply List.any_congr rfl
    intro e
    have sameClean : Clean (e :: a) ↔ Clean (e :: b) := by
      simp only [clean_cons,cleanA,cleanB,rows,colors]
    by_cases hit : Clean (e :: a)
    · have hitB := sameClean.mp hit
      have nextRows (i : Nat) : i ∈ occupied (e :: a) ↔ i ∈ occupied (e :: b) := by
        have state (es : Plan) : occupied (e :: es) = e.1.1 :: e.2.1 :: occupied es := by simp [occupied,pins]
        simp only [state,List.mem_cons,rows]
      have nextColors (c : Color) : c ∈ consumed (e :: a) ↔ c ∈ consumed (e :: b) := by
        have state (es : Plan) : consumed (e :: es) = key e :: consumed es := rfl
        simp only [state,List.mem_cons,colors]
      rw [passes_eq_of_same_state q n hit hitB nextRows nextColors,ih hit hitB nextRows nextColors]
    · have miss : ¬ Clean (e :: b) := mt sameClean.mpr hit
      have off {es : Plan} (h : ¬ Clean es) : clean es = false :=
        Bool.eq_false_iff.mpr (fun yes => h ((clean_exact es).mp yes))
      simp [passes,off hit,off miss]


def searchWith (q : Input) (allowed : Plan) (d : Nat) : Bool :=
  if allowed.length < d then false
  else if d = 0 then passes q [] 0
  else walk q allowed [] d

private theorem passes_zero {q : Input} {es : Plan} (yes : passes q es 0 = true) :
    Clean es ∧ Matchable (reserved q es) := by
  simpa [passes,Bool.and_eq_true,clean_exact,decideMatch_exact] using yes

private theorem branch {q : Input} {allowed chosen : Plan} {n : Nat}
    (yes : walk q allowed chosen (n + 1) = true) :
    ∃ e ∈ allowed, passes q (e :: chosen) n = true ∧ walk q allowed (e :: chosen) n = true := by
  obtain ⟨e,inside,h⟩ := List.any_eq_true.mp yes
  by_cases good : passes q (e :: chosen) n = true
  · exact ⟨e,inside,good,by simpa [good] using h⟩
  · simp [good] at h

private theorem cons_subset {e : Pair} {chosen allowed : Plan}
    (inside : e ∈ allowed) (included : chosen ⊆ allowed) : e :: chosen ⊆ allowed := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | old
  · exact inside
  · exact included old

private theorem walk_sound (q : Input) (allowed : Plan) (n : Nat) {chosen : Plan}
    (included : chosen ⊆ allowed) (checked : passes q chosen n = true)
    (yes : walk q allowed chosen n = true) :
    ∃ es, es ⊆ allowed ∧ Clean es ∧ Matchable (reserved q es) := by
  induction n generalizing chosen with
  | zero => exact ⟨chosen,included,passes_zero checked⟩
  | succ n ih =>
    obtain ⟨e,inside,good,child⟩ := branch yes
    exact ih (cons_subset inside included) good child

private theorem clean_suffix {past suffix : Plan} (whole : Clean (past ++ suffix)) : Clean suffix := by
  have sub : List.Sublist suffix (past ++ suffix) := List.sublist_append_right _ _
  exact ⟨((sub.flatMap _).map _).nodup whole.1,(sub.map _).nodup whole.2⟩

private theorem walk_complete {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) (allowed : Plan) (rest : Plan) {chosen : Plan}
    (covered : rest ⊆ allowed) (eligible : rest.reverse ++ chosen ⊆ pool q)
    (cleanPlan : Clean (rest.reverse ++ chosen))
    (realized : ∀ e ∈ rest.reverse ++ chosen, Realized pick e)
    (size : (doubled (system q shape) pick).card = (rest.reverse ++ chosen).length) :
    walk q allowed chosen rest.length = true := by
  induction rest generalizing chosen with
  | nil => rfl
  | cons e rest ih =>
    have split : (e :: rest).reverse ++ chosen = rest.reverse ++ (e :: chosen) := by simp
    rw [split] at eligible cleanPlan realized size
    have tail : e :: chosen ⊆ rest.reverse ++ (e :: chosen) := by
      intro x hx
      exact List.mem_append_right _ hx
    have cleanPrefix := clean_suffix cleanPlan
    have quota : (doubled (system q shape) pick).card - (e :: chosen).length = rest.length := by
      rw [size]
      simp
    have good : passes q (e :: chosen) rest.length = true := by
      unfold passes
      rw [Bool.and_eq_true,clean_exact]
      exact ⟨cleanPrefix,quota ▸ planProbe_keeps_realized shape valid
        (fun _ he => eligible (tail he)) cleanPrefix (fun x hx => realized x (tail hx))⟩
    have later := ih (chosen := e :: chosen) (fun _ h => covered (List.mem_cons_of_mem _ h))
      eligible cleanPlan realized size
    apply List.any_eq_true.mpr
    exact ⟨e,covered List.mem_cons_self,by simpa only [good,ite_true] using later⟩

private theorem current_candidate {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ m' : Matching (system q shape), m'.colors.card ≤ m.colors.card)
    {pick : At q → OptionLabel} (valid : Valid (system q shape) pick)
    (minimum : (doubled (system q shape) pick).card = q.1.1.length - m.colors.card)
    {e : Pair} (eligible : e ∈ pool q) (realized : Realized pick e) :
    e ∈ HallProbe.candidates q (q.1.1.length - m.colors.card) := by
  have repeated := realized_twice shape valid eligible realized
  obtain ⟨i,j,hi,hj,vi,vj⟩ := realized
  have left : (pick i).2 = key e := congrArg Prod.snd vi
  have right : (pick j).2 = key e := (congrArg Prod.snd vj).trans (pool_exact.mp eligible).2.2.2.1.symm
  exact HallProbe.candidates_exact.mpr ⟨eligible,
    hi ▸ HallProbe.optimum_inside shape m largest valid minimum i (left.symm ▸ repeated),
    hj ▸ HallProbe.optimum_inside shape m largest valid minimum j (right.symm ▸ repeated)⟩

def search (q : Input) (d : Nat) : Bool := searchWith q (HallProbe.candidates q d) d

theorem search_exact {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ m' : Matching (system q shape), m'.colors.card ≤ m.colors.card) :
    search q (q.1.1.length - m.colors.card) = true ↔ HasTransversal q.1 := by
  let d := q.1.1.length - m.colors.card
  let allowed := HallProbe.candidates q d
  change searchWith q allowed d = true ↔ HasTransversal q.1
  constructor
  · intro yes
    have witness : ∃ es, es ⊆ allowed ∧ Clean es ∧ Matchable (reserved q es) := by
      unfold searchWith at yes
      split at yes
      · contradiction
      · split at yes
        · exact ⟨[],List.nil_subset _,passes_zero yes⟩
        · rename_i nz
          obtain ⟨n,succ⟩ := Nat.exists_eq_succ_of_ne_zero nz
          obtain ⟨e,inside,good,child⟩ := branch (succ ▸ yes)
          exact walk_sound q allowed n (cons_subset inside (List.nil_subset _)) good child
    obtain ⟨es,sub,cleanPlan,matched⟩ := witness
    exact reserve_sound shape (fun _ he => (HallProbe.candidates_exact.mp (sub he)).1) cleanPlan matched
  · intro sat
    obtain ⟨pick,valid,minimum⟩ := (minimum_exceptions shape sat m largest).1
    obtain ⟨es,size,sub,cleanPlan,matched,realized⟩ := extract_plan_realized shape valid
    have sizeD : es.length = d := size.trans minimum
    have covered : es ⊆ allowed := fun e he =>
      current_candidate shape m largest valid minimum (sub he) (realized e he)
    have enough : d ≤ allowed.length := sizeD ▸ (List.Nodup.of_map key cleanPlan.2).length_le_of_subset covered
    have acceptable : walk q allowed [] es.reverse.length = true :=
      walk_complete shape valid allowed es.reverse
        (fun _ h => covered (List.mem_reverse.mp h))
        (by simpa using sub) (by simpa using cleanPlan) (by simpa using realized) (by simpa using size.symm)
    unfold searchWith
    rw [ite_eq_right (Nat.not_lt_of_ge enough)]
    split
    · rename_i zero
      have empty : es = [] := List.length_eq_zero_iff.mp (sizeD.trans zero)
      simpa [passes,clean_exact,decideMatch_exact,empty] using And.intro cleanPlan matched
    · simpa [sizeD] using acceptable

def solve (cap : Nat) (q : Input) : Option Bool := (measure q cap).map (search q)

theorem solve_same {q : Input} (shape : Shape q) (cap : Nat) : solve cap q = Deficit.solve cap q := by
  obtain ⟨m,largest⟩ := exists_maximum shape
  let d := q.1.1.length - m.colors.card
  by_cases enough : d ≤ cap
  · have query : measure q cap = some d := (measure_exact shape m largest cap).trans (ite_eq_left enough)
    have same : search q d = Deficit.search q d := Bool.eq_iff_iff.mpr
      ((search_exact shape m largest).trans (Deficit.search_exact shape m largest).symm)
    simp [solve,Deficit.solve,query,same]
  · have query : measure q cap = none := (measure_exact shape m largest cap).trans (ite_eq_right enough)
    simp [solve,Deficit.solve,query]

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationPrefixes
