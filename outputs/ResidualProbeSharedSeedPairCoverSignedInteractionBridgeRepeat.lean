import ResidualProbeSharedSeedPairCoverSignedInteractionBridge

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Bridge

open TwoPortPrices (Prices atMask)
open Factor (score_append)
open Function
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup)

def termMax (r : Term) : Nat :=
  max (max r.2.empty r.2.left) (max r.2.right r.2.both)

def totalWeight (rows : List Term) : Nat := (rows.map termMax).sum

def nameBound (rows : List Term) : Nat := (rows.map fun r => r.1.1 + r.1.2).sum

def NamesBounded (rows : List Term) (limit : Nat) : Prop :=
  ∀ r ∈ rows, r.1.1 ≤ limit ∧ r.1.2 ≤ limit

private theorem contribution_le {α : Type} (f : α → Nat) {rs : List α} {r : α} (seen : r ∈ rs) :
    f r ≤ (rs.map f).sum := by
  induction rs with
  | nil => contradiction
  | cons t tail ih =>
    rcases List.mem_cons.mp seen with rfl | old
    · simp
    · simpa only [List.map_cons,List.sum_cons] using (ih old).trans (Nat.le_add_left _ _)

theorem names_bounded (rows : List Term) : NamesBounded rows (nameBound rows) := by
  intro r hr
  have bound := contribution_le (fun t : Term => t.1.1 + t.1.2) hr
  change r.1.1 + r.1.2 ≤ nameBound rows at bound
  omega

theorem term_max_le {rows : List Term} {r : Term} (seen : r ∈ rows) :
    termMax r ≤ totalWeight rows := contribution_le termMax seen

private theorem value_bound (r : Term) (x y : Bool) : atMask r.2 x y ≤ termMax r := by
  cases x <;> cases y <;> simp [atMask,termMax,le_max_iff]

theorem score_bound (rows : List Term) (a : Assignment) : score rows a ≤ totalWeight rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r tail ih =>
    exact Nat.add_le_add (value_bound r (a r.1.1) (a r.1.2)) ih

private theorem table_bound (rows : List Term) (key : Nat × Nat) (x y : Bool) :
    atMask (gather rows key).2 x y ≤ totalWeight (byKey rows key) := by
  have exactly (rs : List Term) :
      atMask (sumTables rs) x y = (rs.map fun r => atMask r.2 x y).sum := by
    cases x <;> cases y <;> rfl
  have bounded (rs : List Term) : (rs.map fun r => atMask r.2 x y).sum ≤ totalWeight rs := by
    induction rs with
    | nil => exact Nat.le_refl _
    | cons r tail ih => exact Nat.add_le_add (value_bound r x y) ih
  exact (exactly _).trans_le (bounded _)

private theorem chosen_price_bound {cap : Nat} {rows : List Term} {key : Nat × Nat} {link : Term}
    {inside : List Term} {plan : Pins.Plan}
    (orientation : link = gather rows key ∨ link = reverseLink (gather rows key))
    (ready : Pins.locate cap inside = some plan) (bit : Bool) :
    priceFromPlan cap (onEndpoint link bit :: inside) plan ≤ totalWeight (byKey rows key) + totalWeight inside := by
  let a : Assignment := fun _ => false
  have low := (minimum_with_boundary ready link bit).2 a
  change _ ≤ score ([onEndpoint link bit] ++ inside) a at low
  rw [score_append,on_endpoint_value] at low
  have bridge : atMask link.2 (a link.1.1) bit ≤ totalWeight (byKey rows key) := by
    rcases orientation with rfl | rfl
    · exact table_bound rows key _ _
    · cases bit
      · exact table_bound rows key false false
      · exact table_bound rows key true false
  exact low.trans (Nat.add_le_add bridge (score_bound inside a))

private theorem outside_in_input {rows : List Term} {key : Nat × Nat} {u : Nat} :
    (sides (withoutLink rows key) (aliases ((withoutLink rows key).map Prod.fst)) u).2 ⊆ rows :=
  fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1

def isCoupling (r : Term) : Bool := !(r.1.1 == r.1.2)

def couplingCount (rows : List Term) : Nat := (rows.filter isCoupling).length

theorem offer_bounds {cap : Nat} {rows : List Term} {key : Nat × Nat} {job : Job}
    (seen : key ∈ rows.map Prod.fst) (found : offer cap rows key = some job) :
    (output cap job).length ≤ rows.length ∧
      couplingCount (output cap job) < couplingCount rows ∧
      totalWeight (output cap job) ≤ totalWeight rows ∧
      ∀ n, NamesBounded rows n → NamesBounded (output cap job) n := by
  obtain ⟨link,plan,orientation,rfl,gap,ready⟩ := offer_shape found
  let rest := withoutLink rows key
  let table := aliases (rest.map Prod.fst)
  let part := sides rest table link.1.1
  let price (b : Bool) := priceFromPlan cap (onEndpoint link b :: part.1) plan
  let fresh := unary link.1.2 (price false) (price true)
  have result : output cap (link,part,plan) = fresh :: part.2 := rfl
  change (output cap (link,part,plan)).length ≤ rows.length ∧ _
  rw [result]
  obtain ⟨old,oldSeen,keyEq⟩ := List.mem_map.mp seen
  have selected : old ∈ byKey rows key := by simp [byKey,oldSeen,keyEq]
  have hDiff : key.1 ≠ key.2 := by
    intro h
    rcases orientation with rfl | rfl
    · exact gap (congrArg (lookup table) h)
    · exact gap (congrArg (lookup table) h.symm)
  have coupling : isCoupling old = true := by
    simp [isCoupling,show old.1.1 ≠ old.1.2 by rwa [keyEq]]
  have loose : part.2 ⊆ rows := outside_in_input
  have short : part.2.length ≤ rest.length := List.length_filter_le _ _
  have restShort : rest.length < rows.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨old,oldSeen,by simp [keyEq]⟩
  refine ⟨by simp only [List.length_cons]; omega,?_,?_,?_⟩
  · have smaller : couplingCount rest < couplingCount rows := by
      unfold couplingCount
      rw [show rest.filter isCoupling = (rows.filter isCoupling).filter (fun r => !(r.1 == key)) by
        dsimp [rest,withoutLink]
        simp only [List.filter_filter,Bool.and_comm]]
      exact List.length_filter_lt_length_iff_exists.mpr ⟨old,List.mem_filter.mpr ⟨oldSeen,coupling⟩,by simp [keyEq]⟩
    have outside : couplingCount part.2 ≤ couplingCount rest := by
      exact (List.filter_sublist.filter _).length_le
    have addNone : couplingCount (fresh :: part.2) = couplingCount part.2 := by
      simp [couplingCount,fresh,unary,isCoupling]
    exact addNone ▸ outside.trans_lt smaller
  · have h₀ := chosen_price_bound (cap := cap) orientation ready false
    have h₁ := chosen_price_bound (cap := cap) orientation ready true
    change price false ≤ _ at h₀
    change price true ≤ _ at h₁
    have priceMax : termMax fresh ≤ totalWeight (byKey rows key) + totalWeight part.1 := by
      simpa [termMax,fresh,unary,Prices.empty,Prices.left,Prices.right,Prices.both] using max_le h₀ h₁
    have portions : totalWeight part.1 + totalWeight part.2 = totalWeight rest :=
      sums_split rest (insideSide table link.1.1) termMax
    have accounting : totalWeight (byKey rows key) + totalWeight rest = totalWeight rows :=
      sums_split rows (fun r => r.1 == key) termMax
    change termMax fresh + totalWeight part.2 ≤ _
    omega
  · intro n bounded r used
    rcases List.mem_cons.mp used with rfl | carried
    · have atOld := bounded old oldSeen
      rw [keyEq] at atOld
      rcases orientation with rfl | rfl
      · exact ⟨atOld.2,atOld.2⟩
      · exact ⟨atOld.1,atOld.1⟩
    · exact bounded r (loose carried)

theorem step_bounds (cap : Nat) (rows : List Term) :
    (step cap rows).length ≤ rows.length ∧ totalWeight (step cap rows) ≤ totalWeight rows ∧
      ∀ n, NamesBounded rows n → NamesBounded (step cap rows) n := by
  cases h : findJob cap rows with
  | none => simp [step,h]
  | some job =>
    obtain ⟨key,seen,found⟩ := List.exists_of_findSome?_eq_some h
    have good := offer_bounds seen found
    simpa [step,h] using And.intro good.1 good.2.2

theorem step_couplings_drop {cap : Nat} {rows : List Term} {job : Job}
    (found : findJob cap rows = some job) : couplingCount (step cap rows) < couplingCount rows := by
  obtain ⟨_,used,candidate⟩ := List.exists_of_findSome?_eq_some found
  simpa [step,found] using (offer_bounds used candidate).2.1

def run (cap : Nat) (rows : List Term) : List Term := (step cap)^[rows.length] rows

theorem iterate_bounds (cap : Nat) (rows : List Term) (i : Nat) :
    ((step cap)^[i] rows).length ≤ rows.length ∧
      totalWeight ((step cap)^[i] rows) ≤ totalWeight rows ∧
      NamesBounded ((step cap)^[i] rows) (nameBound rows) := by
  induction i with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,names_bounded rows⟩
  | succ i ih =>
    rw [iterate_succ_apply']
    have b := step_bounds cap ((step cap)^[i] rows)
    exact ⟨b.1.trans ih.1,b.2.1.trans ih.2.1,b.2.2 _ ih.2.2⟩

theorem run_exact (cap : Nat) (rows : List Term) (k : Nat) :
    within (run cap rows) k ↔ within rows k := by
  unfold run
  generalize rows.length = fuel
  induction fuel with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',step_exact,ih]

private theorem exhausted (cap : Nat) (fuel : Nat) (rows : List Term) (enough : couplingCount rows ≤ fuel) :
    findJob cap ((step cap)^[fuel] rows) = none := by
  induction fuel generalizing rows with
  | zero =>
    change findJob cap rows = none
    cases h : findJob cap rows with
    | none => rfl
    | some job => have lower := step_couplings_drop h; omega
  | succ i ih =>
    cases h : findJob cap rows with
    | none =>
      have fixed : step cap rows = rows := by simp [step,h]
      rw [iterate_fixed fixed,h]
    | some job =>
      rw [iterate_succ_apply]
      exact ih _ (by have lower := step_couplings_drop h; omega)

theorem run_fixed (cap : Nat) (rows : List Term) : findJob cap (run cap rows) = none :=
  exhausted cap rows.length rows (List.length_filter_le _ _)

def preprocess (cap : Nat) (rows : List Term) : List Term := run cap (Factor.splitNeutral (merge rows))

theorem preprocess_exact (cap : Nat) (rows : List Term) (k : Nat) :
    within (preprocess cap rows) k ↔ within rows k := by
  rw [preprocess,run_exact]
  simp only [within,Factor.split_neutral_exact,merge_preserves_score]

def attempt (cap : Nat) (q : Query) : Option Bool :=
  Factor.solve cap (preprocess cap q.1,q.2)

theorem attempt_exact {cap : Nat} {q : Query} {b : Bool} (found : attempt cap q = some b) :
    b = true ↔ within q.1 q.2 :=
  (Factor.solve_exact found).trans (preprocess_exact cap _ _)

def solve (cap : Nat) (q : Query) : Option Bool :=
  (attempt cap q).orElse fun _ => Factor.solve cap q

theorem solve_exact {cap : Nat} {q : Query} {b : Bool} (found : solve cap q = some b) :
    b = true ↔ within q.1 q.2 := by
  cases h : attempt cap q with
  | none => exact Factor.solve_exact (by simpa [solve,h] using found)
  | some c =>
    have same : c = b := by simpa [solve,h] using found
    subst b
    exact attempt_exact h

theorem preserves_answer {cap : Nat} {q : Query} {b : Bool} (old : Factor.solve cap q = some b) :
    solve cap q = some b := by
  cases h : attempt cap q with
  | none => simp [solve,h,old]
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr
      ((attempt_exact h).trans (Factor.solve_exact old).symm)
    simp [solve,h,same]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Bridge
