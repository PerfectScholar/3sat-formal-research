import ResidualProbeSharedSeedPairCoverSignedInteractionFactor

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Bridge

open TwoPortPrices (Prices atMask)
open Factor (score_append)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup)

def unary (v n₀ n₁ : Nat) : Term := ((v,v),(n₀,0,0,n₁))

def reverseLink (r : Term) : Term := (r.1.swap,swapped r.2)

theorem reversed_value (r : Term) (a : Assignment) :
    score [reverseLink r] a = score [r] a := by
  cases l : a r.1.1 <;> cases h : a r.1.2 <;> simp [score,reverseLink,swapped,atMask,l,h]

def onEndpoint (link : Term) (fixed : Bool) : Term :=
  unary link.1.1 (atMask link.2 false fixed) (atMask link.2 true fixed)

theorem on_endpoint_value (link : Term) (a : Assignment) (fixed : Bool) :
    score [onEndpoint link fixed] a = atMask link.2 (a link.1.1) fixed := by
  cases h : a link.1.1 <;>
    simp [score,onEndpoint,unary,atMask,Prices.empty,Prices.both,h]

def priceFromPlan (cap : Nat) (rows : List Term) (plan : Pins.Plan) : Nat :=
  leastPrice (Pins.maskPrices cap (rows.map (conditioned plan.2.contains)) plan.1)

theorem minimum_with_boundary {cap : Nat} {inside : List Term} {plan : Pins.Plan}
    (ready : Pins.locate cap inside = some plan) (link : Term) (bit : Bool) :
    Minimum (onEndpoint link bit :: inside) (priceFromPlan cap (onEndpoint link bit :: inside) plan) := by
  obtain ⟨capBound,flip⟩ := Pins.locate_sound ready
  apply Pins.mask_minimum capBound
  intro r hr
  obtain ⟨seen,noLeft,noRight⟩ := Pins.free_rows_mem.mp hr
  rcases List.mem_cons.mp seen with rfl | old
  · exact .inl rfl
  · exact flip r (Pins.free_rows_mem.mpr ⟨old,noLeft,noRight⟩)

def withoutLink (rows : List Term) (key : Nat × Nat) : List Term :=
  rows.filter fun r => !(r.1 == key)

def insideSide (table : Edges) (anchor : Nat) (r : Term) : Bool :=
  lookup table r.1.1 == lookup table anchor

def sides (rows : List Term) (table : Edges) (v : Nat) : List Term × List Term :=
  (rows.filter (insideSide table v),rows.filter fun r => !(insideSide table v r))

abbrev Job := Term × ((List Term × List Term) × Pins.Plan)

def pickSide (cap : Nat) (link : Term) (parts : List Term × List Term) : Option Job :=
  (Pins.locate cap parts.1).map fun p => (link,parts,p)

abbrev CutContext := (List Term × Edges) × Term

def seekWith (cap : Nat) (c : CutContext) : Option Job :=
  let (remaining,table) := c.1
  let link := c.2
  if lookup table link.1.1 = lookup table link.1.2 then none
  else
    (pickSide cap link (sides remaining table link.1.1)).orElse fun _ =>
      pickSide cap (reverseLink link) (sides remaining table link.1.2)

def offer (cap : Nat) (rows : List Term) (key : Nat × Nat) : Option Job :=
  let remaining := withoutLink rows key
  let table := aliases (remaining.map Prod.fst)
  seekWith cap ((remaining,table),gather rows key)

def findJob (cap : Nat) (rows : List Term) : Option Job :=
  (rows.map Prod.fst).findSome? (offer cap rows)

def output (cap : Nat) (job : Job) : List Term :=
  let link := job.1
  let price (bit : Bool) := priceFromPlan cap (onEndpoint link bit :: job.2.1.1) job.2.2
  unary link.1.2 (price false) (price true) :: job.2.1.2

def step (cap : Nat) (rows : List Term) : List Term := (findJob cap rows).elim rows (output cap)

theorem sums_split {α : Type} (rows : List α) (pick : α → Bool) (f : α → Nat) :
    ((rows.filter pick).map f).sum + ((rows.filter fun x => !pick x).map f).sum = (rows.map f).sum := by
  induction rows with
  | nil => rfl
  | cons a tail ih =>
    cases h : pick a <;> simp [h] at * <;> omega

private theorem split_score (rows : List Term) (a : Assignment) (pick : Term → Bool) :
    score (rows.filter pick) a + score (rows.filter fun r => !pick r) a = score rows a :=
  sums_split rows pick _

private theorem scores_on_sides (rows : List Term) (key : Nat × Nat) (a : Assignment) :
    score [gather rows key] a + score (withoutLink rows key) a = score rows a := by
  change atMask (gather rows key).2 (a key.1) (a key.2) + 0 + score (withoutLink rows key) a = score rows a
  rw [Nat.add_zero,gather_value]
  exact split_score rows a (fun r => r.1 == key)

private theorem edge_same {remaining : List Term} {r : Term} (seen : r ∈ remaining) :
    lookup (aliases (remaining.map Prod.fst)) r.1.1 = lookup (aliases (remaining.map Prod.fst)) r.1.2 :=
  Components.edge_labels (List.mem_map_of_mem (f := Prod.fst) seen)

private def paste (table : Edges) (u : Nat) (localA outsideA : Assignment) : Assignment :=
  fun v => if lookup table v = lookup table u then localA v else outsideA v

private theorem inside_score (rs : List Term) (u : Nat) (l a : Assignment) :
    score (sides rs (aliases (rs.map Prod.fst)) u).1 (paste (aliases (rs.map Prod.fst)) u l a) =
    score (sides rs (aliases (rs.map Prod.fst)) u).1 l := by
  unfold score
  congr 1
  apply List.map_congr_left
  intro r hr
  obtain ⟨seen,left⟩ := List.mem_filter.mp hr
  have first : lookup (aliases (rs.map Prod.fst)) r.1.1 = lookup (aliases (rs.map Prod.fst)) u :=
    of_decide_eq_true left
  have second := (edge_same seen).symm.trans first
  simp [paste,first,second]

private theorem outside_score (rs : List Term) (u : Nat) (l a : Assignment) :
    score (sides rs (aliases (rs.map Prod.fst)) u).2 (paste (aliases (rs.map Prod.fst)) u l a) =
    score (sides rs (aliases (rs.map Prod.fst)) u).2 a := by
  unfold score
  congr 1
  apply List.map_congr_left
  intro r hr
  obtain ⟨seen,left⟩ := List.mem_filter.mp hr
  have first : lookup (aliases (rs.map Prod.fst)) r.1.1 ≠ lookup (aliases (rs.map Prod.fst)) u := by
    simpa [insideSide] using left
  have second : lookup (aliases (rs.map Prod.fst)) r.1.2 ≠ lookup (aliases (rs.map Prod.fst)) u :=
    fun h => first ((edge_same seen).trans h)
  simp [paste,first,second]

private theorem side_exact {cap : Nat} {remaining : List Term} {link : Term}
    {plan : Pins.Plan} (gap : lookup (aliases (remaining.map Prod.fst)) link.1.1 ≠
      lookup (aliases (remaining.map Prod.fst)) link.1.2)
    (ready : Pins.locate cap (sides remaining (aliases (remaining.map Prod.fst)) link.1.1).1 = some plan)
    (k : Nat) :
    within (output cap (link,sides remaining (aliases (remaining.map Prod.fst)) link.1.1,plan)) k ↔
      within (link :: remaining) k := by
  let table := aliases (remaining.map Prod.fst)
  let u := link.1.1
  let v := link.1.2
  let part := sides remaining table u
  let price (b : Bool) := priceFromPlan cap (onEndpoint link b :: part.1) plan
  have context (a : Assignment) : score (link :: remaining) a =
      score (onEndpoint link (a v) :: part.1) a + score part.2 a := by
    have rest := split_score remaining a (insideSide table u)
    change score part.1 a + score part.2 a = score remaining a at rest
    change score ([link] ++ remaining) a = score ([onEndpoint link (a v)] ++ part.1) a + score part.2 a
    rw [score_append,score_append,on_endpoint_value,← rest]
    simp [score,v,Nat.add_assoc]
  have message (a : Assignment) : score (output cap (link,part,plan)) a =
      price (a v) + score part.2 a := by
    change score ([unary v (price false) (price true)] ++ part.2) a = _
    rw [score_append]
    cases h : a v <;> simp [score,unary,atMask,Prices.empty,Prices.both,h]
  constructor
  · rintro ⟨a,bound⟩
    change score (output cap (link,part,plan)) a ≤ k at bound
    obtain ⟨l,exactPrice⟩ := (minimum_with_boundary ready link (a v)).1
    let combined := paste table u l a
    have hv : combined v = a v := by simp [combined,paste,v,u,table,Ne.symm gap]
    have hu : combined u = l u := by simp [combined,paste]
    have orig := context combined
    rw [hv,outside_score remaining u l a] at orig
    have priced : score (onEndpoint link (a v) :: part.1) combined = price (a v) := by
      change score ([onEndpoint link (a v)] ++ part.1) combined = _
      rw [score_append,on_endpoint_value]
      change atMask link.2 (combined u) (a v) + score part.1 combined = _
      rw [hu,inside_score remaining u l a,← on_endpoint_value]
      exact (score_append l [onEndpoint link (a v)] part.1).symm.trans exactPrice
    rw [priced] at orig
    exact ⟨combined,orig ▸ (message a ▸ bound)⟩
  · rintro ⟨a,bound⟩
    have low := (minimum_with_boundary ready link (a v)).2 a
    change price (a v) ≤ _ at low
    rw [context] at bound
    exact ⟨a,(message a).trans_le ((Nat.add_le_add_right low _).trans bound)⟩

private theorem with_link_exact (rows : List Term) (key : Nat × Nat) (k : Nat) :
    within (gather rows key :: withoutLink rows key) k ↔ within rows k := by
  simp only [within,show gather rows key :: withoutLink rows key = [gather rows key] ++ withoutLink rows key from rfl,
    score_append,scores_on_sides]

private theorem with_reverse_exact (rows : List Term) (key : Nat × Nat) (k : Nat) :
    within (reverseLink (gather rows key) :: withoutLink rows key) k ↔ within rows k := by
  simp only [within,show reverseLink (gather rows key) :: withoutLink rows key =
    [reverseLink (gather rows key)] ++ withoutLink rows key from rfl,score_append,reversed_value,scores_on_sides]

theorem offer_shape {cap : Nat} {rows : List Term} {key : Nat × Nat} {job : Job}
    (found : offer cap rows key = some job) :
    let rest := withoutLink rows key
    let table := aliases (rest.map Prod.fst)
    ∃ link plan, (link = gather rows key ∨ link = reverseLink (gather rows key)) ∧
      job = (link,sides rest table link.1.1,plan) ∧
      lookup table link.1.1 ≠ lookup table link.1.2 ∧
      Pins.locate cap (sides rest table link.1.1).1 = some plan := by
  let rest := withoutLink rows key
  let table := aliases (rest.map Prod.fst)
  by_cases same : lookup table key.1 = lookup table key.2
  · simp [offer,seekWith,gather,rest,table,same] at found
  · change (if lookup table key.1 = lookup table key.2 then none else
      (pickSide cap (gather rows key) (sides rest table key.1)).orElse fun _ =>
        pickSide cap (reverseLink (gather rows key)) (sides rest table key.2)) = some job at found
    rw [ite_eq_right same] at found
    cases h : Pins.locate cap (sides rest table key.1).1 with
    | some plan =>
      have eq : (gather rows key,sides rest table key.1,plan) = job := by simpa [pickSide,h] using found
      exact ⟨_,plan,.inl rfl,eq.symm,same,h⟩
    | none =>
      have right : pickSide cap (reverseLink (gather rows key)) (sides rest table key.2) = some job := by
        simpa [pickSide,h] using found
      obtain ⟨plan,located,rfl⟩ := Option.map_eq_some_iff.mp right
      exact ⟨_,plan,.inr rfl,rfl,Ne.symm same,located⟩

theorem offer_exact {cap : Nat} {rows : List Term} {key : Nat × Nat} {job : Job}
    (found : offer cap rows key = some job) (k : Nat) : within (output cap job) k ↔ within rows k := by
  obtain ⟨link,plan,orientation,rfl,gap,ready⟩ := offer_shape found
  apply (side_exact gap ready k).trans
  rcases orientation with rfl | rfl
  · exact with_link_exact rows key k
  · exact with_reverse_exact rows key k

theorem step_exact (cap : Nat) (rows : List Term) (k : Nat) :
    within (step cap rows) k ↔ within rows k := by
  cases h : findJob cap rows with
  | none => simp [step,h]
  | some job =>
    obtain ⟨key,_,found⟩ := List.exists_of_findSome?_eq_some h
    simpa [step,h] using offer_exact found k

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Bridge
