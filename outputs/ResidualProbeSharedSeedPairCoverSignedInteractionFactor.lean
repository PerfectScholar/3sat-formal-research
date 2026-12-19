import ResidualProbeSharedSeedPairCoverSignedInteractionPrices
import ResidualProbeSharedSeedPairComponents

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Factor

open TwoPortPrices (Prices atMask)

def leftUnary (r : Term) : Term :=
  ((r.1.1,r.1.1),(min r.2.empty r.2.right,0,0,min r.2.left r.2.both))

def rightUnary (r : Term) : Term :=
  let base := min r.2.empty r.2.right
  ((r.1.2,r.1.2),(r.2.empty-base,0,0,r.2.right-base))

def splitTerm (r : Term) : List Term :=
  if r.1.1 ≠ r.1.2 ∧ diagonal r.2 = offDiagonal r.2 then [leftUnary r,rightUnary r] else [r]

def splitNeutral (rows : List Term) : List Term := rows.flatMap splitTerm

theorem neutral_value (r : Term) (eq : diagonal r.2 = offDiagonal r.2) (a : Assignment) :
    score [leftUnary r,rightUnary r] a = score [r] a := by
  have eq' : r.2.empty + r.2.both = r.2.left + r.2.right := eq
  by_cases low : r.2.empty ≤ r.2.right
  · have other : r.2.left ≤ r.2.both := by omega
    cases u : a r.1.1 <;> cases v : a r.1.2 <;>
      simp [score,leftUnary,rightUnary,atMask,Prices.empty,Prices.left,Prices.right,Prices.both,
        u,v,min_eq_left low,min_eq_left other] at * <;> omega
  · have first : r.2.right ≤ r.2.empty := by omega
    have other : r.2.both ≤ r.2.left := by omega
    cases u : a r.1.1 <;> cases v : a r.1.2 <;>
      simp [score,leftUnary,rightUnary,atMask,Prices.empty,Prices.left,Prices.right,Prices.both,
        u,v,min_eq_right first,min_eq_right other] at * <;> omega

theorem score_append (a : Assignment) (xs ys : List Term) :
    score (xs ++ ys) a = score xs a + score ys a := by simp [score]

theorem split_neutral_exact (rows : List Term) (a : Assignment) :
    score (splitNeutral rows) a = score rows a := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have exactHead : score (splitTerm r) a = score [r] a := by
      unfold splitTerm
      split
      · rename_i h
        exact neutral_value r h.2 a
      · rfl
    change score (splitTerm r ++ splitNeutral rows) a = score ([r] ++ rows) a
    rw [score_append,score_append,exactHead,ih]

def rowsIn (rows : List Term) (es : Edges) : List Term := rows.filter fun r => es.contains r.1

def splitRows (rows : List Term) : List (List Term) :=
  (Components.split (rows.map Prod.fst)).map (rowsIn rows)

def Separate (a b : List Term) : Prop := Disjoint (names a).toFinset (names b).toFinset

private theorem name_iff {rows : List Term} {x : Nat} :
    x ∈ names rows ↔ ∃ r ∈ rows, x = r.1.1 ∨ x = r.1.2 := by
  simp only [names,vertices_iff,List.mem_map]
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,whereItOccurs⟩
    exact ⟨r,hr,whereItOccurs⟩
  · rintro ⟨r,hr,whereItOccurs⟩
    exact ⟨r.1,⟨r,hr,rfl⟩,whereItOccurs⟩

private theorem score_congr {rows : List Term} {a b : Assignment}
    (same : ∀ x ∈ names rows, a x = b x) : score rows a = score rows b := by
  unfold score
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [same _ (name_iff.mpr ⟨r,hr,.inl rfl⟩),same _ (name_iff.mpr ⟨r,hr,.inr rfl⟩)]

private theorem rows_in_mem {rows : List Term} {es : Edges} {r : Term} :
    r ∈ rowsIn rows es ↔ r ∈ rows ∧ r.1 ∈ es := by
  simp [rowsIn]

theorem split_rows_separate (rows : List Term) : (splitRows rows).Pairwise Separate := by
  apply List.pairwise_map.mpr
  apply (Components.split_disjoint _).imp
  intro a b apart
  apply Finset.disjoint_left.mpr
  intro x ha hb
  obtain ⟨ra,hra,ea⟩ := name_iff.mp (List.mem_toFinset.mp ha)
  obtain ⟨rb,hrb,eb⟩ := name_iff.mp (List.mem_toFinset.mp hb)
  exact Finset.disjoint_left.mp apart
    (List.mem_toFinset.mpr (vertices_iff.mpr ⟨ra.1,(rows_in_mem.mp hra).2,ea⟩))
    (List.mem_toFinset.mpr (vertices_iff.mpr ⟨rb.1,(rows_in_mem.mp hrb).2,eb⟩))

private theorem key_apart {p q : Edges} {e : Nat × Nat}
    (apart : Disjoint (vertices p).toFinset (vertices q).toFinset)
    (hp : e ∈ p) (hq : e ∈ q) : False :=
  Finset.disjoint_left.mp apart
    (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,hp,.inl rfl⟩))
    (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,hq,.inl rfl⟩))

private theorem filter_scores (rows : List Term) (p : Term → Bool) (a : Assignment) :
    score (rows.filter p) a + score (rows.filter fun r => !p r) a = score rows a := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    cases h : p r <;> simp [h,score] at * <;> omega

private theorem partition_score (a : Assignment) (parts : List Edges) (rows : List Term)
    (apart : parts.Pairwise fun p q => Disjoint (vertices p).toFinset (vertices q).toFinset)
    (covers : ∀ r ∈ rows, r.1 ∈ parts.flatten) :
    ((parts.map fun p => score (rowsIn rows p) a).sum) = score rows a := by
  induction parts generalizing rows with
  | nil =>
    cases rows with
    | nil => rfl
    | cons r tail => exact False.elim (by simpa using covers r (by simp))
  | cons part parts ih =>
    obtain ⟨separate,rest⟩ := List.pairwise_cons.mp apart
    let outside := rows.filter fun r => !part.contains r.1
    have covered : ∀ r ∈ outside, r.1 ∈ parts.flatten := by
      intro r hr
      obtain ⟨inRows,notPart⟩ : r ∈ rows ∧ r.1 ∉ part := by simpa [outside] using hr
      have key := covers r inRows
      rw [List.flatten_cons,List.mem_append] at key
      exact key.resolve_left notPart
    have same : (parts.map fun p => score (rowsIn rows p) a) =
        (parts.map fun p => score (rowsIn outside p) a) := by
      apply List.map_congr_left
      intro p hp
      congr 1
      unfold rowsIn outside
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases key : r.1 ∈ p
      · have other : r.1 ∉ part := fun h => key_apart (separate p hp) h key
        simp [key,other]
      · simp [key]
    simp only [List.map_cons,List.sum_cons]
    rw [same,ih outside rest covered]
    exact filter_scores rows (fun r => part.contains r.1) a

theorem split_rows_exact (rows : List Term) (a : Assignment) :
    score (splitRows rows).flatten a = score rows a := by
  have summed (parts : List (List Term)) :
      score parts.flatten a = (parts.map (fun p => score p a)).sum := by
    induction parts with
    | nil => rfl
    | cons p tail ih => simp only [List.flatten_cons,score_append,ih,List.map_cons,List.sum_cons]
  rw [summed]
  unfold splitRows
  rw [List.map_map]
  exact partition_score a _ rows (Components.split_disjoint _) fun r hr =>
    (Components.split_edges _ _).mpr (List.mem_map_of_mem hr)

private theorem separate_tail {head : List Term} {tail : List (List Term)}
    (apart : ∀ p ∈ tail, Separate head p) : Separate head tail.flatten := by
  apply Finset.disjoint_left.mpr
  intro x hh ht
  obtain ⟨r,hr,atEnd⟩ := name_iff.mp (List.mem_toFinset.mp ht)
  obtain ⟨p,hp,seen⟩ := List.mem_flatten.mp hr
  exact Finset.disjoint_left.mp (apart p hp) hh
    (List.mem_toFinset.mpr (name_iff.mpr ⟨r,seen,atEnd⟩))

private theorem glue {head tail : List Term} (apart : Separate head tail) (a b : Assignment) :
    ∃ c, score head c = score head a ∧ score tail c = score tail b := by
  let c : Assignment := fun x => if x ∈ names head then a x else b x
  refine ⟨c,score_congr (fun x hx => by simp [c,hx]),score_congr (fun x hx => ?_)⟩
  have absent : x ∉ names head := fun h =>
    Finset.disjoint_left.mp apart (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr hx)
  simp [c,absent]

abbrev PricedBlock := List Term × Option Nat

def priced (cap : Nat) (parts : List (List Term)) : List PricedBlock :=
  parts.map fun rs => (rs,Pins.localPrice cap rs)

def maskCalls (cap : Nat) (parts : List (List Term)) : Nat :=
  (parts.map fun rows =>
    ((Pins.locate cap rows).map fun p => (Pendant.alternatives cap p.1).length).getD 0).sum

theorem mask_calls_bound (cap : Nat) (parts : List (List Term)) :
    maskCalls cap parts ≤ parts.length * 2 ^ cap := by
  induction parts with
  | nil => simp [maskCalls]
  | cons p tail ih =>
    have bound : ((Pins.locate cap p).map fun x => (Pendant.alternatives cap x.1).length).getD 0 ≤
        2 ^ cap := by
      cases h : Pins.locate cap p with
      | none => simp
      | some plan =>
        simpa only [h,Option.map_some,Option.getD_some,Pins.mask_count (Pins.locate_sound h).1] using
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Pins.locate_sound h).1)
    unfold maskCalls at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add bound ih |>.trans_eq (Nat.add_comm _ _)

def spent (ps : List PricedBlock) : Nat := (ps.map fun p => p.2.getD 0).sum

def residue (ps : List PricedBlock) : List Term :=
  ((ps.filter fun p => p.2.isNone).map Prod.fst).flatten

private theorem spent_lower (cap : Nat) (parts : List (List Term)) (a : Assignment) :
    spent (priced cap parts) + score (residue (priced cap parts)) a ≤ score parts.flatten a := by
  induction parts with
  | nil => exact Nat.le_refl _
  | cons p tail ih =>
    rw [List.flatten_cons,score_append]
    cases h : Pins.localPrice cap p with
    | none =>
      simp [priced,spent,residue,h,score_append] at *
      omega
    | some n =>
      have lower := (Pins.local_price_exact h).2 a
      simp [priced,spent,residue,h] at *
      omega

private theorem realize_spent (cap : Nat) (parts : List (List Term))
    (apart : parts.Pairwise Separate) (a : Assignment) :
    ∃ b, score parts.flatten b = spent (priced cap parts) + score (residue (priced cap parts)) a := by
  induction parts with
  | nil => exact ⟨a,rfl⟩
  | cons p tail ih =>
    obtain ⟨fromHead,rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨b,values⟩ := ih rest
    have away := separate_tail fromHead
    cases h : Pins.localPrice cap p with
    | none =>
      obtain ⟨c,left,right⟩ := glue away a b
      refine ⟨c,?_⟩
      rw [List.flatten_cons,score_append,left,right,values]
      simp [priced,spent,residue,h,score_append]
      omega
    | some n =>
      obtain ⟨w,wins⟩ := (Pins.local_price_exact h).1
      obtain ⟨c,left,right⟩ := glue away w b
      refine ⟨c,?_⟩
      rw [List.flatten_cons,score_append,left,right,wins,values]
      simp [priced,spent,residue,h]
      omega

theorem factor_exact (cap : Nat) (parts : List (List Term)) (k : Nat)
    (apart : parts.Pairwise Separate) :
    within parts.flatten k ↔
      spent (priced cap parts) ≤ k ∧
        within (residue (priced cap parts)) (k - spent (priced cap parts)) := by
  constructor
  · rintro ⟨a,ok⟩
    have lower := spent_lower cap parts a
    exact ⟨by omega,⟨a,by omega⟩⟩
  · rintro ⟨paid,a,ok⟩
    obtain ⟨b,values⟩ := realize_spent cap parts apart a
    exact ⟨b,by omega⟩

def reducePriced (ps : List PricedBlock) (k : Nat) : Option Query :=
  let charge := spent ps
  if charge ≤ k then some (residue ps,k-charge) else none

def preparedBlocks (rows : List Term) : List (List Term) := splitRows (splitNeutral (merge rows))

def reduce (cap : Nat) (q : Query) : Option Query :=
  reducePriced (priced cap (preparedBlocks q.1)) q.2

theorem reduce_exact (cap : Nat) (q : Query) :
    (∃ residual, reduce cap q = some residual ∧ within residual.1 residual.2) ↔ within q.1 q.2 := by
  have same : within (preparedBlocks q.1).flatten q.2 ↔ within q.1 q.2 := by
    simp only [within,preparedBlocks,split_rows_exact,split_neutral_exact,merge_preserves_score]
  have combined := (factor_exact cap (preparedBlocks q.1) q.2 (split_rows_separate _)).symm.trans same
  refine Iff.trans ?_ combined
  by_cases pay : spent (priced cap (preparedBlocks q.1)) ≤ q.2
  · simp [reduce,reducePriced,pay]
  · simp [reduce,reducePriced,pay]

def conclude : Option Query → Option Bool
  | none => some false
  | some q => if q.1.isEmpty then some true else none

def solve (cap : Nat) (q : Query) : Option Bool := conclude (reduce cap q)

theorem residue_empty_of_located (cap : Nat) (parts : List (List Term))
    (ready : ∀ p ∈ parts, (Pins.locate cap p).isSome = true) : residue (priced cap parts) = [] := by
  induction parts with
  | nil => rfl
  | cons p tail ih =>
    have head := ready p List.mem_cons_self
    have empty := ih fun t ht => ready t (List.mem_cons_of_mem _ ht)
    have ok : (Pins.localPrice cap p).isNone = false := by
      cases h : Pins.localPrice cap p with
      | none => rw [(Pins.local_price_missing _ _).mp h] at head; contradiction
      | some n => rfl
    simpa [priced,residue,ok] using empty

theorem solve_total_of_located (cap : Nat) (q : Query)
    (ready : ∀ p ∈ preparedBlocks q.1, (Pins.locate cap p).isSome = true) :
    ∃ b, solve cap q = some b := by
  have empty := residue_empty_of_located cap (preparedBlocks q.1) ready
  by_cases fit : spent (priced cap (preparedBlocks q.1)) ≤ q.2
  · exact ⟨true,by simp [solve,reduce,reducePriced,conclude,fit,empty]⟩
  · exact ⟨false,by simp [solve,reduce,reducePriced,conclude,fit]⟩

theorem solve_exact {cap : Nat} {q : Query} {b : Bool} (found : solve cap q = some b) :
    b = true ↔ within q.1 q.2 := by
  rw [← reduce_exact cap q]
  cases h : reduce cap q with
  | none => simpa [solve,h,conclude] using found.symm
  | some residual =>
    rcases residual with ⟨rows,k⟩
    cases rows with
    | nil =>
      have yes : b = true := by simpa [solve,h,conclude] using found.symm
      simp [yes,within,score]
    | cons r tail => simp [solve,h,conclude] at found

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Factor
