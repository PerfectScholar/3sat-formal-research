import ResidualNAEQuadraticTwoSumBlocks

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum

open TernaryProfile (Spin)
open DensePairs.SoftLock.PairBand (endpoints)

set_option maxHeartbeats 1700000

private theorem offer_congr {es : List Coupling} {l : Layout} {b : Block} {x y : Key → Spin}
    (h : ∀ p ∈ keys b, x p = y p) : localOffer es l x b = localOffer es l y b := by
  have sum (f : Key → Spin → Int) :
      ((keys b).map fun p => f p (x p)).sum = ((keys b).map fun p => f p (y p)).sum :=
    congrArg List.sum (List.map_congr_left (fun p hp => by rw [h p hp]))
  unfold localOffer totals diagonalCost
  rw [sum (fun p s => (lane l p (TernaryProfile.signed s)).1),
    sum (fun p s => (lane l p (TernaryProfile.signed s)).2),
    sum (fun p s => (penalty es p-rate l p p)*(TernaryProfile.signed s)^2)]
  unfold pairSum correction
  have bond : ((pairs (keys b)).map fun p => 2*(bias es p.1 p.2-rate l p.1 p.2)*
      TernaryProfile.signed (x p.1)*TernaryProfile.signed (x p.2)).sum =
    ((pairs (keys b)).map fun p => 2*(bias es p.1 p.2-rate l p.1 p.2)*
      TernaryProfile.signed (y p.1)*TernaryProfile.signed (y p.2)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    obtain ⟨left,right⟩ := pair_members hp
    rw [h _ left,h _ right]
  rw [bond]

private theorem assemble_congr {es : List Coupling} {l : Layout} {bs : List Block} {x y : Key → Spin}
    (h : ∀ p ∈ vertices bs, x p = y p) : assemble es l x bs = assemble es l y bs := by
  unfold assemble
  rw [show bs.map (localOffer es l x) = bs.map (localOffer es l y) from
    List.map_congr_left (fun b hb => offer_congr (fun p hp => h p (List.mem_flatMap.mpr ⟨b,hb,hp⟩)))]

private theorem alphabet_has (s : Spin) : s ∈ alphabet := by fin_cases s <;> decide

private theorem menu_has {es : List Coupling} {l : Layout} {b : Block} (nd : (keys b).Nodup)
    (z : Key → Spin) : localOffer es l z b ∈ menu es l b := by
  refine List.mem_flatMap.mpr ⟨z b.1,alphabet_has _,?_⟩
  cases b with
  | mk p q =>
    cases q with
    | none =>
      refine List.mem_map.mpr ⟨0,by simp,offer_congr ?_⟩
      intro x hx
      have eq : x = p := by simpa [keys] using hx
      subst x
      simp [put]
    | some q =>
      refine List.mem_map.mpr ⟨z q,by simpa using alphabet_has (z q),offer_congr ?_⟩
      have ne : q ≠ p := by exact Ne.symm (by simpa [keys] using nd : p ≠ q)
      intro x hx
      have eq : x = p ∨ x = q := by simpa [keys] using hx
      rcases eq with rfl | rfl <;> simp [put,ne]

private theorem menu_made {es : List Coupling} {l : Layout} {b : Block} {o : Offer}
    (h : o ∈ menu es l b) : ∃ z, localOffer es l z b = o := by
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨y,_,eq⟩ := List.mem_map.mp hx
  exact ⟨put b x y,eq⟩

private theorem single_lane (l : Layout) (p : Key) (s : Spin) : InBox 1 (lane l p (TernaryProfile.signed s)) := by
  cases h : l.1.contains p <;> simp only [lane,h,Bool.false_eq_true,ite_false,ite_true] <;>
    fin_cases s <;> norm_num [InBox,TernaryProfile.signed]

private theorem menu_box {es : List Coupling} {l : Layout} {b : Block} {o : Offer}
    (h : o ∈ menu es l b) : InBox 2 o.1 := by
  obtain ⟨z,rfl⟩ := menu_made h
  obtain ⟨p,q⟩ := b
  cases q with
  | none =>
    have ⟨a,b,c,d⟩ := single_lane l p (z p)
    change InBox 2 (totals l z [p])
    simp only [totals,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,InBox]
    omega
  | some q =>
    have two := box_add (single_lane l p (z p)) (single_lane l q (z q))
    simpa [localOffer,keys,totals,add] using two

private theorem restore_profile {es : List Coupling} {l : Layout} {bs : List Block}
    (nd : (vertices bs).Nodup) (z : Key → Spin) :
    Select (bs.map (menu es l)) (assemble es l z bs).1 (assemble es l z bs).2 := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    have parts := List.nodup_append'.mp (show (keys b++vertices bs).Nodup from nd)
    exact .cons (menu_has parts.1 z) (ih parts.2.1)

theorem profile_assembles {es : List Coupling} {l : Layout} {bs : List Block} {u : Coord} {v : Int}
    (nd : (vertices bs).Nodup) (h : Select (bs.map (menu es l)) u v) :
    ∃ z, assemble es l z bs = (u,v) := by
  induction bs generalizing u v with
  | nil => cases h; exact ⟨fun _ => 0,rfl⟩
  | cons b bs ih =>
    have parts := List.nodup_append'.mp (show (keys b++vertices bs).Nodup from nd)
    cases h with
    | @cons _ _ o u v h₁ h₂ =>
      obtain ⟨x,left⟩ := menu_made h₁
      obtain ⟨y,right⟩ := ih parts.2.1 h₂
      let z (p : Key) := if p ∈ keys b then x p else y p
      have eqLeft : localOffer es l z b = o :=
        (offer_congr (fun _ hp => ite_eq_left hp)).trans left
      have eqRight : assemble es l z bs = (u,v) :=
        (assemble_congr (fun p hp => ite_eq_right (fun h => List.disjoint_left.mp parts.2.2 h hp))).trans right
      exact ⟨z,by
        change (add (localOffer es l z b).1 (assemble es l z bs).1,
          (localOffer es l z b).2 + (assemble es l z bs).2) = _
        rw [eqLeft,eqRight]⟩

def compiled (es : List Coupling) (l : Layout) (bs : List Block) : Profile :=
  table (grid (2*bs.length)) (bs.map (menu es l))

def reaches (es : List Coupling) (l : Layout) (bs : List Block) (t : Int) : Bool :=
  (compiled es l bs).any fun row =>
    row.2.elim false (fun cost => decide (core l row.1+cost ≤ t))

theorem reaches_iff {es : List Coupling} {l : Layout} {bs : List Block}
    (nd : (vertices bs).Nodup) (t : Int) :
    reaches es l bs t = true ↔ ∃ z,
      let a := assemble es l z bs
      core l a.1+a.2 ≤ t := by
  constructor
  · intro h
    obtain ⟨⟨u,c⟩,seen,bound⟩ := List.any_eq_true.mp h
    cases c with
    | none => cases bound
    | some v =>
      obtain ⟨z,eq⟩ := profile_assembles nd (table_attained (table_row_lookup seen))
      exact ⟨z,by simpa [eq] using (of_decide_eq_true bound : core l u+v ≤ t)⟩
  · rintro ⟨z,h⟩
    let a := assemble es l z bs
    have source := restore_profile (es := es) (l := l) nd z
    obtain ⟨low,seen,price⟩ := table_dominates (n := 2*bs.length) source
      (fun m hm o ho => by
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
        exact menu_box ho) (by simp)
    change core l a.1 + a.2 ≤ t at h
    have price' : low ≤ a.2 := price
    have total : core l a.1+low ≤ t := by omega
    exact List.any_eq_true.mpr ⟨(a.1,some low),lookup_some seen,decide_eq_true total⟩

theorem compiled_rows (es : List Coupling) (l : Layout) (bs : List Block) :
    (compiled es l bs).length ≤ (4*bs.length+1)^2 := by
  have baseBound := table_rows (grid (2*bs.length)) (bs.map (menu es l))
  unfold compiled
  rw [grid_size] at baseBound
  rw [show 4*bs.length = 2*(2*bs.length) by omega]
  have pos : 0 < (2*(2*bs.length)+1)^2 := pow_pos (by omega) _
  exact baseBound.trans (max_le (by omega) le_rfl)

private theorem sum_as_energy {es : List Coupling} {l : Layout} {bs : List Block}
    (sep : Separated es l bs) (z : Key → Spin) (a : Nat → Bool)
    (read : ∀ p ∈ vertices bs, TernaryProfile.signed (z p) = difference a p) :
    core l (assemble es l z bs).1+(assemble es l z bs).2 = defectEnergy es (vertices bs) a := by
  rw [assemble_energy sep]
  unfold defectEnergy pairSum
  have unary : ((vertices bs).map fun p => penalty es p*(TernaryProfile.signed (z p))^2) =
      (vertices bs).map (fun p => -2*lock es p*(difference a p)^2) :=
    List.map_congr_left (fun p hp => by rw [read p hp]; rfl)
  have bond : ((pairs (vertices bs)).map fun pq => 2*bias es pq.1 pq.2*TernaryProfile.signed (z pq.1)*TernaryProfile.signed (z pq.2)) =
      (pairs (vertices bs)).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2) :=
    List.map_congr_left (fun pq hp => by rw [read _ (pair_members hp).1,read _ (pair_members hp).2])
  rw [unary,bond]

theorem reaches_exact {es : List Coupling} {l : Layout} {bs : List Block}
    (nd : (endpoints (vertices bs)).Nodup) (sep : Separated es l bs) (t : Int) :
    reaches es l bs t = true ↔ ∃ a, defectEnergy es (vertices bs) a ≤ t := by
  rw [reaches_iff (roster_nodup nd)]
  constructor
  · rintro ⟨z,h⟩
    let jobs := (vertices bs).map fun p => (p,z p)
    have clean : (endpoints (jobs.map Prod.fst)).Nodup := by
      simpa [jobs,List.map_map,Function.comp_def] using nd
    let witness := ExceptionSet.Joint.override jobs (fun _ => false)
    have read (p : Key) (hp : p ∈ vertices bs) : TernaryProfile.signed (z p) = difference witness p :=
      (ExceptionSet.Joint.override_read clean (List.mem_map_of_mem hp) _).symm
    exact ⟨witness,(sum_as_energy sep z witness read) ▸ h⟩
  · rintro ⟨a,h⟩
    let z := fun p => TernaryProfile.toSpin (difference a p)
    have read (p : Key) (_ : p ∈ vertices bs) : TernaryProfile.signed (z p) = difference a p := by
      rcases difference_values a p with eq | eq | eq <;> norm_num [z,TernaryProfile.toSpin,TernaryProfile.signed,eq]
    exact ⟨z,by dsimp only; rwa [sum_as_energy sep z a read]⟩

#print axioms profile_assembles
#print axioms compiled_rows
#print axioms reaches_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum
