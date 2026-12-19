import ResidualNAEQuadraticCliquePairBandEntry
import ResidualNAEQuadraticCliqueDensePairsSoftBudget

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

open Recover

set_option maxHeartbeats 2800000

def relabel (f : Nat → Nat) (e : Energy) : Energy :=
  (e.1,e.2.map (fun r => (edge (f r.1.1) (f r.1.2),r.2)))

theorem relabel_cost (f : Nat → Nat) (e : Energy) (a : Nat → Bool) :
    energyCost a (relabel f e).2 = energyCost (a ∘ f) e.2 := by
  simp only [energyCost,relabel,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  change (r.2 : ℚ)*product a (edge (f r.1.1) (f r.1.2)) =
    (r.2 : ℚ)*product (a ∘ f) r.1
  exact congrArg (fun z : ℚ => (r.2 : ℚ)*z) (edge_value a (f r.1.1) (f r.1.2))

theorem relabel_feasible {f : Nat → Nat} (inj : Function.Injective f) (e : Energy) :
    Iteration.Feasible (relabel f e) ↔ Iteration.Feasible e := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a ∘ f,(relabel_cost f e a) ▸ h⟩
  · rintro ⟨a,h⟩
    let b := a ∘ Function.invFun f
    have eq : b ∘ f = a := by
      funext x
      exact congrArg a (Function.leftInverse_invFun inj x)
    refine ⟨b,?_⟩
    rw [relabel_cost,eq]
    exact h

theorem relabel_canonical {e : Energy} {f : Nat → Nat} (inj : Function.Injective f)
    (clean : Fixed.Canonical e.2) : Fixed.Canonical (relabel f e).2 := by
  refine ⟨?_,?_⟩
  · let code := fun p : Key => edge (f p.1) (f p.2)
    have one (p : Key) (seen : p ∈ e.2.map Prod.fst) : p.1 < p.2 := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
      exact (clean.2 r hr).1
    have nodup := clean.1.map_on (f := code) (fun p hp q hq eq => by
      rcases (edge_matches _ _ _ _).mp eq with both | reversed
      · exact Prod.ext (inj both.1) (inj both.2)
      · have a := inj reversed.1
        have b := inj reversed.2
        have left := one p hp
        have right := one q hq
        omega)
    simpa only [relabel,List.map_map,Function.comp_def,code] using nodup
  · intro r used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    have ⟨order,nonzero⟩ := clean.2 s hs
    have off : f s.1.1 ≠ f s.1.2 := fun h => order.ne (inj h)
    refine ⟨?_,nonzero⟩
    unfold edge
    split <;> dsimp only <;> omega

private theorem max_abs_pad (e : Energy) :
    ((pad e).2.map (fun r => r.2.natAbs)).foldl max 0 =
      (strength (Budget.normalize e).2).natAbs := by
  let rows := (pad e).2.map (fun r => r.2.natAbs)
  let m := strength (Budget.normalize e).2
  have pos : 0 < m := by
    have known := magnitude_positive (Budget.normalize e).2
    change 0 < 9*magnitude (Budget.normalize e).2
    omega
  have one : (0 : Nat) ∈ owners (Budget.normalize e).2 :=
    List.mem_append_left _ (List.mem_range.mpr (by decide))
  have big : m.natAbs ∈ rows := by
    have row := locked_weight e one
    exact List.mem_map.mpr ⟨_,row,Int.natAbs_neg _⟩
  have upper : ∀ x ∈ rows, x ≤ m.natAbs := by
    intro x h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have le : (r.2.natAbs : Int) ≤ m := every_edge_bound e hr
    rw [← Int.natAbs_of_nonneg pos.le] at le
    exact_mod_cast le
  change rows.foldl max 0 = _
  rw [List.foldl_max,zero_max]
  apply Nat.le_antisymm _ (List.le_max?_getD_of_mem (k := 0) big)
  cases hit : rows.max? with
  | none => simp
  | some v => exact upper v (List.max?_mem hit)

theorem scale_pad (e : Energy) : scale (pad e).2 = magnitude (Budget.normalize e).2 := by
  rw [scale,max_abs_pad,strength,Int.natAbs_mul]
  have pos := magnitude_positive (Budget.normalize e).2
  rw [show (9 : Int).natAbs = 9 from rfl]
  have div : 9*(magnitude (Budget.normalize e).2).natAbs / 9 =
      (magnitude (Budget.normalize e).2).natAbs := by omega
  rw [div,Int.natAbs_of_nonneg pos.le]

theorem lock_candidates_pad (e : Energy) {p : Key} : p ∈ lockCandidates (scale (pad e).2) (pad e).2 ↔
    ∃ u ∈ owners (Budget.normalize e).2, p = (anchor u,mate u) := by
  let c := Budget.normalize e
  have clean : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _
  have kp : 0 < magnitude c.2 := magnitude_positive _
  rw [scale_pad]
  constructor
  · intro used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨present,weight⟩ := List.mem_filter.mp hr
    have w := beq_iff_eq.mp weight
    have order := (clean.2 r present).1
    have liveLeft : r.1.1 ∈ liveNames (pad e).2 := Iteration.live_hit.mpr ⟨r,present,.inl rfl⟩
    have liveRight : r.1.2 ∈ liveNames (pad e).2 := Iteration.live_hit.mpr ⟨r,present,.inr rfl⟩
    have key : edge r.1.1 r.1.2 = r.1 := by simp [edge,order.le]
    have found := Recover.find_key (key := Prod.fst) clean.1 present
    have read : TwoClasses.lookupWeight (pad e).2 r.1.1 r.1.2 = r.2 := by
      simp [TwoClasses.lookupWeight,key,found]
    have pairOwner : r.1.1/2 = r.1.2/2 := by
      by_contra off
      have smaller := above_order_floor e off liveLeft liveRight
      rw [read,w,abs_neg,abs_of_pos (show 0 < 9*magnitude (Budget.normalize e).2 by positivity)] at smaller
      change 9*magnitude c.2 < 2*magnitude c.2 at smaller
      omega
    refine ⟨r.1.1/2,DensePairs.pad_live.mp (live_eq.mp liveLeft),?_⟩
    have left := point_cases r.1.1
    have right := point_cases r.1.2
    rw [← pairOwner] at right
    unfold anchor mate at left right ⊢
    apply Prod.ext
    · rcases left with l | l <;> rcases right with r | r <;> omega
    · rcases left with l | l <;> rcases right with r | r <;> omega
  · rintro ⟨u,hu,rfl⟩
    have h := locked_weight e hu
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,beq_iff_eq.mpr rfl⟩,rfl⟩

theorem lock_candidates_relabel (f : Nat → Nat) (e : Energy) {p : Key} :
    p ∈ lockCandidates (scale (relabel f (pad e)).2) (relabel f (pad e)).2 ↔
      ∃ u ∈ owners (Budget.normalize e).2, p = edge (f (anchor u)) (f (mate u)) := by
  have eq : scale (relabel f (pad e)).2 = scale (pad e).2 := by
    simp only [scale,relabel,List.map_map,Function.comp_def]
  rw [eq]
  have rows : lockCandidates (scale (pad e).2) (relabel f (pad e)).2 =
      (lockCandidates (scale (pad e).2) (pad e).2).map (fun q => edge (f q.1) (f q.2)) := by
    simp only [lockCandidates,relabel,List.filter_map,List.map_map,Function.comp_def]
  rw [rows,List.mem_map]
  constructor
  · rintro ⟨q,used,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (lock_candidates_pad e).mp used
    exact ⟨u,hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,(lock_candidates_pad e).mpr ⟨u,hu,rfl⟩,rfl⟩

def pivotSign {α : Type} (s : α → α → Bool) (r p q : α) : Bool := (s r p ^^ s r q) ^^ s p q

theorem outside_pivot_sign {α : Type} (mark flip : α → Bool) (s : α → α → Bool)
    (r : α) (outside : mark r = false) (diag : s r r = false)
    (rule : ∀ {x y}, x ≠ y → s x y = ((mark x && mark y) ^^ (flip x ^^ flip y)))
    {p q : α} (off : p ≠ q) : pivotSign s r p q = (mark p && mark q) := by
  have incident (x : α) : s r x = (flip r ^^ flip x) := by
    by_cases same : r = x
    · subst x
      simp [diag]
    · simp only [rule same,outside,Bool.false_and,Bool.false_xor]
  rw [pivotSign,incident,incident,rule off]
  cases flip r <;> cases flip p <;> cases flip q <;> cases mark p <;> cases mark q <;> rfl

theorem outside_pivot_band {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (mark : α → Bool) (s : α → α → Bool) (r : α)
    (signs : ∀ {p q}, p ≠ q → pivotSign s r p q = (mark p && mark q))
    (partners : ∀ p ∈ xs, mark p = true → ∃ q ∈ xs, p ≠ q ∧ mark q = true) :
    xs.filter (fun p => xs.any (fun q => (p != q) && pivotSign s r p q)) = xs.filter mark := by
  apply List.filter_congr
  intro p used
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q,_,hit⟩
    have ⟨off,sign⟩ := Bool.and_eq_true_iff.mp hit
    rw [signs (bne_iff_ne.mp off)] at sign
    exact (Bool.and_eq_true_iff.mp sign).1
  · intro h
    obtain ⟨q,hq,off,b⟩ := partners p used h
    exact ⟨q,hq,Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr off,by simp [signs off,h,b]⟩⟩

theorem polarity_of_small_change {k delta : Int} (small : -k < delta ∧ delta < k) (sign : Bool) :
    decide ((if sign then -k else k) + delta < 0) = sign := by
  cases sign with
  | false =>
    exact decide_eq_false (by simp only [Bool.false_eq_true,ite_false]; omega)
  | true =>
    exact decide_eq_true (by simp only [ite_true]; omega)

theorem align_sign (rows : List Coupling) (r p q : Key)
    (toggles : ∀ i j : Bool, negative rows (if i then (p.2,p.1) else p)
      (if j then (q.2,q.1) else q) = (negative rows p q ^^ (i ^^ j))) :
    negative rows (align rows r p) (align rows r q) = pivotSign (negative rows) r p q := by
  rw [align,align,toggles,pivotSign,Bool.xor_comm]

theorem relabel_lookup {f : Nat → Nat} (inj : Function.Injective f)
    {e : Energy} (clean : Fixed.Canonical e.2) (u v : Nat) :
    TwoClasses.lookupWeight (relabel f e).2 (f u) (f v) = TwoClasses.lookupWeight e.2 u v := by
  have matchKeys (a b : Nat) :
      edge (f a) (f b) = edge (f u) (f v) ↔ edge a b = edge u v := by
    rw [edge_matches,edge_matches]
    simp only [inj.eq_iff]
  have find :
      e.2.find? (fun r => edge (f r.1.1) (f r.1.2) == edge (f u) (f v)) =
        e.2.find? (fun r => r.1 == edge u v) := by
    apply List.find?_congr
    intro r hr
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,matchKeys]
    have key : edge r.1.1 r.1.2 = r.1 := by simp [edge,(clean.2 r hr).1.le]
    rw [key]
  simp only [TwoClasses.lookupWeight,relabel,List.find?_map,Option.map_map,Function.comp_def,find]

theorem padded_cross_polarity (e : Energy) {u v : Nat} (off : u ≠ v)
    (hu : u ∈ owners (Budget.normalize e).2) (hv : v ∈ owners (Budget.normalize e).2) (b c : Bool) :
    decide (TwoClasses.lookupWeight (pad e).2 (point u b) (point v c) < 0) =
      ((signBand u && signBand v) ^^ (b ^^ c)) := by
  let es := (Budget.normalize e).2
  let k := magnitude es
  let x := point u b
  let y := point v c
  have xOwner : x/2 = u := by cases b <;> simp [x,point]
  have yOwner : y/2 = v := by cases c <;> simp [y,point]
  have apart : x/2 ≠ y/2 := by simpa only [xOwner,yOwner] using off
  have different : x ≠ y := fun h => apart (congrArg (· / 2) h)
  let d := keySum (es.map sourceRow) (edge x y)
  have mass : Budget.edgeMass (es.map sourceRow) = Budget.edgeMass es := by
    simp only [Budget.edgeMass,List.map_map]
    rfl
  have ⟨lo,hi⟩ := key_bound (es.map sourceRow) (edge x y)
  rw [mass] at lo hi
  have small : -k < d ∧ d < k := by
    change -(1+(Budget.edgeMass es : Int)) < d ∧ d < 1+(Budget.edgeMass es : Int)
    change -(Budget.edgeMass es : Int) ≤ d at lo
    change d ≤ (Budget.edgeMass es : Int) at hi
    omega
  have weight := padded_weight (Fixed.normalize_canonical e) different
    (show x/2 ∈ owners es from xOwner.symm ▸ hu) (show y/2 ∈ owners es from yOwner.symm ▸ hv)
  have no : ¬ (x/2 = y/2 ∧ x/2 ∈ owners es) := fun hit => apart hit.1
  change decide (TwoClasses.lookupWeight (pad e).2 x y < 0) = _
  rw [weight_eq e different,ite_eq_right no]
  change decide (TwoClasses.lookupWeight (Budget.normalize (DensePairs.raw (Budget.normalize e))).2 x y < 0) = _
  rw [weight,ite_eq_right apart]
  change decide (neutralWeight k x y + d < 0) = _
  have signs : neutralWeight k x y = if (signBand u && signBand v) ^^ (b ^^ c) then -k else k := by
    cases h : signBand u <;> cases j : signBand v <;> cases b <;> cases c <;>
      simp [neutralWeight,DensePairs.bandWeight,x,y,point,h,j]
  rw [signs]
  exact polarity_of_small_change small _

#print axioms relabel_canonical
#print axioms scale_pad
#print axioms lock_candidates_relabel
#print axioms outside_pivot_sign
#print axioms outside_pivot_band
#print axioms polarity_of_small_change
#print axioms align_sign
#print axioms relabel_lookup
#print axioms padded_cross_polarity
#print axioms relabel_feasible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
