import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmRootBound

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
open scoped BigOperators

set_option maxHeartbeats 3500000

def extendValues (w : Int) (xs : List Int) : List Int :=
  (xs++xs.map (fun x => x+w)++xs.map (fun x => x-w)).dedup

def fieldValues : List Int → List Int
  | [] => [0]
  | w::ws => extendValues w (fieldValues ws)

def fieldLimit (ws : List Int) : Nat := (ws.map Int.natAbs).sum

theorem extend_values_mem (w : Int) (xs : List Int) (z : Int) :
    z ∈ extendValues w xs ↔ ∃ x ∈ xs, z=x ∨ z=x+w ∨ z=x-w := by
  simp only [extendValues,List.mem_dedup,List.mem_append,List.mem_map]
  constructor
  · rintro ((seen | ⟨x,h,rfl⟩) | ⟨x,h,rfl⟩)
    · exact ⟨z,seen,Or.inl rfl⟩
    · exact ⟨x,h,Or.inr (Or.inl rfl)⟩
    · exact ⟨x,h,Or.inr (Or.inr rfl)⟩
  · rintro ⟨x,h,rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨x,h,rfl⟩)
    · exact Or.inr ⟨x,h,rfl⟩

theorem values_nodup (ws : List Int) : (fieldValues ws).Nodup := by
  cases ws with
  | nil => simp [fieldValues]
  | cons w ws => exact List.nodup_dedup _

theorem extend_nodup (w : Int) (xs : List Int) : (extendValues w xs).Nodup := List.nodup_dedup _

theorem extend_length (w : Int) {xs : List Int} (unique : xs.Nodup) : xs.length ≤ (extendValues w xs).length := by
  have sub : xs.toFinset ⊆ (extendValues w xs).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr ((extend_values_mem w xs x).mpr ⟨x,List.mem_toFinset.mp hx,Or.inl rfl⟩)
  have count := Finset.card_le_card sub
  rwa [List.toFinset_card_of_nodup unique,List.toFinset_card_of_nodup (extend_nodup w xs)] at count

theorem values_bound (ws : List Int) {z : Int} (h : z ∈ fieldValues ws) : z.natAbs ≤ fieldLimit ws := by
  induction ws generalizing z with
  | nil => simpa [fieldValues,fieldLimit] using h
  | cons w ws ih =>
    obtain ⟨x,hx,eq⟩ := (extend_values_mem w (fieldValues ws) z).mp h
    have bound := ih hx
    change z.natAbs ≤ w.natAbs+fieldLimit ws
    rcases eq with rfl | rfl | rfl
    · omega
    · have tri := Int.natAbs_add_le x w
      omega
    · have tri := Int.natAbs_add_le x (-w)
      rw [Int.natAbs_neg,← sub_eq_add_neg] at tri
      omega

theorem limit_in_values (ws : List Int) : (fieldLimit ws:Int) ∈ fieldValues ws := by
  induction ws with
  | nil => simp [fieldLimit,fieldValues]
  | cons w ws ih =>
    apply (extend_values_mem w (fieldValues ws) _).mpr
    refine ⟨(fieldLimit ws:Int),ih,?_⟩
    simp only [fieldLimit,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    by_cases h : 0 ≤ w
    · right; left
      rw [Int.ofNat_natAbs_of_nonneg h]
      ring
    · right; right
      rw [← Int.natAbs_neg w,Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ -w)]
      ring

theorem actual_field_values (bs : Charges) (s : Nat → Int) (valid : Ternary s) :
    fieldRows bs s ∈ fieldValues (bs.map Prod.snd) := by
  induction bs with
  | nil => simp [fieldRows,fieldValues]
  | cons d bs ih =>
    apply (extend_values_mem d.2 (fieldValues (bs.map Prod.snd)) _).mpr
    refine ⟨fieldRows bs s,ih,?_⟩
    simp only [fieldRows,List.map_cons,List.sum_cons]
    rcases valid d.1 with h | h | h <;> rw [h] <;> simp <;> omega

theorem values_realized (bs : Charges) (distinct : (bs.map Prod.fst).Nodup) {z : Int}
    (h : z ∈ fieldValues (bs.map Prod.snd)) :
    ∃ s : Nat → Int, Ternary s ∧ fieldRows bs s=z := by
  induction bs generalizing z with
  | nil =>
    have e : z=0 := by simpa [fieldValues] using h
    exact ⟨fun _ => 0,by intro _; simp,by simp [fieldRows,e]⟩
  | cons d bs ih =>
    have nd := List.nodup_cons.mp distinct
    obtain ⟨x,hx,eq⟩ := (extend_values_mem d.2 (fieldValues (bs.map Prod.snd)) z).mp h
    obtain ⟨s,valid,paid⟩ := ih nd.2 hx
    have preserves (v : Int) : fieldRows bs (updateSpin s d.1 v)=x := by
      unfold fieldRows at paid ⊢
      rw [← paid]
      congr 1
      apply List.map_congr_left
      intro r hr
      have off : r.1 ≠ d.1 := by
        intro same
        exact nd.1 (same ▸ List.mem_map_of_mem hr)
      simp [updateSpin,off]
    have read (v : Int) : fieldRows (d::bs) (updateSpin s d.1 v)=d.2*v+x := by
      have h := preserves v
      simp only [fieldRows,List.map_cons,List.sum_cons,updateSpin,ite_true]
      change _ + fieldRows bs (updateSpin s d.1 v)=_
      rw [h]
    rcases eq with rfl | rfl | rfl
    · exact ⟨updateSpin s d.1 0,update_ternary valid (by simp [SpinValue]),by rw [read]; ring⟩
    · exact ⟨updateSpin s d.1 1,update_ternary valid (by simp [SpinValue]),by rw [read]; ring⟩
    · exact ⟨updateSpin s d.1 (-1),update_ternary valid (by simp [SpinValue]),by rw [read]; ring⟩

def cappedExtend (cap : Nat) (w : Int) : Option (List Int) → Option (List Int)
  | none => none
  | some xs => let ys := extendValues w xs
               if ys.length ≤ cap then some ys else none

def cappedValues (cap : Nat) : List Int → Option (List Int)
  | [] => if 1 ≤ cap then some [0] else none
  | w::ws => cappedExtend cap w (cappedValues cap ws)

theorem capped_values_exact (cap : Nat) (ws : List Int) :
    cappedValues cap ws = if (fieldValues ws).length ≤ cap then some (fieldValues ws) else none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [cappedValues,ih]
    by_cases h : (fieldValues ws).length ≤ cap
    · simp [h,cappedExtend,fieldValues]
      rfl
    · have len := extend_length w (values_nodup ws)
      have too : ¬ (extendValues w (fieldValues ws)).length ≤ cap := by omega
      simp [h,cappedExtend,fieldValues,too]

theorem profile_nonpositive (rs : Ramps) (k : Nat) : profile rs k ≤ 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h := min_le_left 0 ((r.1:Int)-(k:Int))
    have term := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (r.2:Int) by omega) h
    simp only [profile,List.map_cons,List.sum_cons,rampValue] at ih ⊢
    omega

theorem profile_antitone (rs : Ramps) {a b : Nat} (ab : a ≤ b) : profile rs b ≤ profile rs a := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h : rampValue r.1 b ≤ rampValue r.1 a := by
      unfold rampValue
      omega
    have prod := mul_le_mul_of_nonneg_left h (show 0 ≤ (r.2:Int) by omega)
    simp only [profile,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem signed_root_count {rs : Ramps} {den num : Int} (positive : 0 < num) {ks : Finset Int}
    (fits : ∀ k ∈ ks, FitsSquare rs den num k.natAbs) : ks.card ≤ 4*(rs.length+1) := by
  let image := ks.image Int.natAbs
  have magFits : ∀ k ∈ image, FitsSquare rs den num k := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
    exact fits x hx
  have magBound := square_root_count positive magFits
  have fiber (k : Nat) : (ks.filter (fun x => x.natAbs=k)).card ≤ 2 := by
    have sub : ks.filter (fun x => x.natAbs=k) ⊆ ({(k:Int),-(k:Int)} : Finset Int) := by
      intro x hx
      have h := (Finset.mem_filter.mp hx).2
      by_cases pos : 0 ≤ x
      · have eq : x=(k:Int) := by rw [← h,Int.ofNat_natAbs_of_nonneg pos]
        simp [eq]
      · have eq : x= -(k:Int) := by rw [← h,← Int.natAbs_neg x,Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ -x),neg_neg]
        simp [eq]
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  have split := Finset.card_eq_sum_card_fiberwise (s := ks) (t := image) (f := Int.natAbs)
    (fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  rw [split]
  calc
    _ ≤ ∑ _i ∈ image, 2 := Finset.sum_le_sum (fun i _ => fiber i)
    _ = 2*image.card := by simp [Nat.mul_comm]
    _ ≤ 4*(rs.length+1) := by omega

#print axioms actual_field_values
#print axioms values_realized
#print axioms capped_values_exact
#print axioms signed_root_count

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

