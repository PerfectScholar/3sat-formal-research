import ResidualNAEQuadraticCliqueParityQuotient

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient

open Iteration (Feasible)

set_option maxHeartbeats 4500000

abbrev Block := List Nat × Int
abbrev Blocks := List Block

def rep (b : Block) : Nat := b.1.headD 0

def oddNames (xs : List Nat) : List Nat :=
  if xs.length % 2 = 0 then [] else [xs.headD 0]

def total (a : Nat → Bool) (xs : List Nat) : Int := TwoClasses.centered xs.length (xs.countP a)

theorem cast_total (a : Nat → Bool) (xs : List Nat) : (total a xs : ℚ) = tally a xs :=
  (tally_count a xs).symm

def blockRows (names : Block → List Nat) (w : Block → Block → Int) : Blocks → List Coupling
  | [] => []
  | b :: bs => uniform (names b) b.2 ++
      bs.flatMap (fun c => TwoClasses.crossing (names b) (names c) (w b c)) ++
      blockRows names w bs

def offset (names : Block → List Nat) (bs : Blocks) : Int :=
  (bs.map fun b => b.2 * ((names b).length : Int)).sum

def credit (bs : Blocks) : Int :=
  (bs.map fun b => b.2 * ((b.1.length / 2 : Nat) : Int)).sum

private theorem offset_odd (bs : Blocks) :
    offset Prod.fst bs = offset (oddNames ∘ Prod.fst) bs + 2 * credit bs := by
  induction bs with
  | nil => simp [offset,credit]
  | cons b bs ih =>
    simp only [offset,credit,List.map_cons,List.sum_cons,Function.comp_apply] at ih ⊢
    have count : (b.1.length : Int) =
        (((oddNames b.1).length : Nat) : Int) + 2 * ((b.1.length / 2 : Nat) : Int) := by
      unfold oddNames
      split <;> simp only [List.length_nil,List.length_cons,Nat.cast_zero] <;> omega
    linear_combination ih + b.2 * count

private theorem append_cost (a : Nat → Bool) (es fs : List Coupling) :
    energyCost a (es ++ fs) = energyCost a es + energyCost a fs := by
  simp [energyCost]

private theorem cross_cost (names : Block → List Nat) (w : Block → Block → Int)
    (a : Nat → Bool) (b : Block) (bs : Blocks) :
    2 * energyCost a (bs.flatMap fun c => TwoClasses.crossing (names b) (names c) (w b c)) =
      (((bs.map fun c => 2*w b c*total a (names b)*total a (names c)).sum : Int) : ℚ) := by
  induction bs with
  | nil => simp [energyCost]
  | cons c bs ih =>
    simp only [List.flatMap_cons,append_cost,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,cast_total,mul_add]
    rw [TwoClasses.crossing_cost,ih]
    ring

theorem quadratic_cost (names : Block → List Nat) (w : Block → Block → Int) (a : Nat → Bool)
    (bs : Blocks) : 2 * energyCost a (blockRows names w bs) + (offset names bs : ℚ) =
      (quadratic w Prod.snd (total a ∘ names) bs : ℚ) := by
  induction bs with
  | nil => norm_num [blockRows,energyCost,offset,quadratic]
  | cons b bs ih =>
    simp only [blockRows,append_cost,offset,quadratic,List.map_cons,List.sum_cons,Function.comp_apply,
      Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,cast_total] at ih ⊢
    have inside := uniform_square a (names b) b.2
    have across := cross_cost names w a b bs
    linear_combination ih + inside + across

def chosen (sign : Block → Bool) (b : Block) : List Nat :=
  (if (oddNames b.1).isEmpty || !sign b then [] else oddNames b.1) ++
    b.1.tail.take (b.1.length / 2)

private theorem chosen_subset (sign : Block → Bool) (b : Block) : chosen sign b ⊆ b.1 := by
  rcases b with ⟨xs,w⟩
  cases xs with
  | nil => simp [chosen,oddNames]
  | cons x xs =>
    intro v seen
    simp only [chosen,List.mem_append] at seen
    rcases seen with first | rest
    · split at first
      · simp at first
      · simp only [oddNames,List.headD_cons] at first
        split at first
        · simp at first
        · simp_all
    · exact List.mem_cons_of_mem x (List.mem_of_mem_take rest)

def lift (bs : Blocks) (sign : Block → Bool) : Nat → Bool :=
  (bs.flatMap (chosen sign)).contains

private theorem lift_local {bs : Blocks} (distinct : (bs.flatMap Prod.fst).Nodup)
    (sign : Block → Bool) {b : Block} (seen : b ∈ bs) {v : Nat} (live : v ∈ b.1) :
    lift bs sign v = (chosen sign b).contains v := by
  induction bs with
  | nil => simp at seen
  | cons c bs ih =>
    obtain ⟨_,tail,apart⟩ := List.nodup_append'.mp (show (c.1 ++ bs.flatMap Prod.fst).Nodup from distinct)
    rcases List.mem_cons.mp seen with same | later
    · subst c
      have off : v ∉ bs.flatMap (chosen sign) := by
        intro h
        obtain ⟨d,hd,hv⟩ := List.mem_flatMap.mp h
        exact List.disjoint_left.mp apart live (List.mem_flatMap.mpr ⟨d,hd,chosen_subset sign d hv⟩)
      simp [lift,off]
    · have off : v ∉ chosen sign c := fun h =>
        List.disjoint_left.mp apart (chosen_subset sign c h) (List.mem_flatMap.mpr ⟨b,later,live⟩)
      have tailValue := ih tail later
      rw [← tailValue]
      simp [lift,off]

private theorem chosen_count (b : Block) (nd : b.1.Nodup) (sign : Block → Bool) :
    b.1.countP (chosen sign b).contains =
      b.1.length / 2 + if (oddNames b.1).isEmpty || !sign b then 0 else 1 := by
  rcases b with ⟨xs,w⟩
  cases xs with
  | nil => simp [chosen,oddNames]
  | cons x xs =>
    let k := (x::xs).length / 2
    have le : k ≤ xs.length := by simp only [k,List.length_cons]; omega
    have rest := TwoClasses.take_count xs (List.nodup_cons.mp nd).2 le
    have off : x ∉ xs.take k := fun h => (List.nodup_cons.mp nd).1 (List.mem_of_mem_take h)
    have filterHead : xs.filter (fun y => (x::xs.take k).contains y) = xs.filter (xs.take k).contains := by
      apply List.filter_congr
      intro y hy
      have ne : y ≠ x := fun h => (List.nodup_cons.mp nd).1 (h ▸ hy)
      simp [ne]
    simp only [chosen]
    split
    · change ((x::xs).countP (xs.take k).contains) = k+0
      rw [List.countP_eq_length_filter,List.filter_cons_of_neg]
      · simpa using rest
      · simpa using off
    · have odd : (x::xs).length % 2 ≠ 0 := by
        rename_i notEmpty
        intro h
        simp only [oddNames,h,↓reduceIte,List.isEmpty_nil,Bool.true_or,not_true_eq_false] at notEmpty
      have one : oddNames (x::xs) = [x] := by simp only [oddNames,odd,↓reduceIte,List.headD_cons]
      rw [one]
      change ((x::xs).countP (x::xs.take k).contains) = k+1
      simp [List.countP_eq_length_filter,filterHead,rest]

private theorem class_nodup {b : Block} {bs : Blocks} (seen : b ∈ bs)
    (distinct : (bs.flatMap Prod.fst).Nodup) : b.1.Nodup := by
  induction bs with
  | nil => simp at seen
  | cons c bs ih =>
    obtain ⟨head,tail,_⟩ := List.nodup_append'.mp (show (c.1 ++ bs.flatMap Prod.fst).Nodup from distinct)
    rcases List.mem_cons.mp seen with same | later
    · exact same ▸ head
    · exact ih later tail

private theorem lifted_total {bs : Blocks} (distinct : (bs.flatMap Prod.fst).Nodup) (sign : Block → Bool)
    {b : Block} (seen : b ∈ bs) :
    total (lift bs sign) b.1 =
      if b.1.length % 2 = 0 then 0 else if sign b then 1 else -1 := by
  have exactCount := chosen_count b (class_nodup seen distinct) sign
  have same : b.1.countP (lift bs sign) = b.1.countP (chosen sign b).contains := by
    simp only [List.countP_eq_length_filter]
    congr 1
    exact List.filter_congr (fun _ live => lift_local distinct sign seen live)
  unfold total TwoClasses.centered
  rw [same,exactCount]
  by_cases even : b.1.length % 2 = 0
  · simp only [even,↓reduceIte,oddNames,List.isEmpty_nil,Bool.true_or,Nat.add_zero]
    omega
  · cases sign b <;> simp [even,oddNames] <;> omega

private theorem odd_total (a : Nat → Bool) (b : Block) :
    total a (oddNames b.1) = if b.1.length % 2 = 0 then 0 else if a (rep b) then 1 else -1 := by
  by_cases even : b.1.length % 2 = 0
  · simp [total,TwoClasses.centered,oddNames,even]
  · cases h : a (rep b) <;> simp [rep] at h <;> norm_num [total,TwoClasses.centered,oddNames,rep,even,h]

private theorem lift_head {bs : Blocks} (distinct : (bs.flatMap Prod.fst).Nodup) (sign : Block → Bool)
    {b : Block} (seen : b ∈ bs) (odd : b.1.length % 2 ≠ 0) : lift bs sign (rep b) = sign b := by
  rcases b with ⟨xs,w⟩
  cases xs with
  | nil => simp at odd
  | cons x xs =>
    let b : Block := (x::xs,w)
    have localValue := lift_local distinct sign seen (show rep b ∈ b.1 by simp [b,rep])
    have off : x ∉ xs.take ((x::xs).length / 2) := fun h =>
      (List.nodup_cons.mp (class_nodup seen distinct)).1 (List.mem_of_mem_take h)
    change lift bs sign (rep b) = sign b
    rw [localValue]
    change (chosen sign b).contains x = sign b
    change (x::xs).length % 2 ≠ 0 at odd
    have parity : (xs.length+1)%2 = 1 := by simpa only [List.length_cons] using (show (x::xs).length%2 = 1 by omega)
    have off' : x ∉ xs.take ((xs.length+1)/2) := off
    cases h : sign b
    · simpa [chosen,b,oddNames,h] using off'
    · simp [chosen,b,oddNames,h,parity]

private theorem lift_matches {bs : Blocks} (distinct : (bs.flatMap Prod.fst).Nodup) (sign : Block → Bool)
    {b : Block} (seen : b ∈ bs) : total (lift bs sign) b.1 = total (lift bs sign) (oddNames b.1) := by
  rw [lifted_total distinct sign seen,odd_total]
  by_cases h : b.1.length % 2 = 0
  · simp [h]
  · simp [h,lift_head distinct sign seen h]

private theorem quadratic_congr (w : Block → Block → Int) {s t : Block → Int} {bs : Blocks}
    (same : ∀ b ∈ bs, s b = t b) :
    quadratic w Prod.snd s bs = quadratic w Prod.snd t bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have front := same b (by simp)
    have tail := fun c hc => same c (List.mem_cons_of_mem b hc)
    rw [quadratic,quadratic,front,ih tail]
    congr 2
    apply congrArg List.sum
    exact List.map_congr_left (fun c hc => by rw [tail c hc])

theorem quotient_exact (bs : Blocks) (w : Block → Block → Int) (target : Int)
    (distinct : (bs.flatMap Prod.fst).Nodup) (dom : diagonal w Prod.snd bs) :
    Feasible (target,blockRows Prod.fst w bs) ↔
      Feasible (target + credit bs,blockRows (oddNames ∘ Prod.fst) w bs) := by
  have shift : (offset Prod.fst bs : ℚ) = (offset (oddNames ∘ Prod.fst) bs : ℚ) + 2 * (credit bs : ℚ) := by
    exact_mod_cast offset_odd bs
  constructor
  · rintro ⟨a,below⟩
    let s := total a ∘ (Prod.fst : Block → List Nat)
    let sign := fun b => decide (0 ≤ s b)
    let alt := lift bs sign
    have matching : ∀ b ∈ bs, total alt (oddNames b.1) = trim (s b) := by
      intro b h
      rw [← lift_matches distinct sign h,lifted_total distinct sign h]
      have p : s b % 2 = 0 ↔ b.1.length % 2 = 0 := by
        dsimp [s,total,TwoClasses.centered]
        omega
      simp only [trim,p]
      by_cases q : b.1.length % 2 = 0
      · simp [q]
      · by_cases r : 0 ≤ s b <;> simp [q,sign,r,show s b < 0 ↔ ¬ 0 ≤ s b by omega]
    have bound := quadratic_trim_le w Prod.snd s bs dom
    have before := quadratic_cost Prod.fst w a bs
    have after := quadratic_cost (oddNames ∘ Prod.fst) w alt bs
    rw [quadratic_congr w (s := total alt ∘ oddNames ∘ Prod.fst) (t := trim ∘ s) matching] at after
    have compare : (quadratic w Prod.snd (trim ∘ s) bs : ℚ) ≤ (quadratic w Prod.snd s bs : ℚ) := by
      exact_mod_cast bound
    refine ⟨alt,?_⟩
    change energyCost a (blockRows Prod.fst w bs) ≤ (target : ℚ) at below
    change energyCost alt (blockRows (oddNames ∘ Prod.fst) w bs) ≤ ((target + credit bs : Int) : ℚ)
    push_cast
    linarith only [before,after,compare,shift,below]
  · rintro ⟨a,below⟩
    let sign := fun b => a (rep b)
    let alt := lift bs sign
    have matching : ∀ b ∈ bs, total alt b.1 = total a (oddNames b.1) := by
      intro b h
      rw [lifted_total distinct sign h,odd_total]
    have before := quadratic_cost (oddNames ∘ Prod.fst) w a bs
    have after := quadratic_cost Prod.fst w alt bs
    rw [quadratic_congr w (s := total alt ∘ Prod.fst) (t := total a ∘ oddNames ∘ Prod.fst) matching] at after
    refine ⟨alt,?_⟩
    change energyCost a (blockRows (oddNames ∘ Prod.fst) w bs) ≤ ((target + credit bs : Int) : ℚ) at below
    change energyCost alt (blockRows Prod.fst w bs) ≤ (target : ℚ)
    push_cast at below
    linarith only [before,after,shift,below]

#print axioms quadratic_cost
#print axioms quotient_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient
