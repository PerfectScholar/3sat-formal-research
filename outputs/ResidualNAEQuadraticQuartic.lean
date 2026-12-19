import ResidualNAEQuadraticReduction

namespace CanonicalResidual.NAE.QuadraticStar.Batch

set_option maxHeartbeats 1450000

abbrev Face := Bool × (Bool × Bool)
abbrev Support := List Nat
abbrev Term := Support × Int
abbrev Terms := List Term

def masks : List Face :=
  [(false,false,false),(true,false,false),(false,true,false),(false,false,true),
   (true,true,false),(true,false,true),(false,true,true),(true,true,true)]

def signBit (mask p : Face) : Bool :=
  !((mask.1 && !p.1) ^^ (mask.2.1 && !p.2.1) ^^ (mask.2.2 && !p.2.2))

def intSpin (b : Bool) (v : Int) : Int := if b then v else -v

def faceValue (q : Four) (p : Face) : Int :=
  ((q.1.1.2 + intSpin p.1 q.1.2.2 + intSpin p.2.1 q.2.1.2 + intSpin p.2.2 q.2.2.2).natAbs : Int)

def numerator (q : Four) (mask : Face) : Int :=
  (masks.map (fun p => intSpin (signBit mask p) (faceValue q p))).sum

def names (q : Four) : List Nat := [q.1.1.1,q.1.2.1,q.2.1.1,q.2.2.1]

def ordered (s : Support) : Support := s.insertionSort (· ≤ ·)

def edgeSupport (u v : Nat) : Support := if u = v then [] else ordered [u,v]

def key (q : Four) (mask : Face) : Support :=
  let x := q.1.1.1
  let y := q.1.2.1
  let z := q.2.1.1
  let w := q.2.2.1
  match mask with
  | (false,false,false) => []
  | (true,false,false) => edgeSupport x y
  | (false,true,false) => edgeSupport x z
  | (false,false,true) => edgeSupport x w
  | (true,true,false) => edgeSupport y z
  | (true,false,true) => edgeSupport y w
  | (false,true,true) => edgeSupport z w
  | (true,true,true) => ordered (names q)

def allThree : Face := (true,true,true)

def emit (q : Four) (full : Bool) : Terms :=
  let chosen := if full then masks else masks.filter (· != allThree)
  chosen.map (fun m => (key q m,numerator q m))

def monomial (a : Nat → Bool) (s : Support) : ℚ := (s.map (spin ∘ a)).prod

def value (a : Nat → Bool) (ts : Terms) : ℚ :=
  (ts.map (fun t => (t.2 : ℚ) * monomial a t.1)).sum

private theorem intSpin_cast (b : Bool) (v : Int) :
    (intSpin b v : ℚ) = spin b * (v : ℚ) := by cases b <;> simp [intSpin,spin]

private theorem faceValue_cast (q : Four) (p : Face) :
    (faceValue q p : ℚ) =
      star q.1.1.2 q.1.2.2 q.2.1.2 q.2.2.2 true p.1 p.2.1 p.2.2 := by
  unfold faceValue star
  push_cast
  simp only [intSpin_cast,spin,ite_true,mul_one]
  split_ifs <;> ring

private theorem cast_map_sum {α : Type} (xs : List α) (f : α → Int) :
    ((xs.map f).sum : ℚ) = (xs.map (fun x => (f x : ℚ))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

def coefficient (f : Face → ℚ) (m : Face) : ℚ :=
  (masks.map (fun p => spin (signBit m p) * f p)).sum

theorem numerator_cast (q : Four) (m : Face) :
    (numerator q m : ℚ) =
      coefficient (fun p => star q.1.1.2 q.1.2.2 q.2.1.2 q.2.2.2 true p.1 p.2.1 p.2.2) m := by
  rw [numerator,cast_map_sum]
  simp only [intSpin_cast,faceValue_cast,coefficient]

theorem coefficient_reconstruct (f : Face → ℚ) (p : Face) :
    (masks.map (fun m => coefficient f m * spin (signBit m p))).sum = 8 * f p := by
  rcases p with ⟨_ | _,_ | _,_ | _⟩ <;>
    norm_num [coefficient,masks,signBit,spin] <;> ring_nf

private theorem ordered_product (a : Nat → Bool) (s : Support) :
    monomial a (ordered s) = monomial a s := by
  exact ((List.perm_insertionSort (· ≤ ·) s).map (spin ∘ a)).prod_eq

private theorem pair_product (a : Nat → Bool) (u v : Nat) :
    monomial a (edgeSupport u v) = spin (a u) * spin (a v) := by
  by_cases h : u = v
  · subst v
    simp [edgeSupport,monomial,spin_sq]
  · rw [edgeSupport,ite_eq_right h,ordered_product]
    simp [monomial]

private theorem key_true_first (a : Nat → Bool) (q : Four)
    (x : a q.1.1.1 = true) (m : Face) :
    monomial a (key q m) = spin (signBit m (a q.1.2.1,a q.2.1.1,a q.2.2.1)) := by
  rcases m with ⟨_ | _,_ | _,_ | _⟩ <;>
    simp only [key]
  all_goals try rw [pair_product]
  all_goals try rw [ordered_product]
  all_goals
    cases hy : a q.1.2.1 <;> cases hz : a q.2.1.1 <;> cases hw : a q.2.2.1 <;>
      norm_num [monomial,Function.comp_def,names,signBit,spin,x,hy,hz,hw]

private theorem monomial_complement_even (a : Nat → Bool) {s : Support}
    (even : Even s.length) : monomial (fun x => !a x) s = monomial a s := by
  have general (s : Support) :
      monomial (fun x => !a x) s = (-1 : ℚ)^s.length * monomial a s := by
    induction s with
    | nil => simp [monomial]
    | cons x s ih =>
      change spin (!a x) * monomial (fun x => !a x) s =
        (-1 : ℚ)^(s.length+1) * (spin (a x) * monomial a s)
      rw [spin_complement,ih,pow_succ]
      ring
  rw [general,even.neg_one_pow,one_mul]

private theorem key_even (q : Four) (m : Face) : Even (key q m).length := by
  have pairEven (x y : Nat) : Even (edgeSupport x y).length := by
    by_cases h : x = y
    · simp [edgeSupport,h]
    · rw [edgeSupport,ite_eq_right h,ordered,List.length_insertionSort]
      change Even 2
      decide
  rcases m with ⟨_ | _,_ | _,_ | _⟩
  · change Even 0
    decide
  · exact pairEven ..
  · exact pairEven ..
  · exact pairEven ..
  · exact pairEven ..
  · exact pairEven ..
  · exact pairEven ..
  · change Even (ordered (names q)).length
    rw [ordered,List.length_insertionSort]
    change Even 4
    decide

private theorem readFour_complement (a : Nat → Bool) (q : Four) :
    readFour (fun x => !a x) q = -readFour a q := by
  simp only [readFour,spokeRead,spin_complement,mul_neg]
  ring

theorem emit_full_exact (a : Nat → Bool) (q : Four) :
    value a (emit q true) = 8 * |readFour a q| := by
  have withTrue (b : Nat → Bool) (hx : b q.1.1.1 = true) :
      value b (emit q true) = 8 * |readFour b q| := by
    unfold value emit
    simp only [ite_true,List.map_map]
    change (masks.map (fun m => (numerator q m : ℚ) * monomial b (key q m))).sum = _
    simp only [numerator_cast,key_true_first b q hx]
    rw [coefficient_reconstruct]
    simp only [readFour,spokeRead,hx,star]
  cases h : a q.1.1.1 with
  | true => exact withTrue a h
  | false =>
    have via := withTrue (fun x => !a x) (by simp [h])
    rw [readFour_complement,abs_neg] at via
    have even : value (fun x => !a x) (emit q true) = value a (emit q true) := by
      unfold value emit
      simp only [ite_true,List.map_map]
      change (masks.map (fun m => (numerator q m : ℚ) * monomial (fun x => !a x) (key q m))).sum =
        (masks.map (fun m => (numerator q m : ℚ) * monomial a (key q m))).sum
      simp only [monomial_complement_even a (key_even q _)]
    rwa [even] at via

theorem short_quartic_zero (q : Four) (h : q.2.2.2 = 0) : numerator q allThree = 0 := by
  simp [numerator,faceValue,masks,allThree,signBit,intSpin,h]
  ring

theorem emit_short_exact (a : Nat → Bool) (q : Four) (h : q.2.2.2 = 0) :
    value a (emit q false) = 8 * |readFour a q| := by
  rw [← emit_full_exact a q]
  have zero : numerator q (true,true,true) = 0 := short_quartic_zero q h
  simp [value,emit,masks,allThree,zero]

def GoodSupport (s : Support) : Prop :=
  s.Pairwise (· ≤ ·) ∧ s.Nodup ∧ (s.length ≤ 2 ∨ s.length = 4)

theorem good_edge (u v : Nat) : GoodSupport (edgeSupport u v) := by
  by_cases h : u = v
  · simp [GoodSupport,edgeSupport,h]
  · rw [edgeSupport,ite_eq_right h]
    refine ⟨List.pairwise_insertionSort _ _,?_,Or.inl (by rw [ordered,List.length_insertionSort]; exact Nat.le_refl 2)⟩
    apply (List.perm_insertionSort ..).nodup_iff.mpr
    simp [h]

theorem emitted_good (q : Four) (full : Bool) (h : full = true → (names q).Nodup)
    (t : Term) (used : t ∈ emit q full) : GoodSupport t.1 := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp used
  rcases m with ⟨_ | _,_ | _,_ | _⟩
  · simp [key,GoodSupport]
  · exact good_edge ..
  · exact good_edge ..
  · exact good_edge ..
  · exact good_edge ..
  · exact good_edge ..
  · exact good_edge ..
  · have yes : full = true := by cases full <;> simp_all [masks,allThree]
    exact ⟨List.pairwise_insertionSort _ _,(List.perm_insertionSort ..).nodup_iff.mpr (h yes),
      Or.inr (by change (ordered (names q)).length = 4; rw [ordered,List.length_insertionSort]; rfl)⟩

#print axioms coefficient_reconstruct
#print axioms emit_full_exact
#print axioms emit_short_exact
#print axioms emitted_good

end CanonicalResidual.NAE.QuadraticStar.Batch
