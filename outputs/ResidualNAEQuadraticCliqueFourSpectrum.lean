import ResidualNAEQuadraticCliqueTripleProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary

open Iteration (evalInteger)

set_option maxHeartbeats 4300000

abbrev Ports := Nat × Nat × Nat × Nat
abbrev State := Face
abbrev Profile := TripleBoundary.Profile × TripleBoundary.Profile

def agreement (p : Ports) (a : Nat → Bool) : State :=
  (a p.1 == a p.2.1,a p.1 == a p.2.2.1,a p.1 == a p.2.2.2)

def read (m : Profile) (s : State) : Int := TripleBoundary.read (if s.1 then m.2 else m.1) s.2

def UniformParity (m : Profile) : Prop := ∀ s, read m s % 2 = read m (false,false,false) % 2

def numerator (m : Profile) (k : State) : Int := (masks.map (fun s => intSpin (signBit k s) (read m s))).sum

def quartic (m : Profile) : Int := numerator m allThree

def integral (m : Profile) : Bool := masks.all (fun k => numerator m k % 8 == 0)

def scale (m : Profile) : Int := if integral m then 1 else 2

def coefficientInt (m : Profile) (k : State) : Int := numerator m k / (if integral m then 8 else 4)

private theorem mem_masks (s : State) : s ∈ masks := by
  rcases s with ⟨_ | _,_ | _,_ | _⟩ <;> decide

private theorem intSpin_rat (b : Bool) (z : Int) : (intSpin b z : ℚ) = spin b * (z : ℚ) := by
  cases b <;> simp [intSpin,spin]

private theorem cast_sum {α : Type} (xs : List α) (f : α → Int) :
    ((xs.map f).sum : ℚ) = (xs.map fun x => (f x : ℚ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem reconstruct (m : Profile) (s : State) :
    (masks.map (fun k => intSpin (signBit k s) (numerator m k))).sum = 8 * read m s := by
  have coef (k : State) : (numerator m k : ℚ) = Batch.coefficient (fun v => (read m v : ℚ)) k := by
    rw [numerator,cast_sum]
    simp only [Batch.coefficient,intSpin_rat]
  have rebuilt := Batch.coefficient_reconstruct (fun v => (read m v : ℚ)) s
  have eq : (((masks.map (fun k => intSpin (signBit k s) (numerator m k))).sum : Int) : ℚ) = (8 * read m s : Int) := by
    rw [cast_sum]
    simp only [intSpin_rat,coef,Int.cast_mul,Int.cast_ofNat]
    simpa only [mul_comm] using rebuilt
  exact_mod_cast eq

private theorem mask_mod_four {m : Profile} (h : UniformParity m) (k : State) :
    numerator m k % 4 = quartic m % 4 := by
  have a := h (false,false,true)
  have b := h (false,true,false)
  have c := h (false,true,true)
  have d := h (true,false,false)
  have e := h (true,false,true)
  have f := h (true,true,false)
  have g := h (true,true,true)
  rcases k with ⟨_ | _,_ | _,_ | _⟩ <;>
    simp [numerator,quartic,masks,allThree,signBit,intSpin,read,TripleBoundary.read] at * <;> omega

theorem coefficient_exact {m : Profile} (hp : UniformParity m) (hq : quartic m = 0) (k : State) :
    8 * coefficientInt m k = scale m * numerator m k := by
  have four := mask_mod_four hp k
  rw [hq] at four
  by_cases h : integral m = true
  · have exactEight := beq_iff_eq.mp ((List.all_eq_true.mp h) k (mem_masks k))
    simp only [coefficientInt,scale,h,ite_true,one_mul]
    omega
  · have no : integral m = false := Bool.eq_false_iff.mpr h
    simp only [coefficientInt,scale,no,Bool.false_eq_true,ite_false]
    omega

def spectrum (coeff : State → Int) (s : State) : Int :=
  (masks.map (fun k => intSpin (signBit k s) (coeff k))).sum

theorem coefficient_spectrum (coef : State → Int) (k : State) :
    (masks.map (fun s => intSpin (signBit k s) (spectrum coef s))).sum = 8 * coef k := by
  rcases k with ⟨_ | _,_ | _,_ | _⟩ <;> simp [spectrum,masks,signBit,intSpin] <;> ring

theorem synthesis_exact {m : Profile} (hp : UniformParity m) (hq : quartic m = 0) (s : State) :
    spectrum (coefficientInt m) s = scale m * read m s := by
  have term (k : State) : 8 * intSpin (signBit k s) (coefficientInt m k) =
      scale m * intSpin (signBit k s) (numerator m k) := by
    cases signBit k s <;> simp only [intSpin,Bool.false_eq_true,ite_false,ite_true,mul_neg,coefficient_exact hp hq]
  have h : 8 * spectrum (coefficientInt m) s = scale m * (8 * read m s) := by
    simp only [spectrum,← List.sum_map_mul_left,term]
    rw [List.sum_map_mul_left,reconstruct]
  rw [mul_left_comm (scale m) 8] at h
  omega

theorem integral_iff {m : Profile} (hp : UniformParity m) (hq : quartic m = 0) :
    (∃ w : State → Int, ∀ s, spectrum w s = read m s) ↔ integral m = true := by
  constructor
  · rintro ⟨w,values⟩
    apply List.all_eq_true.mpr
    intro k _
    have h := coefficient_spectrum w k
    simp only [values] at h
    change numerator m k = 8 * w k at h
    apply beq_iff_eq.mpr
    omega
  · intro integer
    exact ⟨coefficientInt m,fun s => by simpa only [scale,integer,ite_true,one_mul] using synthesis_exact hp hq s⟩

theorem representable_iff {m : Profile} (hp : UniformParity m) :
    (∃ d : Int, 0 < d ∧ ∃ w : State → Int, w allThree = 0 ∧ ∀ s, spectrum w s = d * read m s) ↔ quartic m = 0 := by
  constructor
  · rintro ⟨d,positive,w,hq,hw⟩
    have term (s : State) : intSpin (signBit allThree s) (spectrum w s) = d * intSpin (signBit allThree s) (read m s) := by
      rw [hw]
      cases signBit allThree s <;> simp [intSpin]
    have eq := coefficient_spectrum w allThree
    rw [hq,mul_zero] at eq
    simp only [term,List.sum_map_mul_left] at eq
    have zero : d * quartic m = 0 := eq
    exact (mul_eq_zero.mp zero).resolve_left positive.ne'
  · intro zero
    have positive : 0 < scale m := by cases h : integral m <;> simp [scale,h]
    have vanish : coefficientInt m allThree = 0 := by
      have h := coefficient_exact hp zero allThree
      change 8 * coefficientInt m allThree = scale m * quartic m at h
      rw [zero,mul_zero] at h
      omega
    exact ⟨scale m,positive,coefficientInt m,vanish,synthesis_exact hp zero⟩

def emit (p : Ports) (m : Profile) : Energy :=
  (coefficientInt m (false,false,false),
    [((p.1,p.2.1),coefficientInt m (true,false,false)),((p.1,p.2.2.1),coefficientInt m (false,true,false)),
     ((p.1,p.2.2.2),coefficientInt m (false,false,true)),((p.2.1,p.2.2.1),coefficientInt m (true,true,false)),
     ((p.2.1,p.2.2.2),coefficientInt m (true,false,true)),((p.2.2.1,p.2.2.2),coefficientInt m (false,true,true))])

theorem emit_score (p : Ports) (a : Nat → Bool) {m : Profile} (hp : UniformParity m) (hq : quartic m = 0) :
    (emit p m).1 + evalInteger (emit p m).2 a = scale m * read m (agreement p a) := by
  have w0 : coefficientInt m allThree = 0 := by
    have h := coefficient_exact hp hq allThree
    change 8 * coefficientInt m allThree = scale m * quartic m at h
    rw [hq,mul_zero] at h
    omega
  rw [← synthesis_exact hp hq]
  have identity (x y z w : Bool) (c : State → Int) (zero : c allThree = 0) :
      c (false,false,false) + (intSpin (x == y) (c (true,false,false)) +
      (intSpin (x == z) (c (false,true,false)) + (intSpin (x == w) (c (false,false,true)) +
      (intSpin (y == z) (c (true,true,false)) + (intSpin (y == w) (c (true,false,true)) +
      (intSpin (z == w) (c (false,true,true)) + 0)))))) = spectrum c (x == y,x == z,x == w) := by
    cases x <;> cases y <;> cases z <;> cases w <;> simp [spectrum,masks,signBit,allThree,intSpin] at * <;> omega
  exact identity (a p.1) (a p.2.1) (a p.2.2.1) (a p.2.2.2) (coefficientInt m) w0

def sumProfiles (ms : List Profile) : Profile :=
  (TripleBoundary.sumProfiles (ms.map Prod.fst),TripleBoundary.sumProfiles (ms.map Prod.snd))

theorem sum_read (ms : List Profile) (s : State) : read (sumProfiles ms) s = (ms.map (fun m => read m s)).sum := by
  rcases s with ⟨_ | _,t⟩ <;> simp only [read,sumProfiles,ite_true,Bool.false_eq_true,ite_false,TripleBoundary.sum_read,
    List.map_map,Function.comp_def]

theorem sum_parity {ms : List Profile} (h : ∀ m ∈ ms, UniformParity m) : UniformParity (sumProfiles ms) := by
  induction ms with
  | nil => intro s; rw [sum_read,sum_read]; rfl
  | cons m ms ih =>
    intro s
    have first := h m List.mem_cons_self s
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) s
    rw [sum_read,sum_read]
    rw [sum_read,sum_read] at tail
    simp only [List.map_cons,List.sum_cons]
    omega

#print axioms reconstruct
#print axioms coefficient_exact
#print axioms representable_iff
#print axioms integral_iff
#print axioms emit_score

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary
