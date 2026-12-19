import ResidualNAEQuadraticCliqueFiveProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary

open scoped BigOperators
open Iteration (evalInteger)

set_option maxHeartbeats 4200000

def origin : State := (false,false,false,false)

def highMasks : List State :=
  [(false,true,true,true),(true,true,true,false),(true,true,false,true),(true,false,true,true),(true,true,true,true)]

def edgePairs : List (Port × Port) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def pairMask (e : Port × Port) : State :=
  let has (i : Port) := e.1 == i || e.2 == i
  (has 4,has 1,has 2,has 3)

theorem edgePairs_set : edgePairs.toFinset = pairs := by decide
theorem edgePairs_unique : edgePairs.Nodup := by decide

private theorem listSum {α β : Type} [AddCommMonoid β] [DecidableEq α]
    (xs : List α) (h : xs.Nodup) (f : α → β) : (xs.map f).sum = ∑ a ∈ xs.toFinset,f a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using fresh),ih unique]

theorem sum_pairs {γ : Type} [AddCommMonoid γ] (f : Port × Port → γ) :
    (edgePairs.map f).sum = ∑ a ∈ pairs,f a := by
  rw [listSum edgePairs edgePairs_unique,edgePairs_set]

def analyseFace (f : FourBoundary.State → Int) (k : FourBoundary.State) : Int :=
  (masks.map (fun s => intSpin (signBit k s) (f s))).sum

def analysis (f : State → Int) (k : State) : Int :=
  analyseFace (fun s => f (true,s)) k.2 + intSpin (!k.1) (analyseFace (fun s => f (false,s)) k.2)

def numerator (m : Profile) (k : State) : Int := analysis (read m) k

theorem numerator_faces (m : Profile) (k : State) :
    numerator m k = FourBoundary.numerator m.2 k.2 + intSpin (!k.1) (FourBoundary.numerator m.1 k.2) := rfl

def spectrum (w : State → Int) (s : State) : Int :=
  FourBoundary.spectrum (fun k => w (false,k) + intSpin s.1 (w (true,k))) s.2

private theorem spin_mul (b : Bool) (d n : Int) : intSpin b (d*n) = d*intSpin b n := by
  cases b <;> simp [intSpin]

private theorem analysis_mul (d : Int) (f : State → Int) (k : State) :
    analysis (fun s => d*f s) k = d*analysis f k := by
  have face (b : Bool) : analyseFace (fun s => d*f (b,s)) k.2 = d*analyseFace (fun s => f (b,s)) k.2 := by
    simp only [analyseFace,spin_mul,List.sum_map_mul_left]
  simp only [analysis,face,spin_mul,mul_add]

private theorem faceSpectrum_mul (d : Int) (f : FourBoundary.State → Int) (s : FourBoundary.State) :
    FourBoundary.spectrum (fun k => d*f k) s = d*FourBoundary.spectrum f s := by
  simp only [FourBoundary.spectrum,spin_mul,List.sum_map_mul_left]

theorem spectrum_mul (d : Int) (f : State → Int) (s : State) :
    spectrum (fun k => d*f k) s = d*spectrum f s := by
  simp only [spectrum,spin_mul,← mul_add,faceSpectrum_mul]

theorem reconstruct (m : Profile) (s : State) :
    spectrum (numerator m) s = 16*read m s := by
  rcases s with ⟨b,t⟩
  have sumAt (k : FourBoundary.State) :
      numerator m (false,k) + intSpin b (numerator m (true,k)) =
        2*FourBoundary.numerator (if b then m.2 else m.1) k := by
    cases b <;> simp [numerator_faces,intSpin] <;> ring
  rw [spectrum,funext sumAt,faceSpectrum_mul]
  change 2 * (masks.map (fun k => intSpin (signBit k t) (FourBoundary.numerator (if b then m.2 else m.1) k))).sum = _
  rw [FourBoundary.reconstruct]
  change 2 * (8 * FourBoundary.read (if b then m.2 else m.1) t) = 16*FourBoundary.read (if b then m.2 else m.1) t
  ring

theorem analysis_spectrum (w : State → Int) (k : State) :
    analysis (spectrum w) k = 16*w k := by
  have face (b : Bool) :
      analyseFace (fun s => spectrum w (b,s)) k.2 =
         8*(w (false,k.2) + intSpin b (w (true,k.2))) :=
    FourBoundary.coefficient_spectrum (fun s => w (false,s) + intSpin b (w (true,s))) k.2
  rcases k with ⟨b,t⟩
  simp only [analysis,face]
  cases b <;> simp [intSpin] <;> ring

def vanishes (m : Profile) : Bool := highMasks.all (fun k => numerator m k == 0)

def weightsOf (w : State → Int) (e : Port × Port) : Int := w (pairMask e)

def fromQuadratic (c : Int) (w : Port × Port → Int) : State → Int
  | (false,false,false,false) => c
  | (false,true,false,false) => w (0,1)
  | (false,false,true,false) => w (0,2)
  | (false,false,false,true) => w (0,3)
  | (true,false,false,false) => w (0,4)
  | (false,true,true,false) => w (1,2)
  | (false,true,false,true) => w (1,3)
  | (true,true,false,false) => w (1,4)
  | (false,false,true,true) => w (2,3)
  | (true,false,true,false) => w (2,4)
  | (true,false,false,true) => w (3,4)
  | _ => 0

private theorem from_eq (w : State → Int) (h : ∀ k ∈ highMasks, w k = 0) :
    fromQuadratic (w origin) (weightsOf w) = w := by
  funext k
  rcases k with ⟨_ | _,_ | _,_ | _,_ | _⟩ <;> first | rfl | (symm; exact h _ (by decide))

private theorem from_high (c : Int) (w : Port × Port → Int) {k : State} (h : k ∈ highMasks) :
    fromQuadratic c w k = 0 := by
  simp only [highMasks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem from_spectrum (c : Int) (w : Port × Port → Int) (s : Pins) :
    spectrum (fromQuadratic c w) (relativePins s) = quadratic c w s := by
  unfold quadratic
  rw [← sum_pairs]
  unfold relativePins
  simp only [edgePairs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  generalize s 0 = a
  generalize s 1 = b
  generalize s 2 = d
  generalize s 3 = e
  generalize s 4 = f
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;>
    simp [spectrum,FourBoundary.spectrum,masks,fromQuadratic,signBit,intSpin] <;> ring

theorem spectrum_quadratic (w : State → Int) (h : ∀ k ∈ highMasks, w k = 0) (s : Pins) :
    quadratic (w origin) (weightsOf w) s = spectrum w (relativePins s) := by
  rw [← from_spectrum,from_eq w h]

private theorem pins_of_relative (s : State) : ∃ p : Pins, relativePins p = s := by
  rcases s with ⟨b,x,y,z⟩
  exact ⟨![false,!x,!y,!z,!b],by cases b <;> cases x <;> cases y <;> cases z <;> rfl⟩

theorem quadratic_forces_vanishing {m : Profile} {d c : Int} {w : Port × Port → Int}
    (positive : 0 < d) (h : ∀ s, quadratic c w s = d*read m (relativePins s)) :
    vanishes m = true := by
  have fit (s : State) : spectrum (fromQuadratic c w) s = d*read m s := by
    obtain ⟨p,eq⟩ := pins_of_relative s
    simpa only [eq,from_spectrum] using (show spectrum (fromQuadratic c w) (relativePins p) = d*read m (relativePins p)
      from (from_spectrum c w p).trans (h p))
  apply List.all_eq_true.mpr
  intro k hk
  apply beq_iff_eq.mpr
  have eq := analysis_spectrum (fromQuadratic c w) k
  have fn : spectrum (fromQuadratic c w) = fun s => d*read m s := funext fit
  rw [fn,analysis_mul,from_high c w hk,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left positive.ne'

theorem unscaled_synthesis (m : Profile) (degree : vanishes m = true) (s : Pins) :
    quadratic (numerator m origin) (weightsOf (numerator m)) s = 16*read m (relativePins s) := by
  rw [spectrum_quadratic _ (fun k hk => beq_iff_eq.mp (List.all_eq_true.mp degree k hk))]
  exact reconstruct m _

def single (i : Port) : Pins := fun j => j == i
def double (i j : Port) : Pins := fun k => (k == i) || (k == j)
def zeroPins : Pins := fun _ => false

def secondDiff (f : Pins → Int) (i j : Port) : Int :=
  f (double i j) + f zeroPins - f (single i) - f (single j)

private theorem pair_diff_term (i j : Port) (hij : i < j) (x y : Port) (hxy : x < y) (w : Int) :
    intSpin (double i j x == double i j y) w + intSpin (zeroPins x == zeroPins y) w -
      intSpin (single i x == single i y) w - intSpin (single j x == single j y) w =
        if (x,y) = (i,j) then 4*w else 0 := by
  have bits (a b c d : Bool) (hx : (a && b) = false) (hy : (c && d) = false) :
      intSpin ((a || b) == (c || d)) w + w - intSpin (a == c) w - intSpin (b == d) w =
        if (a && d) || (b && c) then 4*w else 0 := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [intSpin] <;> ring
  have onlyOne (z : Port) : ((z == i) && (z == j)) = false := by
    by_cases hz : z = i
    · simp [hz,ne_of_lt hij]
    · simp [hz]
  have noReverse : ¬ (x = j ∧ y = i) := by
    rintro ⟨rfl,rfl⟩
    exact (not_lt_of_ge hij.le) hxy
  have used : (((x == i) && (y == j)) || ((x == j) && (y == i))) =
      decide ((x,y) = (i,j)) := by
    apply Bool.eq_iff_iff.mpr
    simp [noReverse]
  have out := bits (x == i) (x == j) (y == i) (y == j) (onlyOne x) (onlyOne y)
  rw [used] at out
  by_cases e : (x,y) = (i,j) <;> by_cases a : x = i <;> by_cases b : x = j <;>
    by_cases c : y = i <;> by_cases d : y = j <;>
      simp [single,double,zeroPins,intSpin,e,a,b,c,d] at out ⊢ <;> omega

theorem quadratic_secondDiff (c : Int) (w : Port × Port → Int) {i j : Port} (order : i < j) :
    secondDiff (quadratic c w) i j = 4*w (i,j) := by
  have combined :
      (∑ e ∈ pairs, intSpin (double i j e.1 == double i j e.2) (w e)) +
        (∑ e ∈ pairs, intSpin (zeroPins e.1 == zeroPins e.2) (w e)) -
        (∑ e ∈ pairs, intSpin (single i e.1 == single i e.2) (w e)) -
        (∑ e ∈ pairs, intSpin (single j e.1 == single j e.2) (w e)) = 4*w (i,j) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    calc
      _ = (∑ e ∈ pairs, if e = (i,j) then 4*w e else 0) :=
        Finset.sum_congr rfl (fun e h => pair_diff_term i j order e.1 e.2 (Finset.mem_filter.mp h).2 (w e))
      _ = _ := by simp [pairs,order]
  simp only [secondDiff,quadratic]
  omega

theorem pair_numerator_divisible (m : Profile) (degree : vanishes m = true)
    (parity : ∀ s t, read m s % 2 = read m t % 2) {e : Port × Port} (edge : e ∈ pairs) :
    numerator m (pairMask e) % 8 = 0 := by
  have eq := quadratic_secondDiff (numerator m origin) (weightsOf (numerator m)) (Finset.mem_filter.mp edge).2
  have fit := unscaled_synthesis m degree
  simp only [secondDiff,fit,weightsOf] at eq
  have a := parity (relativePins (double e.1 e.2)) (relativePins zeroPins)
  have b := parity (relativePins (single e.1)) (relativePins zeroPins)
  have c := parity (relativePins (single e.2)) (relativePins zeroPins)
  have arithmetic {x y z k w : Int} (equal : 16*x + 16*k - 16*y - 16*z = 4*w)
      (a : x % 2 = k % 2) (b : y % 2 = k % 2) (c : z % 2 = k % 2) : w % 8 = 0 := by omega
  exact arithmetic eq a b c

theorem constant_numerator_divisible (m : Profile) (degree : vanishes m = true)
    (parity : ∀ s t, read m s % 2 = read m t % 2) : numerator m origin % 8 = 0 := by
  have eq := unscaled_synthesis m degree zeroPins
  simp only [quadratic,zeroPins,beq_self_eq_true,intSpin,ite_true,weightsOf] at eq
  have h : (∑ e ∈ pairs,numerator m (pairMask e)) % 8 = 0 := by
    have multiple : (8 : Int) ∣ ∑ e ∈ pairs,numerator m (pairMask e) :=
      Finset.dvd_sum (fun e he => Int.dvd_iff_emod_eq_zero.mpr (pair_numerator_divisible m degree parity he))
    exact Int.dvd_iff_emod_eq_zero.mp multiple
  omega

#print axioms reconstruct
#print axioms analysis_spectrum
#print axioms quadratic_forces_vanishing
#print axioms quadratic_secondDiff
#print axioms pair_numerator_divisible
#print axioms constant_numerator_divisible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary
