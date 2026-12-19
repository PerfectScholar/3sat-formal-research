import ResidualProbeSharedSeedPairCoverEliminatePolarity
import ResidualAffineSharedEliminationSparse

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Stabilizer

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

abbrev Bits := Bool × Bool × Bool
abbrev Quad := (Bool × Bool) × (Bool × Bool)
abbrev Truth := Quad × Quad

def words : List Bits :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem word_mem (m : Bits) : m ∈ words := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

def tabulate (f : Bits → Bool) : Truth :=
  (((f (false,false,false),f (false,false,true)),(f (false,true,false),f (false,true,true))),
    ((f (true,false,false),f (true,false,true)),(f (true,true,false),f (true,true,true))))

def get (t : Truth) (m : Bits) : Bool :=
  let half := if m.1 then t.2 else t.1
  let pair := if m.2.1 then half.2 else half.1
  if m.2.2 then pair.2 else pair.1

@[simp] theorem get_tabulate (f : Bits → Bool) (m : Bits) : get (tabulate f) m = f m := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

def move (m w : Bits) : Bits := (m.1 ^^ w.1,m.2.1 ^^ w.2.1,m.2.2 ^^ w.2.2)

def dot (d m : Bits) : Bool :=
  ((d.1 && m.1) ^^ (d.2.1 && m.2.1)) ^^ (d.2.2 && m.2.2)

def preserves (t : Truth) (m : Bits) : Bool :=
  words.all fun w => get t w == get t (move m w)

def normals (t : Truth) : List Bits :=
  words.filter fun d => words.all fun m => !preserves t m || !dot d m

private theorem finite_annihilator (t : Truth) (m : Bits) :
    preserves t m = (normals t).all (fun d => !dot d m) := by
  rcases t with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩
  rcases m with ⟨x,y,z⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> cases x <;> cases y <;> cases z <;> rfl

theorem normals_exact (t : Truth) (m : Bits) :
    (∀ d ∈ normals t,dot d m = false) ↔ ∀ w,get t w = get t (move m w) := by
  have h₁ : (normals t).all (fun d => !dot d m) = true ↔ (∀ d ∈ normals t,dot d m = false) := by
    simp only [List.all_eq_true,Bool.not_eq_true']
  rw [← h₁,← finite_annihilator]
  simp only [preserves,List.all_eq_true,beq_iff_eq]
  exact ⟨fun rule w => rule w (word_mem w),fun rule w _ => rule w⟩

def location (p : List Nat) (i : Nat) (b : Bool) : List Nat :=
  if b then p[i]?.toList else []

def key (p : List Nat) (w : Bits) : List Nat :=
  location p 0 w.1 ++ location p 1 w.2.1 ++ location p 2 w.2.2

def value (p : List Nat) (i : Nat) (a : Nat → Bool) : Bool :=
  p[i]?.elim false a

def sample (p : List Nat) (a : Nat → Bool) : Bits := (value p 0 a,value p 1 a,value p 2 a)

def truth (t : Table) : Truth := tabulate fun w => read (key t.1 w) t == 0

def equation (p : List Nat) (d : Bits) : AffineEquation Nat := ⟨key p d,false⟩

def localRows (t : Table) : XORSAT.System :=
  (normals (truth t)).map (equation t.1)

def system (ts : Network) : XORSAT.System := ts.flatMap localRows

def translated (m a : Nat → Bool) (v : Nat) : Bool := m v ^^ a v

private theorem move_sample (p : List Nat) (m a : Nat → Bool) :
    move (sample p m) (sample p a) = sample p (translated m a) := by
  have step (i : Nat) : (value p i m ^^ value p i a) = value p i (translated m a) := by
    unfold value
    cases p[i]? <;> rfl
  exact Prod.ext (step 0) (Prod.ext (step 1) (step 2))

private theorem location_dot (p : List Nat) (i : Nat) (d : Bool) (m : Nat → Bool) :
    ((location p i d).map m).sum = (d && value p i m) := by
  unfold location value
  cases d <;> cases p[i]? <;> simp [Bool.zero_eq_false,Bool.add_eq_xor]

theorem equation_exact (p : List Nat) (d : Bits) (m : Nat → Bool) :
    (equation p d).Holds m ↔ dot d (sample p m) = false := by
  simp only [AffineEquation.Holds,equation,key,List.map_append,List.sum_append,location_dot,
    Bool.add_eq_xor,dot,sample]

theorem system_translation {ts : Network} {m : Nat → Bool} (symm : (system ts).Holds m)
    {t : Table} (ht : t ∈ ts) (a : Nat → Bool) :
    read (key t.1 (sample t.1 a)) t = 0 ↔ read (key t.1 (sample t.1 (translated m a))) t = 0 := by
  have annihilated (d : Bits) (hd : d ∈ normals (truth t)) : dot d (sample t.1 m) = false :=
    (equation_exact _ _ _).mp
      (symm _ (List.mem_flatMap.mpr ⟨t,ht,List.mem_map_of_mem hd⟩))
  have equal := (normals_exact (truth t) (sample t.1 m)).mp annihilated (sample t.1 a)
  rw [move_sample] at equal
  simpa only [truth,get_tabulate,beq_iff_eq] using (Bool.eq_iff_iff.mp equal)

theorem sample_key {p : List Nat} (small : p.length ≤ 3) (a : Nat → Bool) :
    key p (sample p a) = p.filter a := by
  rcases p with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · rfl
  · cases hx : a x <;> simp [key,location,sample,value,hx]
  · cases hx : a x <;> cases hy : a y <;> simp [key,location,sample,value,hx,hy]
  · have len : rest.length = 0 := by simp only [List.length_cons] at small; omega
    rw [List.length_eq_zero_iff.mp len]
    cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
      simp [key,location,sample,value,hx,hy,hz]

theorem translation_exact {ts : Network} (small : Polarity.Bounded ts)
    {m : Nat → Bool} (symm : (system ts).Holds m) (a : Nat → Bool) :
    (∀ t ∈ ts,read ((names ts).filter a) t = 0) ↔
      ∀ t ∈ ts,read ((names ts).filter (translated m a)) t = 0 := by
  have agrees (t : Table) (ht : t ∈ ts) (b : Nat → Bool) :
      read ((names ts).filter b) t = read (key t.1 (sample t.1 b)) t := by
    unfold read
    rw [project_congr (fun x hx => ?_)]
    simp [sample_key (small t ht),mem_names.mpr ⟨t,ht,hx⟩,hx]
  constructor <;> intro known t ht
  · rw [agrees t ht]
    exact (system_translation symm ht a).mp (by simpa only [← agrees t ht a] using known t ht)
  · rw [agrees t ht]
    exact (system_translation symm ht a).mpr (by simpa only [← agrees t ht (translated m a)] using known t ht)

#print axioms normals_exact
#print axioms system_translation
#print axioms translation_exact

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Stabilizer
