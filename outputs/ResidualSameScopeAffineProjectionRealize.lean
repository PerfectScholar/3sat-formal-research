import ResidualSameScopeAffineProjectionFamily

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 12500
set_option maxHeartbeats 5800000

def nae (a b c : Bool) : Bool := (a ^^ b) || (b ^^ c)

def signedMask (left right : Bool) : Mask :=
  ((nae false left right,nae false (!left) (!right)),
   (nae false left (!right),nae false (!left) right))

def compiled (c : Clause Nat) : Summary :=
  let l := c.getD 0 (0,false)
  let r := c.getD 1 (0,false)
  let s := c.getD 2 (0,false)
  compile ((0,l.1),(r.1,s.1)) (signedMask false (!l.2)) (signedMask r.2 s.2)

def compileFamily (f : CNF Nat) : Denials := (shift f).map fun c => (compiled c).2

private theorem comparison :
    ∀ g x y z b c d : Bool,
      (joins (signedMask false (!b)) (signedMask c d) (g ^^ x) (y ^^ z) (g ^^ y) = true) ↔
        ¬ ((g ^^ x) = !b ∧ (y ^^ z) = (c ^^ d) ∧ (g ^^ y) = !c) := by
  decide

theorem compiled_no_positive_constraint {c : Clause Nat} (shape : c.IsExactThreeDistinct) (a : Nat → Bool) :
    (compiled c).1.Holds a := by
  obtain ⟨⟨x,b⟩,⟨y,c⟩,⟨z,d⟩,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp shape
  cases b <;> cases c <;> cases d <;> simp [compiled,compile,signedMask,unary,
    domain,allows,flag,nae,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]

theorem compiled_exact {c : Clause Nat} (shape : c.IsExactThreeDistinct) (a : Nat → Bool) :
    ¬ (compiled c).2.Holds a ↔ ¬ (make c).Holds a := by
  have pos := compiled_no_positive_constraint shape a
  have comp : ¬ (compiled c).2.Holds a ↔ Models (compiled c) a :=
    (and_iff_right pos).symm
  obtain ⟨⟨x,b⟩,⟨y,c⟩,⟨z,d⟩,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp shape
  rw [comp]
  simp only [compiled]
  unfold Models
  have eq := (compile_exact ((0,x),(y,z)) (signedMask false (!b)) (signedMask c d) a).trans
    (comparison (a 0) (a x) (a y) (a z) b c d)
  simpa [portParity,Models,make,AffineSystem.Holds,AffineEquation.Holds,
    Bool.add_eq_xor,Bool.zero_eq_false,and_assoc] using eq

theorem compileFamily_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    Sat (compileFamily f) ↔ Sat (encode f) := by
  apply exists_congr
  intro a
  have good := (shift_good shape).1
  simp only [Avoids,compileFamily,encode,List.forall_mem_map]
  exact forall_congr' fun c => forall_congr' fun used => compiled_exact (good c used) a

def signed (h x y : Nat) (p q : Bool) : Table :=
  let ns := [h,x,y]
  (ns,words.filter fun w => nae (value ns w h) (value ns w x ^^ p) (value ns w y ^^ q))

private theorem fits_signed (h x y : Nat) (p q : Bool) (a : Nat → Bool) :
    Fits (signed h x y p q) a ↔ nae (a h) (a x ^^ p) (a y ^^ q) = true := by
  have eq (w : List Bool) (ag : Agrees (signed h x y p q) w a) :
      nae (value [h,x,y] w h) (value [h,x,y] w x ^^ p) (value [h,x,y] w y ^^ q) =
        nae (a h) (a x ^^ p) (a y ^^ q) := by
    have h₀ : value [h,x,y] w h = a h := ag h (by simp [signed])
    have h₁ : value [h,x,y] w x = a x := ag x (by simp [signed])
    have h₂ : value [h,x,y] w y = a y := ag y (by simp [signed])
    rw [h₀,h₁,h₂]
  constructor
  · rintro ⟨w,has,ag⟩
    exact (eq w ag).symm.trans (List.mem_filter.mp has).2
  · intro sat
    obtain ⟨w,used,ag⟩ := words_complete [h,x,y] (by simp) a
    exact ⟨w,List.mem_filter.mpr ⟨used,(eq w ag).trans sat⟩,ag⟩

private theorem seen_signed {h x y : Nat} (hx : h ≠ x) (hy : h ≠ y) (xy : x ≠ y)
    (p q s a b : Bool) :
    seen (signed h x y p q) h (x,y) s a b = nae s (a ^^ p) (b ^^ q) := by
  let v := fun i => if i = h then s else if i = x then a else b
  apply Bool.eq_iff_iff.mpr
  have check := (seen_exact (x := h) (p := (x,y)) (show (signed h x y p q).1 = [h,x,y] from rfl) v).trans (fits_signed h x y p q v)
  simpa [v,hx.symm,hy.symm,xy.symm] using check

private theorem signed_cert {h x y : Nat} (hx : h ≠ x) (hy : h ≠ y) (xy : x ≠ y) (p q : Bool) :
    mask (signed h x y p q) h (x,y) = signedMask p q ∧
      symmetric (signed h x y p q) h (x,y) = true := by
  constructor
  · simp only [mask,signedMask,seen_signed hx hy xy]
    cases p <;> cases q <;> rfl
  · simp only [symmetric,seen_signed hx hy xy]
    cases p <;> cases q <;> rfl

def realize (h : Nat) (c : Clause Nat) : Block :=
  let l := c.getD 0 (0,false)
  let r := c.getD 1 (0,false)
  let s := c.getD 2 (0,false)
  ((h,(0,l.1),(r.1,s.1)),(signed h 0 l.1 false (!l.2),signed h r.1 s.1 r.2 s.2))

theorem extract_realization {c : Clause Nat} (shape : c.IsExactThreeDistinct)
    (visible : nonzero c = true) {h : Nat} (ref : h ≠ 0) (fresh : ∀ l ∈ c,h ≠ l.1) :
    extract (realize h c) = some (compiled c) := by
  obtain ⟨⟨x,b⟩,⟨y,c⟩,⟨z,d⟩,rfl,_,_,yz⟩ := Clause.isExactThreeDistinct_iff.mp shape
  have nz : x ≠ 0 := by simpa [nonzero] using (List.all_eq_true.mp visible (x,b) (by simp))
  have hx : h ≠ x := fresh (x,b) (by simp)
  have hy : h ≠ y := fresh (y,c) (by simp)
  have hz : h ≠ z := fresh (z,d) (by simp)
  have left := signed_cert ref hx nz.symm false (!b)
  have right := signed_cert hy hz yz c d
  have lScope : (signed h 0 x false (!b)).1 = [h,0,x] := rfl
  have rScope : (signed h y z c d).1 = [h,y,z] := rfl
  simp [realize,compiled,extract,ref,hx,hy,hz,lScope,rScope,left.1,left.2,right.1,right.2]

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family

