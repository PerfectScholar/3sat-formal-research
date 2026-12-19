import ResidualAffineSharedElimination

/-! Replay a query through the common pivots and test the resulting affine equation. -/
namespace CanonicalResidual.AffineSharedElimination

open Cslib.Complexity
open XORSAT.Dense (Row System Width Holds dot)

private theorem dot_cons (r : Row) (b : Bool) (a : List Bool) :
    dot r.coeffs (b::a) = r.coeffs.headD false * b + dot r.coeffs.tail a := by
  cases r.coeffs <;> rfl

private theorem head_pivot {f : System} {r : Row} (h : pivot f = some r) :
    r.coeffs.headD false = true := List.find?_some (p := fun r : Row => r.coeffs.headD false) h

private theorem residual_false (q : Row) (a : List Bool) :
    residual q a = false ↔ dot q.coeffs a = q.rhs := by
  unfold residual
  cases dot q.coeffs a <;> cases q.rhs <;> decide

private theorem clear_residual (p q : Row) (t : List Bool) (b : Bool)
    (same : p.coeffs.length = q.coeffs.length) (head : p.coeffs.headD false = true) :
    residual (XORSAT.Dense.clear p q) t = residual q (expand (some p) b t) := by
  let bit := p.rhs + dot p.coeffs.tail t
  have hp : dot p.coeffs (bit::t) = p.rhs := by
    rw [dot_cons,head]
    change p.rhs + dot p.coeffs.tail t + dot p.coeffs.tail t = p.rhs
    rw [add_assoc,BooleanRing.add_self,add_zero]
  have law : residual (XORSAT.Dense.clear p q) t = false ↔ residual q (bit::t) = false :=
    (residual_false ..).trans ((XORSAT.Dense.clear_holds_iff p q same.symm bit t head hp).trans
      (residual_false ..).symm)
  change residual (XORSAT.Dense.clear p q) t = residual q (bit::t)
  generalize residual (XORSAT.Dense.clear p q) t = l at law ⊢
  generalize residual q (bit::t) = r at law ⊢
  cases l <;> cases r <;> simp_all

private theorem clear_width {n : Nat} {p q : Row} (hp : p.coeffs.length = n+1)
    (hq : q.coeffs.length = n+1) : (XORSAT.Dense.clear p q).coeffs.length = n := by
  unfold XORSAT.Dense.clear
  split <;> simp [List.length_tail,hp,hq]

theorem replay_width (t : Tape) (q : Row) : (replay t q).coeffs.length = t.length := by
  induction t generalizing q with
  | nil => rfl
  | cons p t ih => simp [replay,ih]

theorem replay_exact {n : Nat} {f : System} (width : Width n f) {q : Row} (qsize : q.coeffs.length = n)
    {seed : List Bool} (size : seed.length = n) :
    residual (replay (scan n f).1 q) seed = residual q (lift (scan n f).1 seed) := by
  induction n generalizing f q seed with
  | zero =>
    have empty : seed = [] := List.length_eq_zero_iff.mp size
    have coeff : q.coeffs = [] := List.length_eq_zero_iff.mp qsize
    subst seed
    simp [scan,replay,lift,residual,coeff,dot]
  | succ n ih =>
    cases seed with
    | nil => simp at size
    | cons b seeds =>
      let next := XORSAT.Dense.step f
      let rest := (scan n next).1
      let t := lift rest seeds
      have tailWidth := XORSAT.Dense.width_step width
      have seedWidth := Nat.add_right_cancel size
      change residual (replay (pivot f :: rest) q) (b::seeds) =
        residual q (expand (pivot f) b t)
      cases hp : pivot f with
      | none =>
        have queryWidth : (dropHead q).coeffs.length = n := by simp [dropHead,List.length_tail,qsize]
        have same := ih tailWidth queryWidth seedWidth
        change (q.coeffs.headD false * b + dot (replay rest (dropHead q)).coeffs seeds) +
            (replay rest (dropHead q)).rhs = dot q.coeffs (b::t) + q.rhs
        rw [dot_cons,add_assoc,add_assoc]
        exact congrArg (q.coeffs.headD false * b + ·) same
      | some p =>
        have psize := width p (List.mem_of_find?_eq_some hp)
        have queryWidth := clear_width psize qsize
        change (false * b + dot (replay rest (XORSAT.Dense.clear p q)).coeffs seeds) +
            (replay rest (XORSAT.Dense.clear p q)).rhs = residual q (expand (some p) b t)
        rw [show (false : Bool) = 0 from rfl,zero_mul,zero_add]
        exact (ih tailWidth queryWidth seedWidth).trans (clear_residual p q t b (psize.trans qsize.symm) (head_pivot hp))

private theorem dot_zero_seed (c : List Bool) (n : Nat) : dot c (List.replicate n false) = false := by
  induction n generalizing c with
  | zero => cases c <;> rfl
  | succ n ih =>
    cases c with
    | nil => rfl
    | cons b c =>
      rw [List.replicate_succ,dot,ih]
      cases b <;> rfl

private theorem all_zero_iff (c : List Bool) : c.all (!·) = true ↔
    ∀ a : List Bool, a.length = c.length → dot c a = false := by
  induction c with
  | nil => simp [dot]
  | cons b c ih =>
    constructor
    · intro good a size
      cases a with
      | nil => rfl
      | cons bit tail =>
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp good
        have hz : b = false := Bool.eq_false_iff.mpr (fun eq => by simp [eq] at h₁)
        have zero := ih.mp h₂ tail (Nat.add_right_cancel size)
        simp only [dot,hz,zero,show (false : Bool) = 0 from rfl,zero_mul,zero_add]
    · intro good
      have head := good (true :: List.replicate c.length false) (by simp)
      rw [dot,dot_zero_seed] at head
      have hb : b = false := by
        simpa only [show (false : Bool) = 0 from rfl,
          show (true : Bool) = 1 from rfl,mul_one,add_zero] using head
      apply Bool.and_eq_true_iff.mpr
      refine ⟨by simp [hb],ih.mpr fun a size => ?_⟩
      have yes := good (false::a) (by simp [size])
      simpa only [dot,hb,show (false : Bool) = 0 from rfl,zero_mul,zero_add] using yes

def constantTrue (r : Row) : Bool := !r.rhs && r.coeffs.all (!·)

theorem constantTrue_iff (r : Row) : constantTrue r = true ↔
    ∀ a : List Bool, a.length = r.coeffs.length → dot r.coeffs a = r.rhs := by
  constructor
  · intro h a size
    obtain ⟨rhs,coeffs⟩ := Bool.and_eq_true_iff.mp h
    have hb : r.rhs = false := Bool.eq_false_iff.mpr (fun eq => by simp [eq] at rhs)
    exact ((all_zero_iff _).mp coeffs a size).trans hb.symm
  · intro h
    have zero := h (List.replicate r.coeffs.length false) List.length_replicate
    have rhs : r.rhs = false := (show false = r.rhs by simpa only [dot_zero_seed] using zero).symm
    exact Bool.and_eq_true_iff.mpr ⟨by simp [rhs],(all_zero_iff _).mpr
      (fun a size => (h a size).trans rhs)⟩

def query (certificate : Tape × Bool) (q : Row) : Bool :=
  !certificate.2 || constantTrue (replay certificate.1 q)

theorem query_exact {n : Nat} {f : System} (width : Width n f) {q : Row} (qsize : q.coeffs.length = n) :
    query (scan n f) q = true ↔ ∀ a : List Bool, a.length = n → Holds f a → dot q.coeffs a = q.rhs := by
  have size := (replay_width (scan n f).1 q).trans (tape_length n f)
  cases live : (scan n f).2 with
  | false =>
    constructor
    · intro _ a len yes
      have reached := (scan_lift_iff width len).mp (by rwa [scan_recovers width len yes])
      simp [live] at reached
    · intro _
      simp [query,live]
  | true =>
    simp only [query,live,Bool.not_true,Bool.false_or,constantTrue_iff,size]
    constructor
    · intro valid a len model
      have forced := (residual_false ..).mpr (valid a len)
      rw [replay_exact width qsize len,scan_recovers width len model] at forced
      exact (residual_false ..).mp forced
    · intro entails a len
      have model := (scan_lift_iff width len).mpr live
      have modelSize := (lift_length (len.trans (tape_length n f).symm)).trans (tape_length n f)
      apply (residual_false ..).mp
      rw [replay_exact width qsize len]
      exact (residual_false ..).mpr (entails _ modelSize model)

end CanonicalResidual.AffineSharedElimination
