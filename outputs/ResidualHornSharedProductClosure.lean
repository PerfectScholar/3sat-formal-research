import ResidualHornSharedQuadraticNative

/-! Feed the exact local affine consequences of each product relation back
into one shared moment board. Four signed words suffice for each pair and
each pass, regardless of the number of moment assignments. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductClosure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open SharedJoinHardness (Frames Joint)

set_option maxHeartbeats 2700000
set_option maxRecDepth 19000

abbrev Pair := Nat × Nat
abbrev Word := Bool × Bool × Bool

def bits : List Bool := [false,true]

def masks : List Word := bits.flatMap fun x => bits.flatMap fun y => bits.map fun z => (x,y,z)

def genuine (w : Word) : Bool := w.2.2 == (w.1 && w.2.1)

def legalWords : List Word := masks.filter genuine

def illegalWords : List Word := masks.filter fun w => !genuine w

theorem mem_masks (w : Word) : w ∈ masks := by
  obtain ⟨x,y,z⟩ := w
  cases x <;> cases y <;> cases z <;> decide

theorem legal_words_count : legalWords.length = 4 := by decide

def read (p : Pair) (a : Assignment) : Word :=
  (a (single p.1),a (single p.2),a (product p.1 p.2))

def request (p : Pair) (w : Word) : Equations :=
  [pin (single p.1,w.1),pin (single p.2,w.2.1),pin (product p.1 p.2,w.2.2)]

theorem request_exact (p : Pair) (w : Word) (a : Assignment) :
    (request p w).Holds a ↔ read p a = w := by
  obtain ⟨x,y,z⟩ := w
  simp only [request,AffineSystem.Holds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,AffineClauseVolume.pin_holds,read,Prod.mk.injEq]

def possible (F : Equations) (p : Pair) (w : Word) : Bool := XORSAT.solve (request p w ++ F)

theorem possible_exact (F : Equations) (p : Pair) (w : Word) :
    possible F p w = true ↔ ∃ a,F.Holds a ∧ read p a = w := by
  simp only [possible,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,AffineRelativeBasis.holds_append,request_exact,and_comm]

def allowed (F : Equations) (p : Pair) : List Word := legalWords.filter (possible F p)

theorem allowed_exact {F : Equations} {p : Pair} {w : Word} :
    w ∈ allowed F p ↔ genuine w = true ∧ ∃ a,F.Holds a ∧ read p a = w := by
  simp [allowed,legalWords,mem_masks,possible_exact,and_comm]

def value (mask w : Word) : Bool :=
  (mask.1 && w.1) + ((mask.2.1 && w.2.1) + (mask.2.2 && w.2.2))

def selected (use : Bool) (v : Nat) : Names := if use then [v] else []

def row (p : Pair) (mask : Word) (rhs : Bool) : Eqn :=
  ⟨selected mask.1 (single p.1) ++ selected mask.2.1 (single p.2) ++
    selected mask.2.2 (product p.1 p.2),rhs⟩

theorem row_exact (p : Pair) (m : Word) (rhs : Bool) (a : Assignment) :
    (row p m rhs).Holds a ↔ value m (read p a) = rhs := by
  have eval (use : Bool) (v : Nat) : ((selected use v).map a).sum = (use && a v) := by
    cases use <;> simp [selected,Bool.zero_eq_false]
  simp only [row,AffineEquation.Holds,List.map_append,List.sum_append,eval,read,value,add_assoc]

def laws (p : Pair) (ws : List Word) : Equations :=
  masks.flatMap fun m => (bits.filter fun b => ws.all (fun w => value m w == b)).map (row p m)

theorem law_mem {p : Pair} {ws : List Word} {e : Eqn} :
    e ∈ laws p ws ↔ ∃ m b,e = row p m b ∧ ∀ w ∈ ws,value m w = b := by
  simp only [laws,List.mem_flatMap,List.mem_map,List.mem_filter,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨m,_,b,⟨_,works⟩,rfl⟩
    exact ⟨m,b,rfl,works⟩
  · rintro ⟨m,b,rfl,works⟩
    exact ⟨m,mem_masks m,b,⟨by cases b <;> decide,works⟩,rfl⟩

theorem laws_monotone (p : Pair) {ws vs : List Word} (sub : ws ⊆ vs) : laws p vs ⊆ laws p ws := by
  intro e he
  obtain ⟨m,b,rfl,works⟩ := law_mem.mp he
  exact law_mem.mpr ⟨m,b,rfl,fun w hw => works w (sub hw)⟩

theorem laws_sound {F : Equations} {p : Pair} {a : Assignment}
    (model : F.Holds a) (valid : genuine (read p a) = true) : (laws p (allowed F p)).Holds a := by
  intro e he
  obtain ⟨m,b,rfl,works⟩ := law_mem.mp he
  exact (row_exact ..).mpr (works _ (allowed_exact.mpr ⟨valid,a,model,rfl⟩))

def pairs (ns : Names) : List Pair :=
  ns.flatMap fun u => (ns.filter fun v => decide (u < v)).map fun v => (u,v)

theorem mem_pairs {ns : Names} {u v : Nat} : (u,v) ∈ pairs ns ↔ u ∈ ns ∧ v ∈ ns ∧ u < v := by
  simp only [pairs,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,⟨hy,h⟩,rfl,rfl⟩
    exact ⟨hx,hy,h⟩
  · rintro ⟨hu,hv,less⟩
    exact ⟨u,hu,v,⟨hv,less⟩,rfl,rfl⟩

abbrev Job := Equations × (List Pair × Equations)
abbrev Status := Equations × Bool

def prepare (p : Frames) : Job :=
  let ps := pairs (coordinateNames p)
  (lift p,ps,(ps.flatMap fun i => laws i []).dedup)

theorem pool_count (p : Frames) : (prepare p).2.2.length ≤ 16*(prepare p).2.1.length := by
  have per (uv : Pair) : (laws uv []).length = 16 := by simp [laws,masks,bits]
  have count (ps : List Pair) : (ps.flatMap fun uv => laws uv []).length = 16*ps.length := by
    induction ps with
    | nil => rfl
    | cons uv ps ih => simp [per,ih,Nat.mul_succ,Nat.add_comm]
  exact (List.dedup_sublist _).length_le.trans_eq (count _)

def install (q : Job) (pending : Equations) : Equations :=
  q.1 ++ q.2.2.filter (fun e => !pending.contains e)

def learn (F : Equations) (ps : List Pair) : Equations :=
  ps.flatMap fun p => laws p (allowed F p)

def pass (q : Job) (pending : Equations) : Equations :=
  let known := learn (install q pending) q.2.1
  pending.filter (fun e => !known.contains e)

theorem pass_sublist (q : Job) (pending : Equations) : (pass q pending).Sublist pending :=
  List.filter_sublist

def tick (q : Job) (s : Status) : Status :=
  if s.2 then
    let next := pass q s.1
    (next,next.length < s.1.length)
  else s

def finish (q : Job) : Status := (tick q)^[q.2.2.length] (q.2.2,true)

def close (p : Frames) : Equations :=
  let q := prepare p
  install q (finish q).1

theorem tick_sublist (q : Job) (s : Status) : (tick q s).1.Sublist s.1 := by
  by_cases go : s.2 = true
  · simpa [tick,go] using pass_sublist q s.1
  · simp [tick,go]

theorem iterate_sublist (q : Job) (n : Nat) (s : Status) : (((tick q)^[n] s).1).Sublist s.1 := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (tick_sublist ..).trans ih

theorem pass_fixed_of_length (q : Job) (pending : Equations)
    (len : pending.length ≤ (pass q pending).length) : pass q pending = pending :=
  (pass_sublist ..).eq_of_length (Nat.le_antisymm (pass_sublist ..).length_le len)

theorem iterate_fixed_after (q : Job) (fuel : Nat) (pending : Equations) (enough : pending.length ≤ fuel) :
    pass q (((tick q)^[fuel] (pending,true)).1) = ((tick q)^[fuel] (pending,true)).1 := by
  induction fuel generalizing pending with
  | zero =>
    have empty : pending = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    subst pending
    rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    by_cases strict : (pass q pending).length < pending.length
    · have next : tick q (pending,true) = (pass q pending,true) := by simp [tick,strict]
      rw [next]
      exact ih _ (by omega)
    · have stable := pass_fixed_of_length q pending (Nat.le_of_not_gt strict)
      have next : tick q (pending,true) = (pending,false) := by simp [tick,stable]
      rw [next,Function.iterate_fixed (show tick q (pending,false) = (pending,false) by rfl)]
      exact stable

theorem finish_fixed (q : Job) : pass q (finish q).1 = (finish q).1 :=
  iterate_fixed_after q q.2.2.length q.2.2 le_rfl

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductClosure
