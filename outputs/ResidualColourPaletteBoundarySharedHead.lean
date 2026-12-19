import ResidualColourPaletteBoundarySharedWitnessNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.SharedHead

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Native (State source left right carry)

set_option maxRecDepth 6500
set_option maxHeartbeats 1150000

abbrev Head := Literal Nat × Literal Nat
abbrev View := Head × Literal Nat

def views (c : Clause Nat) : List View :=
  match c with
  | [p,q,r] => [((p,q),r),((p,r),q),((q,r),p)]
  | _ => []

def fitsHead (k : Head) (v : View) : Bool :=
  (v.1 == k) || ((v.1.2,v.1.1) == k)

def tailAt (k : Head) (c : Clause Nat) : Option (Literal Nat) :=
  ((views c).find? (fitsHead k)).map Prod.snd

def tailRows (f : CNF Nat) (k : Head) : List (Literal Nat) := f.filterMap (tailAt k)

def remaining (f : CNF Nat) (k : Head) : CNF Nat := f.filter fun c => !(tailAt k c).isSome

def candidates (f : CNF Nat) : List Head := f.flatMap fun c => (views c).map Prod.fst

def profitable (q : CNF Nat × Head) : Bool := decide (2 ≤ (tailRows q.1 q.2).length)

def pick (f : CNF Nat) : Option Head := (candidates f).find? fun k => profitable (f,k)

theorem candidate_count (f : CNF Nat) : (candidates f).length ≤ 3 * f.length := by
  have atMostThree (c : Clause Nat) : (views c).length ≤ 3 := by
    rcases c with _ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,cs⟩⟩⟩⟩ <;> simp [views]
  induction f with
  | nil => decide
  | cons c f ih =>
    have row := atMostThree c
    simp only [candidates,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    omega

theorem pick_none_iff (f : CNF Nat) :
    pick f = none ↔ ∀ k ∈ candidates f,(tailRows f k).length < 2 := by
  rw [pick,List.find?_eq_none]
  simp [profitable]

theorem picked_profitable {f : CNF Nat} {k : Head} (chosen : pick f = some k) :
    2 ≤ (tailRows f k).length :=
  of_decide_eq_true (List.find?_some (p := fun k => profitable (f,k)) chosen)

theorem tail_eval {k : Head} {c : Clause Nat} {t : Literal Nat} (seen : tailAt k c = some t)
    (a : Nat → Bool) :
    c.eval a = (k.1.eval a || k.2.eval a || t.eval a) := by
  obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp seen
  have listed := List.mem_of_find?_eq_some found
  have fits := List.find?_some found
  have oriented : v.1 = k ∨ (v.1.2,v.1.1) = k := by
    simpa only [fitsHead,Bool.or_eq_true,beq_iff_eq] using fits
  rcases c with _ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,cs⟩⟩⟩⟩ <;>
    simp only [views,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl <;> rcases oriented with h | h <;> subst k <;>
    simp [Clause.eval_cons,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

theorem partition_length (f : CNF Nat) (k : Head) :
    (remaining f k).length + (tailRows f k).length = f.length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    cases hit : tailAt k c <;> simp [remaining,tailRows,hit] at ih ⊢ <;> omega

theorem parts_eval (f : CNF Nat) (k : Head) (a : Nat → Bool) :
    f.eval a = true ↔
      (remaining f k).eval a = true ∧ ∀ t ∈ tailRows f k,(k.1.eval a || k.2.eval a || t.eval a) = true := by
  constructor
  · intro yes
    have all := (CNF.eval_eq_true_iff ..).mp yes
    refine ⟨(CNF.eval_eq_true_iff ..).mpr (fun c hc => all c (List.mem_filter.mp hc).1),?_⟩
    intro t ht
    obtain ⟨c,hc,used⟩ := List.mem_filterMap.mp ht
    exact (tail_eval used a).symm.trans (all c hc)
  · rintro ⟨short,tails⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    cases view : tailAt k c with
    | none =>
      exact (CNF.eval_eq_true_iff ..).mp short c (List.mem_filter.mpr ⟨hc,by simp [view]⟩)
    | some t =>
      exact (tail_eval view a).trans (tails t (List.mem_filterMap.mpr ⟨c,hc,view⟩))

def gateRows (n : Nat) (k : Head) : CNF Nat :=
  [[(source k.1.1,!k.1.2),(left n,true)],[(right n,false),carry k.1]]

def gateEquation (n : Nat) (k : Head) : AffineEquation Nat :=
  ⟨[right n,left n,source k.1.1,source k.2.1], k.1.2 ^^ k.2.2⟩

def fans (n : Nat) (ts : List (Literal Nat)) : CNF Nat :=
  ts.map fun t => [(left n,true),carry t]

def factor (f : CNF Nat) (k : Head) : State :=
  let rest := Native.compile (remaining f k)
  (rest.1 ++ gateRows f.length k ++ fans f.length (tailRows f k),
   rest.2 ++ [gateEquation f.length k])

def compress (f : CNF Nat) : State :=
  (pick f).elim (Native.compile f) (factor f)

theorem gate_exact (n : Nat) (k : Head) (b : Nat → Bool) :
    (gateRows n k).eval b = true ∧ (gateEquation n k).Holds b ↔
      b (left n) = (k.1.eval (b ∘ source) || k.2.eval (b ∘ source)) ∧
      b (right n) = (b (left n) ^^ k.1.eval (b ∘ source) ^^ k.2.eval (b ∘ source)) := by
  rcases k with ⟨⟨x,sx⟩,⟨y,sy⟩⟩
  have check : ∀ s w p q sx sy : Bool,
      ((p = !sx ∨ s = true) ∧ (w = false ∨ p = sx)) ∧ (w ^^ s ^^ p ^^ q) = (sx ^^ sy) ↔
        s = ((p == sx) || (q == sy)) ∧ w = (s ^^ (p == sx) ^^ (q == sy)) := by decide +kernel
  have eq := check (b (left n)) (b (right n)) (b (source x)) (b (source y)) sx sy
  simpa [gateRows,gateEquation,carry,AffineEquation.Holds,CNF.eval_cons,Clause.eval_cons,
    Literal.eval,Bool.or_eq_true,Bool.add_eq_xor,Bool.zero_eq_false,← Bool.bne_eq_xor] using eq

private theorem fan_eval (n : Nat) (ts : List (Literal Nat)) (b : Nat → Bool) :
    (fans n ts).eval b = true ↔ ∀ t ∈ ts,(b (left n) || t.eval (b ∘ source)) = true := by
  rw [fans,CNF.eval_map_eq_true_iff]
  apply forall_congr'
  intro t
  cases t
  simp [carry,Clause.eval_cons,Literal.eval]

private theorem factor_holds (f : CNF Nat) (k : Head) (b : Nat → Bool) :
    Native.Holds (factor f k) b ↔ Native.Holds (Native.compile (remaining f k)) b ∧
      ((gateRows f.length k).eval b = true ∧ (gateEquation f.length k).Holds b) ∧
      (fans f.length (tailRows f k)).eval b = true := by
  unfold Native.Holds factor
  simp only [CNF.eval_append,Bool.and_eq_true,AffineSystem.Holds,List.forall_mem_append,
    List.forall_mem_singleton]
  tauto

theorem factor_project (f : CNF Nat) (k : Head) (width : ∀ c ∈ f,c.length = 3) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b,Native.Holds (factor f k) b ∧ b ∘ source = a := by
  let g := remaining f k
  let n := f.length
  have gWidth : ∀ c ∈ g,c.length = 3 := fun c hc => width c (List.mem_filter.mp hc).1
  constructor
  · intro yes
    obtain ⟨ordinary,tails⟩ := (parts_eval f k a).mp yes
    obtain ⟨b,okay,reads⟩ := (Native.compile_project g gWidth a).mp ordinary
    let s := k.1.eval a || k.2.eval a
    let w := s ^^ k.1.eval a ^^ k.2.eval a
    let full (x : Nat) := if x = left n then s else if x = right n then w else b x
    have fullReads : full ∘ source = a := by
      rw [← reads]
      funext x
      have ⟨nl,nr⟩ := Native.helpers_avoid_source n x
      simp [full,Ne.symm nl,Ne.symm nr]
    have lengthBound : g.length ≤ n := (List.length_filter_le _ _)
    have stays (i : Nat) (hi : i < g.length) :
        full (left i) = b (left i) ∧ full (right i) = b (right i) := by
      have small := hi.trans_le lengthBound
      have l₁ : left i ≠ left n := by unfold left; omega
      have l₂ : left i ≠ right n := by unfold left right; omega
      have r₁ : right i ≠ left n := by unfold left right; omega
      have r₂ : right i ≠ right n := by unfold right; omega
      simp [full,l₁,l₂,r₁,r₂]
    have sep : right n ≠ left n := by unfold left right; omega
    have out : full (left n) = s := by simp [full]
    have extra : full (right n) = w := by simp [full,sep]
    refine ⟨full,(factor_holds f k full).mpr ⟨?_,?_,?_⟩,fullReads⟩
    · exact (Native.compile_holds_congr (fullReads.trans reads.symm) stays).mpr okay
    · rw [gate_exact,fullReads,out,extra]
      exact ⟨rfl,rfl⟩
    · rw [fan_eval,fullReads,out]
      exact tails
  · rintro ⟨b,model,reads⟩
    obtain ⟨ordinary,gate,tail⟩ := (factor_holds f k b).mp model
    have label := (gate_exact n k b).mp gate
    rw [reads] at label
    apply (parts_eval f k a).mpr
    refine ⟨(Native.compile_project g gWidth a).mpr ⟨b,ordinary,reads⟩,?_⟩
    rw [fan_eval,reads,label.1] at tail
    exact tail

theorem compress_project (f : CNF Nat) (width : ∀ c ∈ f,c.length = 3) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b,Native.Holds (compress f) b ∧ b ∘ source = a := by
  cases found : pick f with
  | none => simpa [compress,found] using Native.compile_project f width a
  | some k => simpa [compress,found] using factor_project f k width a

theorem factor_counts (f : CNF Nat) (k : Head) :
    (factor f k).1.length + (tailRows f k).length = (Native.compile f).1.length + 2 ∧
      (factor f k).2.length + (tailRows f k).length = (Native.compile f).2.length + 1 ∧
      2 * ((remaining f k).length + 1) + 2 * (tailRows f k).length = 2 * f.length + 2 := by
  obtain ⟨bb,ba⟩ := Native.compile_counts (remaining f k)
  obtain ⟨fb,fa⟩ := Native.compile_counts f
  have partition := partition_length f k
  simp only [factor,List.length_append,gateRows,List.length_cons,List.length_nil,fans,List.length_map,bb,ba,fb,fa]
  omega

theorem factor_width (f : CNF Nat) (k : Head) :
    (∀ c ∈ (factor f k).1,c.length = 2) ∧ (∀ e ∈ (factor f k).2,e.vars.length ≤ 4) ∧
      (gateEquation f.length k).vars.length = 4 := by
  have old := Native.compile_width (remaining f k)
  refine ⟨?_,?_,rfl⟩
  · intro r listed
    simp only [factor,List.mem_append,or_assoc] at listed
    rcases listed with original | extra | fan
    · exact old.1 r original
    · rcases List.mem_pair.mp extra with rfl | rfl <;> rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp fan
      rfl
  · intro e he
    rcases List.mem_append.mp he with original | extra
    · exact (old.2 e original).le.trans (by decide)
    · have : e = gateEquation f.length k := List.mem_singleton.mp extra
      subst e
      exact Nat.le_refl 4

theorem profitable_counts {f : CNF Nat} {k : Head} (hit : pick f = some k) :
    (compress f).1.length ≤ (Native.compile f).1.length ∧
      (compress f).2.length < (Native.compile f).2.length ∧
      2 * ((remaining f k).length + 1) < 2 * f.length := by
  obtain ⟨bin,aff,helpers⟩ := factor_counts f k
  have m := picked_profitable hit
  rw [compress,hit,Option.elim_some]
  omega

def SharedDisjunction {I : Type*} (v : (Fin 2 ⊕ I) → Bool) : Prop :=
  ∀ i : I,v (.inl 0) = true ∨ v (.inl 1) = true ∨ v (.inr i) = true

theorem nonempty_block_needs_two {I H : Type*} [Finite H] [Subsingleton H] (tail : I)
    {B A : Set (((Fin 2 ⊕ I) ⊕ H) → Bool)}
    (binary : IsPolymorphism (Cslib.majority 3) B) (affine : IsPolymorphism (Cslib.parity 3) A) :
    ¬ (∀ v,SharedDisjunction v ↔ ∃ h : H → Bool,Sum.elim v h ∈ B ∩ A) := by
  intro represents
  let head (i : Fin 2) : Fin 3 := if i = 0 then 0 else 1
  let slots (i : Fin 2 ⊕ I) : Fin 3 := Sum.elim head (fun _ => 2) i
  let code (i : (Fin 2 ⊕ I) ⊕ H) : Fin 3 ⊕ H := Sum.elim (fun k => .inl (slots k)) Sum.inr i
  apply clause_needs_two_shared_variables (binary.substitute code) (affine.substitute code)
  intro v
  have equivalent : ClauseRelation v ↔ SharedDisjunction (v ∘ slots) := by
    constructor
    · rintro ⟨i,hi⟩ j
      fin_cases i
      · exact .inl hi
      · exact .inr (.inl hi)
      · exact .inr (.inr hi)
    · intro all
      rcases all tail with h | h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
  have same (h : H → Bool) : Sum.elim v h ∘ code = Sum.elim (v ∘ slots) h := by
    funext i
    cases i <;> rfl
  change ClauseRelation v ↔ ∃ h : H → Bool,
    Sum.elim v h ∘ code ∈ B ∧ Sum.elim v h ∘ code ∈ A
  rw [equivalent,represents]
  simp only [same,Set.mem_inter_iff]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.SharedHead
