import ResidualColourPaletteBoundarySharedWitness
import CslibFrontier.Computability.Complexity.Problems.XORSAT

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.Native

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open CrossingCore (slot triple_slots)

set_option maxRecDepth 6500
set_option maxHeartbeats 1250000

abbrev State := CNF Nat × AffineSystem Nat
abbrev encState := encPair encCNF XORSAT.encoding

def source (x : Nat) : Nat := 2*x
def left (i : Nat) : Nat := 4*i+1
def right (i : Nat) : Nat := 4*i+3

def carry (l : Literal Nat) : Literal Nat := (source l.1,l.2)

def rowBinary (q : Clause Nat × Nat) : CNF Nat :=
  [[(left q.2,false),carry (slot q.1 0)],[(right q.2,false),carry (slot q.1 1)]]

def rowAffine (q : Clause Nat × Nat) : AffineEquation Nat :=
  ⟨[left q.2,right q.2,source (slot q.1 2).1],(slot q.1 2).2⟩

def compile (f : CNF Nat) : State := (f.zipIdx.flatMap rowBinary,f.zipIdx.map rowAffine)

def Holds (p : State) (a : Nat → Bool) : Prop := p.1.eval a = true ∧ p.2.Holds a

def Feasible (p : State) : Prop := ∃ a,Holds p a

theorem compile_counts (f : CNF Nat) :
    (compile f).1.length = 2 * f.length ∧ (compile f).2.length = f.length := by
  have bin : (f.zipIdx.flatMap rowBinary).length = 2 * f.zipIdx.length := by
    induction f.zipIdx with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.flatMap_cons,List.length_append,rowBinary,List.length_cons,List.length_nil,ih]
      omega
  simpa [compile] using bin

theorem compile_width (f : CNF Nat) :
    (∀ r ∈ (compile f).1,r.length = 2) ∧ (∀ e ∈ (compile f).2,e.vars.length = 3) := by
  constructor
  · intro r hr
    obtain ⟨q,_,emitted⟩ := List.mem_flatMap.mp hr
    rcases List.mem_pair.mp emitted with rfl | rfl <;> rfl
  · intro e he
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp he
    rfl

theorem helper_names (n : Nat) :
    ((List.range n).flatMap fun i => [left i,right i]).Nodup ∧
      ((List.range n).flatMap fun i => [left i,right i]).length = 2*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.mul_succ,List.length_append]
    refine ⟨?_,by simp [ih.2]⟩
    apply List.nodup_append.mpr
    have apart : left n ≠ right n := by unfold left right; omega
    refine ⟨ih.1,by simp [apart],?_⟩
    intro x hx y hx' same
    subst y
    obtain ⟨j, index, one⟩ := List.mem_flatMap.mp hx
    have small := List.mem_range.mp index
    rcases List.mem_pair.mp one with rfl | rfl <;>
      rcases List.mem_pair.mp hx' with same | same <;> unfold left right at * <;> omega

theorem helpers_avoid_source (i x : Nat) : left i ≠ source x ∧ right i ≠ source x := by
  unfold left right source
  omega

private theorem binary_value (q : Clause Nat × Nat) (a : Nat → Bool) :
    (rowBinary q).eval a = true ↔
      (a (left q.2) = false ∨ Literal.eval (a ∘ source) (slot q.1 0) = true) ∧
      (a (right q.2) = false ∨ Literal.eval (a ∘ source) (slot q.1 1) = true) := by
  simp [rowBinary,CNF.eval_cons,Clause.eval_cons,Bool.or_eq_true,Literal.eval,carry]

private theorem affine_value (q : Clause Nat × Nat) (a : Nat → Bool) :
    (rowAffine q).Holds a ↔
      (a (left q.2) ^^ a (right q.2) ^^ Literal.eval (a ∘ source) (slot q.1 2)) = true := by
  rcases same : slot q.1 2 with ⟨v,b⟩
  cases h₁ : a (left q.2) <;> cases h₂ : a (right q.2) <;>
    cases h₃ : a (source v) <;> cases b <;>
      simp [rowAffine,AffineEquation.Holds,same,Literal.eval,h₁,h₂,h₃,Bool.add_eq_xor,Bool.zero_eq_false]

private theorem clause_value (a : Nat → Bool) {c : Clause Nat} (three : c.length = 3) :
    c.eval a = (Literal.eval a (slot c 0) || Literal.eval a (slot c 1) || Literal.eval a (slot c 2)) := by
  conv_lhs => rw [triple_slots three]
  simp [Clause.eval_cons,Bool.or_assoc]

private theorem rows_exact (f : CNF Nat) (a : Nat → Bool) :
    Holds (compile f) a ↔ ∀ q ∈ f.zipIdx,(rowBinary q).eval a = true ∧ (rowAffine q).Holds a := by
  simp only [Holds,compile,CNF.eval_flatMap_eq_true_iff,AffineSystem.Holds,List.forall_mem_map]
  exact ⟨fun ⟨b,e⟩ q used => ⟨b q used,e q used⟩,
    fun all => ⟨fun q used => (all q used).1,fun q used => (all q used).2⟩⟩

theorem compile_holds_congr {f : CNF Nat} {a b : Nat → Bool} (visible : a ∘ source = b ∘ source)
    (hidden : ∀ i < f.length,a (left i) = b (left i) ∧ a (right i) = b (right i)) :
    Holds (compile f) a ↔ Holds (compile f) b := by
  rw [rows_exact,rows_exact]
  constructor <;> intro h q used
  all_goals
    have pos : q.2 < f.length :=
      (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp used)).1
    obtain ⟨first,last⟩ := hidden q.2 pos
    simpa only [binary_value,affine_value,visible,first,last] using h q used

private def lift (f : CNF Nat) (a : Nat → Bool) (pick : Clause Nat → Bool × Bool) (x : Nat) : Bool :=
  if x % 2 = 0 then a (x/2)
  else
    let pair := pick (f.getD (x/4) [])
    if x % 4 = 1 then pair.1 else pair.2

private theorem lift_source (f : CNF Nat) (a : Nat → Bool) (pick : Clause Nat → Bool × Bool) :
    lift f a pick ∘ source = a := by
  funext x
  change lift f a pick (source x) = a x
  have low : source x % 2 = 0 := by unfold source; omega
  have read : source x / 2 = x := by unfold source; omega
  simp [lift,low,read]

private theorem lift_choices {f : CNF Nat} {q : Clause Nat × Nat} (used : q ∈ f.zipIdx)
    (a : Nat → Bool) (pick : Clause Nat → Bool × Bool) :
    (lift f a pick (left q.2),lift f a pick (right q.2)) = pick q.1 := by
  obtain ⟨c,i⟩ := q
  have src : f[i]? = some c := List.mem_zipIdx_iff_getElem?.mp used
  have l₂ : left i % 2 ≠ 0 := by unfold left; omega
  have l₄ : left i % 4 = 1 := by unfold left; omega
  have li : left i / 4 = i := by unfold left; omega
  have r₂ : right i % 2 ≠ 0 := by unfold right; omega
  have r₄ : right i % 4 ≠ 1 := by unfold right; omega
  have ri : right i / 4 = i := by unfold right; omega
  simp [lift,l₂,l₄,li,r₂,r₄,ri,List.getD_eq_getElem?_getD,src]

private theorem choice_valid (p q r : Bool) (ok : (p || q || r) = true) :
    (((!r && p) = false ∨ p = true) ∧ ((!r && !p) = false ∨ q = true)) ∧
      ((!r && p) ^^ (!r && !p) ^^ r) = true := by
  cases p <;> cases q <;> cases r <;> simp_all

theorem compile_project (f : CNF Nat) (width : ∀ c ∈ f,c.length = 3) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b,Holds (compile f) b ∧ b ∘ source = a := by
  constructor
  · intro yes
    let pick (c : Clause Nat) : Bool × Bool :=
      let p := Literal.eval a (slot c 0)
      let r := Literal.eval a (slot c 2)
      (!r && p,!r && !p)
    let w := lift f a pick
    have reads : w ∘ source = a := lift_source f a pick
    refine ⟨w,(rows_exact _ _).mpr ?_,reads⟩
    intro q used
    have present : q.1 ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp used)
    have known := (CNF.eval_eq_true_iff ..).mp yes q.1 present
    have choices := lift_choices used a pick
    have l : w (left q.2) = (pick q.1).1 := congrArg Prod.fst choices
    have r : w (right q.2) = (pick q.1).2 := congrArg Prod.snd choices
    rw [clause_value a (width _ present)] at known
    rw [binary_value,affine_value,reads,l,r]
    exact choice_valid _ _ _ known
  · rintro ⟨b,model,reads⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp hc
    have used : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atIndex
    obtain ⟨bin,aff⟩ := (rows_exact _ _).mp model (c,i) used
    apply (clause_value a (width c hc)).trans
    apply (two_choice_bits _ _ _).mpr
    rw [binary_value,reads] at bin
    rw [affine_value,reads] at aff
    exact ⟨_,_,bin.1,bin.2,aff⟩

theorem isolated_parts_project (f : CNF Nat) (a : Nat → Bool) :
    (∃ b,(compile f).1.eval b = true ∧ b ∘ source = a) ∧
    (∃ b,(compile f).2.Holds b ∧ b ∘ source = a) := by
  let bin : Clause Nat → Bool × Bool := fun _ => (false,false)
  let aff (c : Clause Nat) : Bool × Bool := (!Literal.eval a (slot c 2),false)
  have reads (pick : Clause Nat → Bool × Bool) := lift_source f a pick
  constructor
  · refine ⟨lift f a bin,?_,reads bin⟩
    change CNF.eval (lift f a bin) (f.zipIdx.flatMap rowBinary) = true
    rw [CNF.eval_flatMap_eq_true_iff]
    intro q used
    have choices := lift_choices used a bin
    have l : lift f a bin (left q.2) = false := congrArg Prod.fst choices
    have r : lift f a bin (right q.2) = false := congrArg Prod.snd choices
    rw [binary_value,l,r]
    simp [bin]
  · refine ⟨lift f a aff,?_,reads aff⟩
    change AffineSystem.Holds (f.zipIdx.map rowAffine) (lift f a aff)
    rw [AffineSystem.Holds,List.forall_mem_map]
    intro q used
    have choices := lift_choices used a aff
    have l : lift f a aff (left q.2) = (aff q.1).1 := congrArg Prod.fst choices
    have r : lift f a aff (right q.2) = (aff q.1).2 := congrArg Prod.snd choices
    rw [affine_value,reads aff,l,r]
    cases h : Literal.eval a (slot q.1 2) <;> simp [aff,h]

private abbrev L := encPair encNat encBool
private abbrev R := encList L
private abbrev Q := encPair R encUnary

@[fun_prop] private theorem source_poly : ComputableInPolyTime source encNat encNat := by
  unfold source
  fun_prop

@[fun_prop] private theorem left_poly : ComputableInPolyTime left encUnary encNat := by
  have binary : ComputableInPolyTime left encNat encNat := by unfold left; fun_prop
  exact binary.comp unary_to_binary

@[fun_prop] private theorem right_poly : ComputableInPolyTime right encUnary encNat := by
  have binary : ComputableInPolyTime right encNat encNat := by unfold right; fun_prop
  exact binary.comp unary_to_binary

@[fun_prop] private theorem carry_poly : ComputableInPolyTime carry L L := by
  unfold carry
  fun_prop

@[fun_prop] private theorem slot_poly (n : Nat) :
    ComputableInPolyTime (fun c => slot c n) R L := by
  unfold slot
  rw [show (fun c : Clause Nat => List.getD c n (0,true)) = (fun c => (c[n]?).getD (0,true)) by
    funext c
    rw [List.getD_eq_getElem?_getD]]
  exact listGetDWithInput id' (const n) (0,true)

private theorem row_binary_poly : ComputableInPolyTime rowBinary Q encCNF := by
  unfold rowBinary
  fun_prop

private theorem row_affine_poly : ComputableInPolyTime rowAffine Q (encAffineEquation encNat) := by
  unfold rowAffine
  fun_prop

attribute [local irreducible] ComputableInPolyTime rowBinary rowAffine in
theorem compile_poly : ComputableInPolyTime compile encCNF encState := by
  have indexed : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx) encCNF (encList Q) := zipIdx R
  have emit := (flatten R).comp ((ComputableInPolyTime.map row_binary_poly).comp indexed)
  have binary : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.flatMap rowBinary) encCNF (encList R) := by
    simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using emit
  exact binary.prod ((ComputableInPolyTime.map row_affine_poly).comp indexed)

def encode (f : CNF Nat) : State := compile (SupportBlindReduction.reduceThreeSAT (toThreeSAT f))

theorem encode_poly : ComputableInPolyTime encode encCNF encState :=
  compile_poly.comp (SupportBlindReduction.reduceThreeSAT_poly.comp computableInPolyTime_toThreeSAT)

theorem encode_exact (f : CNF Nat) : Feasible (encode f) ↔ f.Satisfiable := by
  let g := SupportBlindReduction.reduceThreeSAT (toThreeSAT f)
  have shape := SupportBlindReduction.reduceThreeSAT_shape (toThreeSAT f)
  have first : Feasible (compile g) ↔ g.Satisfiable := by
    constructor
    · rintro ⟨b,h⟩
      exact ⟨b ∘ source,(compile_project g (fun c hc => (shape.1 c hc).1) _).mpr ⟨b,h,rfl⟩⟩
    · rintro ⟨a,h⟩
      obtain ⟨b,hb,_⟩ := (compile_project g (fun c hc => (shape.1 c hc).1) _).mp h
      exact ⟨b,hb⟩
  have same := SupportBlindReduction.reduceThreeSAT_correct (toThreeSAT f)
  change toThreeSAT f ∈ ThreeSAT ↔ DistinctSupports.DistinctThree g ∧ g.Satisfiable at same
  rw [and_iff_right shape] at same
  exact first.trans (same.symm.trans ((mem_ThreeSAT_toThreeSAT_iff f).trans mem_SAT))

def JointSAT : Set State := {q | Feasible q}

theorem joint_np_hard : NPHard encState JointSAT :=
  CookLevin.SAT_npComplete.2.trans ⟨encode,encode_poly,fun f => mem_SAT.trans (encode_exact f).symm⟩

theorem P_eq_NP_of_joint_decider (solve : State → Bool)
    (poly : ComputableInPolyTime solve encState encBool)
    (exactOut : ∀ f,solve (encode f) = true ↔ Feasible (encode f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  exact mem_P.mpr ⟨solve ∘ encode,poly.comp encode_poly,fun f => mem_SAT.trans
    (((exactOut f).trans (encode_exact f)).symm)⟩

private def cube (sign : Bool) : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,sign)]]

theorem matched_native_controls :
    Feasible (compile (cube false)) ∧ ¬ Feasible (compile (cube true)) ∧
    ∀ sign, (compile (cube sign)).1.Satisfiable ∧ XORSAT.Satisfiable (compile (cube sign)).2 := by
  have width (sign : Bool) : ∀ c ∈ cube sign,c.length = 3 := by
    intro c hc
    simp only [cube,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have ok : (cube false).eval (fun _ => false) = true := by decide +kernel
  obtain ⟨b,yes,_⟩ := (compile_project (cube false) (width false) _).mp ok
  refine ⟨⟨b,yes⟩,?_ ,?_⟩
  · rintro ⟨a,model⟩
    have yes := (compile_project (cube true) (width true) (a ∘ source)).mpr ⟨a,model,rfl⟩
    let v := a ∘ source
    change (cube true).eval v = true at yes
    cases x : v 0 <;> cases y : v 1 <;> cases z : v 2 <;>
      simp [cube,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z] at yes
  · intro sign
    obtain ⟨⟨b,hb,_⟩,⟨a,ha,_⟩⟩ := isolated_parts_project (cube sign) (fun _ => false)
    exact ⟨⟨b,hb⟩,⟨a,ha⟩⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.Native
