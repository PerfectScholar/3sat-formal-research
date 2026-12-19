import ResidualTernarySharedControlsBarrier

/-! Exact recognition of source-preserving sharing carries the full source decision. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context.Barrier

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffinePropagationBarrier (original selector pickLiteral pick_exact lifted)
open PhaseJoin.AffinePropagationBarrier.Joint (selectName selectName_original selectName_selectors)

def probeZero : Row := (((0,false),(2,true),(3,true)),(0,false))

def probeOne : Row := (((0,false),(6,true),(7,true)),(0,false))

def gateFront (p : Clause Nat × Nat) : Row :=
  (((0,false),lifted (pickLiteral p.1 0),(selector p.2 0,true)),(2*p.2+1,false))

def gateBack (p : Clause Nat × Nat) : Row :=
  (((selector p.2 0,false),lifted (pickLiteral p.1 1),lifted (pickLiteral p.1 2)),(2*p.2+2,false))

def gate (p : Clause Nat × Nat) : Input := [gateFront p,gateBack p]

def body (f : CNF Nat) : Input := f.zipIdx.flatMap gate

def encode (f : CNF Nat) : Input := probeZero :: probeOne :: body f

private theorem zip_unique {f : CNF Nat} {p q : Clause Nat × Nat}
    (hp : p ∈ f.zipIdx) (hq : q ∈ f.zipIdx) (same : p.2 = q.2) : p = q := by
  obtain ⟨c,i⟩ := p
  obtain ⟨d,j⟩ := q
  change i = j at same
  subst j
  obtain ⟨hi,readC⟩ := List.mem_zipIdx' hp
  obtain ⟨_,readD⟩ := List.mem_zipIdx' hq
  have eq : c = d := readC.trans readD.symm
  subst d
  rfl

private theorem body_zero {f : CNF Nat} {r : Row} (hr : r ∈ body f) : r.2.1 ≠ 0 := by
  obtain ⟨p,_,where'⟩ := List.mem_flatMap.mp hr
  have part : r = gateFront p ∨ r = gateBack p := by simpa [gate] using where'
  rcases part with rfl | rfl <;> simp [gateFront,gateBack]

private theorem body_unique {f : CNF Nat} {r s : Row} (hr : r ∈ body f) (hs : s ∈ body f)
    (same : r.2.1 = s.2.1) : r = s := by
  obtain ⟨p,hp,row⟩ := List.mem_flatMap.mp hr
  obtain ⟨q,hq,other⟩ := List.mem_flatMap.mp hs
  have left : r = gateFront p ∨ r = gateBack p := by simpa [gate] using row
  have right : s = gateFront q ∨ s = gateBack q := by simpa [gate] using other
  rcases left with rfl | rfl <;> rcases right with rfl | rfl
  · exact congrArg gateFront (zip_unique hp hq (by simpa [gateFront] using same))
  · simp [gateFront,gateBack] at same
    omega
  · simp [gateFront,gateBack] at same
    omega
  · exact congrArg gateBack (zip_unique hp hq (by simpa [gateBack] using same))

private theorem parts {f : CNF Nat} {r : Row} (hr : r ∈ encode f) :
    r = probeZero ∨ r = probeOne ∨ r ∈ body f := by
  simpa only [encode,List.mem_cons] using hr

theorem one_shared_pair (f : CNF Nat) {r s : Row} (hr : r ∈ encode f) (hs : s ∈ encode f)
    (different : r ≠ s) (same : r.2.1 = s.2.1) :
    (r = probeZero ∧ s = probeOne) ∨ (r = probeOne ∧ s = probeZero) := by
  rcases parts hr with rfl | rfl | hr <;> rcases parts hs with rfl | rfl | hs
  · exact (different rfl).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact (body_zero hs same.symm).elim
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (different rfl).elim
  · exact (body_zero hs same.symm).elim
  · exact (body_zero hr same).elim
  · exact (body_zero hr same).elim
  · exact (different (body_unique hr hs same)).elim

def Gate (on x y z t : Bool) : Prop :=
  (!on || x || t) = true ∧ (!t || y || z) = true

private theorem gate_lift (on x y z : Bool) (ok : on = true → (x || y || z) = true) :
    Gate on x y z (on && !x) := by
  cases on <;> cases x <;> cases y <;> cases z <;> simp_all [Gate]

private theorem gate_read (x y z t : Bool) (ok : Gate true x y z t) : (x || y || z) = true := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all [Gate]

private theorem gate_eval (a : Nat → Bool) (p : Clause Nat × Nat) :
    (literals (gateFront p).1).eval a = true ∧ (literals (gateBack p).1).eval a = true ↔
      Gate (a 0) ((pickLiteral p.1 0).eval (a ∘ original)) ((pickLiteral p.1 1).eval (a ∘ original))
        ((pickLiteral p.1 2).eval (a ∘ original)) (a (selector p.2 0)) := by
  simp [gateFront,gateBack,literals,lifted,Clause.eval_cons,Literal.eval,Function.comp_apply,Gate,
    Bool.or_assoc]

theorem encode_eval (f : CNF Nat) (a : Nat → Bool) :
    (source (encode f)).eval a = true ↔
      (literals probeZero.1).eval a = true ∧ (literals probeOne.1).eval a = true ∧
      ∀ p ∈ f.zipIdx, Gate (a 0) ((pickLiteral p.1 0).eval (a ∘ original))
        ((pickLiteral p.1 1).eval (a ∘ original)) ((pickLiteral p.1 2).eval (a ∘ original))
        (a (selector p.2 0)) := by
  simp only [source,encode,body,CNF.eval_eq_true_iff,List.forall_mem_map,List.forall_mem_cons,
    List.forall_mem_flatMap,gate,List.not_mem_nil,false_implies,implies_true,and_true,gate_eval]

private def data (f : CNF Nat) (a : Nat → Bool) (on : Bool) (i : Nat) : Point :=
  (on && !((pickLiteral (f.getD i []) 0).eval a),decide (i = 0),decide (i = 1))

def install (f : CNF Nat) (a : Nat → Bool) (on : Bool) (v : Nat) : Bool :=
  if v = 0 then on else selectName a (data f a on) v

private theorem install_orig (f : CNF Nat) (a : Nat → Bool) (on : Bool) : install f a on ∘ original = a := by
  funext v
  have different : original v ≠ 0 := by unfold original; omega
  have read := congrFun (selectName_original a (data f a on)) v
  simpa only [Function.comp_apply,install,ite_eq_right different] using read

private theorem install_aux (f : CNF Nat) (a : Nat → Bool) (on : Bool) {p : Clause Nat × Nat}
    (hp : p ∈ f.zipIdx) :
    install f a on (selector p.2 0) = (on && !((pickLiteral p.1 0).eval a)) := by
  obtain ⟨hi,eq⟩ := List.mem_zipIdx' hp
  have read : f.getD p.2 [] = p.1 := (List.getD_eq_getElem _ _ hi).trans eq.symm
  have other : selector p.2 0 ≠ 0 := by unfold selector; omega
  have trip := selectName_selectors a (data f a on) p.2
  have first : selectName a (data f a on) (selector p.2 0) = (data f a on p.2).1 :=
    congrArg Prod.fst trip
  simpa only [install,ite_eq_right other,data,read] using first

private theorem install_zero (f : CNF Nat) (a : Nat → Bool) (on : Bool) :
    value (install f a on) probeZero.1 = (!on,true,false) := by
  cases on <;> rfl

private theorem install_one (f : CNF Nat) (a : Nat → Bool) (on : Bool) :
    value (install f a on) probeOne.1 = (!on,false,true) := by
  cases on <;> rfl

theorem install_model (f : CNF Nat) (a : Nat → Bool) (on : Bool)
    (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) (sat : on = true → f.eval a = true) :
    (source (encode f)).eval (install f a on) = true := by
  apply (encode_eval ..).mpr
  constructor
  · rw [source_eval,install_zero]
    cases on <;> rfl
  constructor
  · rw [source_eval,install_one]
    cases on <;> rfl
  · intro p hp
    have gateBit : install f a on 0 = on := rfl
    rw [gateBit,install_orig,install_aux f a on hp]
    apply gate_lift
    intro enabled
    obtain ⟨hi,eq⟩ := List.mem_zipIdx' hp
    have hp' : p.1 ∈ f := eq.symm ▸ List.getElem_mem hi
    have model := (CNF.eval_eq_true_iff ..).mp (sat enabled) p.1 hp'
    rwa [pick_exact a (valid p.1 hp').1 (valid p.1 hp').2] at model

theorem encode_satisfiable (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) :
    (source (encode f)).Satisfiable :=
  ⟨_,install_model f (fun _ => false) false valid (by simp)⟩

private theorem indexed_of_mem {f : CNF Nat} {c : Clause Nat} (hc : c ∈ f) :
    ∃ i, (c,i) ∈ f.zipIdx := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  have slot : i < f.zipIdx.length := by simpa using hi
  exact ⟨i,by simpa using List.getElem_mem slot⟩

theorem true_branch (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3)
    (a : Nat → Bool) (model : (source (encode f)).eval a = true) (on : a 0 = true) :
    f.eval (a ∘ original) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨i,hi⟩ := indexed_of_mem hc
  have test := (encode_eval f a).mp model |>.2.2 (c,i) hi
  rw [on] at test
  rw [pick_exact (a ∘ original) (valid c hc).1 (valid c hc).2]
  exact gate_read _ _ _ _ test

private theorem exclusive (p : Point) (twist : Bool) (left : force p twist false = true) :
    force p twist true ≠ true := by
  intro right
  have no := (Bool.and_eq_true_iff.mp left).2
  have yes := (Bool.and_eq_true_iff.mp right).1
  change !(allowed p (true ^^ twist)) = true at no
  rw [yes] at no
  contradiction

private theorem head_true (p : Point) (head : p.1 = true) : force p false false ≠ true := by
  obtain ⟨x,y,z⟩ := p
  cases x <;> cases y <;> cases z <;> simp_all [force,allowed]

private theorem off_compatible (f : CNF Nat) (a : Nat → Bool) (off : a 0 = false) : Compatible (encode f) a := by
  intro r hr s hs tag left
  by_cases eq : r = s
  · subst s
    exact exclusive _ _ left
  · rcases one_shared_pair f hr hs eq tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (head_true (value a probeZero.1) (by simp [value,probeZero,Literal.eval,off]) left).elim
    · exact (head_true (value a probeOne.1) (by simp [value,probeOne,Literal.eval,off]) left).elim

theorem encode_exact (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) :
    PreservesAll (encode f) ↔ ¬ f.Satisfiable := by
  constructor
  · intro preserves
    rintro ⟨a,yes⟩
    let b := install f a true
    have sat : (source (encode f)).eval b = true := install_model f a true valid (fun _ => yes)
    have compatible := ((projection (encode f) b).mp (preserves b sat)).2
    have first : force (value b probeZero.1) probeZero.2.2 false = true := by
      rw [install_zero f a true]
      rfl
    have second : force (value b probeOne.1) probeOne.2.2 true = true := by
      rw [install_one f a true]
      rfl
    exact compatible probeZero (by simp [encode]) probeOne (by simp [encode]) rfl first second
  · intro no a model
    have off : a 0 = false := Bool.eq_false_iff.mpr fun on =>
      no ⟨a ∘ original,true_branch f valid a model on⟩
    exact (projection (encode f) a).mpr ⟨model,off_compatible f a off⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context.Barrier
