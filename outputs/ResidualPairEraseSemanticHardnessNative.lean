import ResidualPairEraseSemanticHardness
import PvsNPNativeBridge

namespace CanonicalResidual.PairEraseSemantic

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (outsideRows phase)

set_option maxHeartbeats 650000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev J := encPair R U
private abbrev E := encPair C encBits

private theorem lift_poly : ComputableInPolyTime lift L L :=
  (binary_add' (binary_mul' (const 2) (fst N B)) (const 4)).prod (snd N B)

private theorem pack_poly : ComputableInPolyTime pack J C := by
  have readAt (j : Nat) : ComputableInPolyTime (fun p : Clause Nat × Nat => read p.1 j) J L := by
    simpa only [read,List.getD_eq_getElem?_getD] using
      listGetDWithInput (fst R U) (const (encOut := U) j) (0,false)
  have saved (j : Nat) := lift_poly.comp (readAt j)
  have branch := binary_add' (binary_mul' (const 2) (unary_to_binary.comp (snd R U))) (const 3)
  have pos := branch.prod (const (encOut := B) true)
  have neg := branch.prod (const (encOut := B) false)
  have nilRow : ComputableInPolyTime (fun _ : Clause Nat × Nat => ([] : Clause Nat)) J R := const []
  have first := cons' (const (encOut := L) (2,true)) (cons' (saved 0) (cons' pos nilRow))
  have second := cons' neg (cons' (saved 1) (cons' (saved 2) nilRow))
  exact cons' first (cons' second (const (encOut := C) []))

theorem guarded_poly : ComputableInPolyTime guarded C C :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => pack p) (zipIdx R) (pack_poly.comp (snd C J))

theorem raw_poly : ComputableInPolyTime raw C C :=
  listAppend' (const localBlock) guarded_poly

def emptyCube : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

theorem emptyCube_width : emptyCube.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

theorem emptyCube_unsat : ¬ emptyCube.Satisfiable := by
  rintro ⟨a,model⟩
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [emptyCube,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀,h₁,h₂] at model

def reduce (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then raw f else raw emptyCube

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite raw_poly (const (raw emptyCube))

theorem reduce_shape (f : CNF Nat) :
    (reduce f).IsExactThreeDistinct ∧ (reduce f).Satisfiable ∧
    (PairProjection.localRows (reduce f,pair) = localBlock) := by
  cases check : EUThreeSAT.syntaxCheck f
  · simpa [reduce,check] using ⟨raw_width emptyCube_width,raw_sat emptyCube,localRows_raw emptyCube⟩
  · have well := (EUThreeSAT.syntaxCheck_iff f).mp check
    simpa [reduce,check] using ⟨raw_width well,raw_sat f,localRows_raw f⟩

def language : Set (CNF Nat) := {f | CanErase f}

theorem reduce_exact (f : CNF Nat) : (reduce f) ∈ language ↔ f ∉ EUThreeSAT := by
  change CanErase (reduce f) ↔ ¬ (f.IsExactThreeDistinct ∧ f.Satisfiable)
  cases check : EUThreeSAT.syntaxCheck f
  · have no : ¬ f.IsExactThreeDistinct := fun h => Bool.false_ne_true (check.symm.trans ((EUThreeSAT.syntaxCheck_iff f).mpr h))
    simp [reduce,check,raw_exact emptyCube_width,emptyCube_unsat,no]
  · have well := (EUThreeSAT.syntaxCheck_iff f).mp check
    simp [reduce,check,raw_exact well,well]

def badAt (f : CNF Nat) (a : Nat → Bool) : Bool :=
  (outsideRows (f,pair)).eval a &&
    !(((phase (f,pair) false false).eval a || (phase (f,pair) false true).eval a) ||
      ((phase (f,pair) true false).eval a || (phase (f,pair) true true).eval a))

theorem badAt_exact (f : CNF Nat) (a : Nat → Bool) :
    badAt f a = true ↔ (outsideRows (f,pair)).eval a = true ∧
      ¬ ∃ x y : Bool, (phase (f,pair) x y).eval a = true := by
  have somePhase :
      (∃ x y : Bool, (phase (f,pair) x y).eval a = true) ↔
        (((phase (f,pair) false false).eval a || (phase (f,pair) false true).eval a) ||
          ((phase (f,pair) true false).eval a || (phase (f,pair) true true).eval a)) = true := by
    simp only [Bool.or_eq_true]
    constructor
    · rintro ⟨x,y,h⟩
      cases x <;> cases y
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | (h | h))
      · exact ⟨false,false,h⟩
      · exact ⟨false,true,h⟩
      · exact ⟨true,false,h⟩
      · exact ⟨true,true,h⟩
  rw [badAt,Bool.and_eq_true,somePhase]
  exact and_congr_right (fun _ => by simp)

def bad (p : CNF Nat × List Bool) : Bool := badAt p.1 (SAT.assignment p.1 p.2)

theorem bad_poly : ComputableInPolyTime bad E B := by
  let q := (fst C encBits).prod (const (encOut := encPair N N) pair)
  have out : ComputableInPolyTime (fun p : CNF Nat × List Bool =>
      (outsideRows (p.1,pair)).eval (SAT.assignment p.1 p.2)) E B :=
    CNF.computableInPolyTime_eval (PairProjection.outsideRows_poly.comp q) SAT.computableInPolyTime_assignment
  have value (x y : Bool) : ComputableInPolyTime (fun p : CNF Nat × List Bool =>
      (phase (p.1,pair) x y).eval (SAT.assignment p.1 p.2)) E B :=
    CNF.computableInPolyTime_eval ((PairProjection.phase_poly x y).comp q) SAT.computableInPolyTime_assignment
  exact bool_and' out (bool_not.comp (bool_or'
    (bool_or' (value false false) (value false true))
    (bool_or' (value true false) (value true true))))

private theorem sub_vars {f g : CNF Nat} (parent : ∀ r ∈ g, ∃ c ∈ f, r ⊆ c) {v : Nat}
    (used : v ∈ g.vars) : v ∈ f.vars := by
  obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp used
  obtain ⟨c,hc,sub⟩ := parent r hr
  exact CNF.mem_vars.mpr ⟨c,hc,s,sub hs⟩

theorem badAt_congr {f : CNF Nat} {a b : Nat → Bool} (agrees : ∀ v ∈ f.vars, b v = a v) :
    badAt f b = badAt f a := by
  have out : (outsideRows (f,pair)).eval b = (outsideRows (f,pair)).eval a :=
    CNF.eval_congr fun _ used => agrees _ (sub_vars (fun c hc => ⟨c,(List.mem_filter.mp hc).1,fun _ h => h⟩) used)
  have inside (x y : Bool) : (phase (f,pair) x y).eval b = (phase (f,pair) x y).eval a :=
    CNF.eval_congr fun _ used => agrees _ (sub_vars (fun _ hc => by
      obtain ⟨c,old,sub⟩ := PairCoveredErase.phase_parent hc
      exact ⟨c,(PairUniversalErase.local_mem.mp old).1,sub⟩) used)
  simp only [badAt,out,inside]

theorem verifies_bad : IsVerifier encCNF Polynomial.X bad languageᶜ := by
  classical
  apply IsVerifier.of_padding
  · intro f bits _ found possible
    have h := (badAt_exact f (SAT.assignment f bits)).mp found
    exact h.2 (possible _ h.1)
  · intro f fails
    change ¬ CanErase f at fails
    obtain ⟨a,h⟩ := not_forall.mp fails
    have obstruction := (not_imp.mp h)
    refine ⟨f.vars.map a,by simpa using SAT.length_vars_le f,fun pad => ?_⟩
    let b := SAT.assignment f (f.vars.map a ++ List.replicate pad false)
    change badAt f b = true
    rw [badAt_congr (fun _ live => SAT.assignment_vars_map_append f a _ live)]
    exact (badAt_exact f a).mpr obstruction

theorem erase_coNPComplete : coNPComplete C language := by
  have upper : language ∈ coNP C := mem_coNP.mpr (mem_NP.mpr ⟨_,_,bad_poly,verifies_bad⟩)
  have lower : PolyTimeReducible C C EUThreeSATᶜ language :=
    ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩
  exact ⟨upper,EUThreeSAT_npHard.compl.trans lower⟩

theorem P_eq_NP_of_promised_decider (check : CNF Nat → Bool)
    (native : ComputableInPolyTime check C B)
    (correct : ∀ f, f.IsExactThreeDistinct → f.Satisfiable →
      PairProjection.localRows (f,pair) = localBlock → (check f = true ↔ CanErase f))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => !check (reduce f),bool_not.comp (native.comp reduce_poly),fun f => ?_⟩
    obtain ⟨width,sat,incident⟩ := reduce_shape f
    have tested : check (reduce f) = true ↔ f ∉ EUThreeSAT :=
      (correct _ width sat incident).trans (reduce_exact f)
    cases h : check (reduce f) <;> simp_all
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.PairEraseSemantic

#print axioms CanonicalResidual.PairEraseSemantic.erase_coNPComplete
#print axioms CanonicalResidual.PairEraseSemantic.P_eq_NP_of_promised_decider
