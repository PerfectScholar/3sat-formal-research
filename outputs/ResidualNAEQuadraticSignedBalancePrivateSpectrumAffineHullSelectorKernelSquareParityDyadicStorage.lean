import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

def RowBound (n k : Nat) (r : Row) : Prop :=
  r.1.length=n ∧ (∀ x∈r.1,0≤x ∧ x<modulus k) ∧ 0≤r.2 ∧ r.2<modulus k

def EqBound (n : Nat) (e : Eqn) : Prop := e.vars.length≤n ∧ ∀ x∈e.vars,x<n

def Bounded (n k m : Nat) (s : State) : Prop :=
  s.precision≤k ∧ s.remaining.length+s.learned.length≤n ∧ s.remaining⊆List.range n ∧
  s.data.length=m ∧ (∀ r∈s.data,RowBound n k r) ∧ ∀ e∈s.learned,EqBound n e

theorem modulus_mono {a b : Nat} (h : a≤b) : modulus a≤modulus b := by
  unfold modulus
  exact pow_le_pow_right₀ (by decide : (1:Int)≤2) h

theorem reduce_bounded (n a b : Nat) (r : Row) (h : a≤b) : RowBound n b (reduce n a r) := by
  refine ⟨by simp [reduce],?_,Int.emod_nonneg _ (modulus_positive a).ne',(Int.emod_lt_of_pos _ (modulus_positive a)).trans_le (modulus_mono h)⟩
  intro x xm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp xm
  exact ⟨Int.emod_nonneg _ (modulus_positive a).ne',(Int.emod_lt_of_pos _ (modulus_positive a)).trans_le (modulus_mono h)⟩

theorem half_bounded (n k : Nat) (r : Row) (fit : RowBound n k r) : RowBound n k (half n r) := by
  refine ⟨by simp [half],?_,?_,?_⟩
  · intro x xm
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp xm
    have hi : i<r.1.length := fit.1.symm ▸ List.mem_range.mp im
    have h := fit.2.1 _ (List.getElem_mem hi)
    rw [coeff,List.getD_eq_getElem _ _ hi]
    omega
  · change 0≤r.2/2
    have h := fit.2.2.1
    omega
  · change r.2/2<modulus k
    have h := fit.2.2
    omega

theorem equation_bounded (n : Nat) (r : Row) : EqBound n (equation n r) := by
  change ((TallyAffine.parityCore (vector n r)).map Prod.fst).length≤n ∧ _
  constructor
  · simp only [TallyAffine.parityCore,List.length_map]
    exact (List.length_filter_le _ _).trans_eq (by simp [vector])
  · intro x xm
    change x∈((TallyAffine.parityCore (vector n r)).map Prod.fst) at xm
    obtain ⟨p,pm,eq⟩ := List.mem_map.mp xm
    obtain ⟨w,wm,rfl⟩ := List.mem_map.mp pm
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp (List.mem_filter.mp wm).1
    exact eq ▸ List.mem_range.mp im

theorem initial_bounded (n k : Nat) (rs : Rows) : Bounded n k rs.length (initial n k rs) := by
  refine ⟨le_rfl,by simp [initial],fun _ h=>h,by simp [initial],?_,by simp [initial]⟩
  intro r rm
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp rm
  exact reduce_bounded n k k old le_rfl

theorem pivot_bounded (n k m : Nat) (s : State) (p : Nat×Row) (fit : Bounded n k m s) (h : choose s=some p) :
    Bounded n k m (pivotStep n s p) := by
  obtain ⟨kb,total,scope,rc,rfit,efit⟩ := fit
  have im := (choose_some s p h).1
  have dec : (s.remaining.filter (fun j=>j != p.1)).length<s.remaining.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨p.1,im,by simp⟩
  refine ⟨kb,?_,fun i seen=>scope (List.mem_filter.mp seen).1,by simpa [pivotStep] using rc,?_,?_⟩
  · simp only [pivotStep,List.length_cons]
    omega
  · intro r rm
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp rm
    exact reduce_bounded n s.precision k (mixed n p.1 p.2 old) kb
  · intro e em
    rcases List.mem_cons.mp em with rfl|old
    · exact equation_bounded n p.2
    · exact efit _ old

theorem half_step_bounded (n k m : Nat) (s : State) (fit : Bounded n k m s) :
    Bounded n k m (halfStep n s) := by
  obtain ⟨kb,total,scope,rc,rfit,efit⟩ := fit
  refine ⟨(Nat.sub_le _ _).trans kb,total,scope,by simpa [halfStep] using rc,?_,efit⟩
  intro r rm
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
  exact half_bounded n k old (rfit old om)

def BoundedOption (n k m : Nat) (s : Option State) : Prop := s.elim True (Bounded n k m)

theorem tick_bounded (n k m : Nat) (s : Option State) (fit : BoundedOption n k m s) :
    BoundedOption n k m (tick n s) := by
  cases s with
  | none => trivial
  | some s =>
    change BoundedOption n k m (step n s)
    by_cases zero : s.precision=0
    · rw [step,ite_eq_left zero]; exact fit
    · cases h : choose s with
      | some p => rw [step,ite_eq_right zero,h]; exact pivot_bounded n k m s p fit h
      | none =>
        cases bad : oddRhs s
        · simp only [step,ite_eq_right zero,h,bad,Bool.false_eq_true,ite_false]; exact half_step_bounded n k m s fit
        · simp [step,zero,h,bad,BoundedOption]

theorem iterate_bounded (n k : Nat) (rs : Rows) (j : Nat) :
    BoundedOption n k rs.length ((tick n)^[j] (some (initial n k rs))) := by
  induction j with
  | zero => exact initial_bounded n k rs
  | succ j ih => rw [Function.iterate_succ_apply']; exact tick_bounded _ _ _ _ ih

def wordCap (l : Nat) : Nat := l*(2*(l+2)+1)
def rowCap (l : Nat) : Nat := 2*wordCap l+l+3
def dataCap (l : Nat) : Nat := l*(2*rowCap l+1)
def eqCap (l : Nat) : Nat := 2*wordCap l+2
def boardCap (l : Nat) : Nat := l*(2*eqCap l+1)
def storage (l : Nat) : Nat := 2*l+2*wordCap l+2*dataCap l+boardCap l+4

private theorem int_bits (x : Int) (k : Nat) (h : 0≤x ∧ x<modulus k) : (I x).length≤k+2 := by
  have mag : x.natAbs<2^k := by
    have eq : (x.natAbs:Int)=x := Int.natAbs_of_nonneg h.1
    exact_mod_cast (show (x.natAbs:Int)<(2:Int)^k from eq.symm ▸ h.2)
  have size := Nat.size_le.mpr mag
  rw [length_encIntBin]
  omega

private theorem nat_bits (x l : Nat) (h : x<l) : (N x).length≤l+2 := by
  have bound : x<2^(l+2) := h.trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have size := Nat.size_le.mpr bound
  simpa only [encNat_apply,Nat.size_eq_bits_len] using size

theorem bounded_size (n k m l : Nat) (s : State) (fit : Bounded n k m s)
    (hn : n≤l) (hk : k≤l) (hm : m≤l) : (S s).length+1 ≤ storage l := by
  obtain ⟨kb,total,scope,rowNum,rfit,efit⟩ := fit
  have remLen : s.remaining.length≤l := by omega
  have boardLen : s.learned.length≤l := by omega
  have nsBits (i : Nat) (im : i∈s.remaining) : (U i).length≤l+2 := by
    have h := List.mem_range.mp (scope im)
    simp [encUnary_apply]
    omega
  have remCode := (length_encList_le U s.remaining nsBits).trans (Nat.mul_le_mul_right _ remLen)
  have rowBits (r : Row) (rm : r∈s.data) : (R r).length ≤ rowCap l := by
    obtain ⟨width,inside,rhs,upper⟩ := rfit r rm
    have each (x : Int) (xm : x∈r.1) : (I x).length≤l+2 := (int_bits x k (inside x xm)).trans (by omega)
    have code := (length_encList_le I r.1 each).trans (Nat.mul_le_mul_right _ (width ▸ hn))
    change (Is r.1).length≤wordCap l at code
    have right := (int_bits r.2 k ⟨rhs,upper⟩).trans (show k+2≤l+2 by omega)
    rw [length_encPair]
    unfold rowCap
    omega
  have rowsCode := (length_encList_le R s.data rowBits).trans (Nat.mul_le_mul_right _ (rowNum ▸ hm))
  have eqBits (e : Eqn) (em : e∈s.learned) : (E e).length ≤ eqCap l := by
    obtain ⟨width,scope⟩ := efit e em
    have each (x : Nat) (xm : x∈e.vars) : (N x).length≤l+2 := nat_bits x l ((scope x xm).trans_le hn)
    have code := (length_encList_le N e.vars each).trans (Nat.mul_le_mul_right _ (width.trans hn))
    change (encAffineEquation N e).length≤_
    rw [encAffineEquation_apply,length_encPair,encBool_apply,List.length_singleton]
    dsimp only
    unfold eqCap wordCap
    omega
  have eqCode := (length_encList_le E s.learned eqBits).trans (Nat.mul_le_mul_right _ boardLen)
  change (Us s.remaining).length≤wordCap l at remCode
  change (Rs s.data).length≤dataCap l at rowsCode
  change (G s.learned).length≤boardCap l at eqCode
  have precisionCode : (U s.precision).length≤l := by simpa [encUnary_apply] using kb.trans hk
  change (encState s).length+1≤_
  simp only [encState_apply,encStateFields,length_encPair]
  unfold storage
  omega

abbrev Query := Nat×Nat×Rows

theorem reachable_size (p : Query) (j : Nat) :
    (O ((tick p.1)^[j] (some (initial p.1 p.2.1 p.2.2)))).length ≤ storage (Q p).length := by
  have n : p.1≤(Q p).length := by
    have h := length_le_encPair_left U (encPair U Rs) p
    simpa [encUnary_apply] using h
  have right := length_le_encPair_right U (encPair U Rs) p
  have k : p.2.1≤(Q p).length := by
    have h := (length_le_encPair_left U Rs p.2).trans right
    simpa [encUnary_apply] using h
  have m : p.2.2.length≤(Q p).length :=
    (length_le_length_encList R p.2.2).trans ((length_le_encPair_right U Rs p.2).trans right)
  have fit := iterate_bounded p.1 p.2.1 p.2.2 j
  cases h : (tick p.1)^[j] (some (initial p.1 p.2.1 p.2.2)) with
  | none => simp [encOption_none,storage]
  | some s =>
    rw [encOption_some,List.length_cons]
    rw [h] at fit
    exact bounded_size _ _ _ _ s fit n k m

private theorem storage_poly : PolyBounded (fun p : Query=>(Q p).length) (fun p=>storage (Q p).length) := by
  unfold storage wordCap dataCap rowCap boardCap eqCap
  have l : PolyBounded (fun p : Query=>(Q p).length) (fun p=>(Q p).length) := .self
  let word := l.mul (((PolyBounded.const 2).mul (l.add (.const 2))).add (.const 1))
  let row := (((PolyBounded.const 2).mul word).add l).add (.const 3)
  let data := l.mul (((PolyBounded.const 2).mul row).add (.const 1))
  let eq := ((PolyBounded.const 2).mul word).add (.const 2)
  let board := l.mul (((PolyBounded.const 2).mul eq).add (.const 1))
  exact (((((PolyBounded.const 2).mul l).add ((PolyBounded.const 2).mul word)).add ((PolyBounded.const 2).mul data)).add board).add (.const 4)

attribute [local irreducible] initial tick in
theorem finish_poly : ComputableInPolyTime (fun p : Query=>finish p.1 p.2.1 p.2.2) Q O :=
  ComputableInPolyTime.iterateWith (step:=fun n s=>tick n s)
    (fst U (encPair U Rs))
    (unary_add' (fst U (encPair U Rs)) (snd U (encPair U Rs)).fst')
    ((optionSome S).comp initial_poly) tick_poly storage_poly (fun p j _=>reachable_size p j)

attribute [local irreducible] finish in
theorem board_poly : ComputableInPolyTime (fun p : Query=>board p.1 p.2.1 p.2.2) Q G :=
  (optionElimWithInput (body:=fun (_ : Query) s=>s.learned) finish_poly (const (encOut:=G) [⟨[],true⟩])
    (learned_poly.comp (snd Q S))).of_enc_eq (fun _=>rfl)

#print axioms reduce_bounded
#print axioms equation_bounded
#print axioms iterate_bounded
#print axioms bounded_size
#print axioms finish_poly
#print axioms board_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic




