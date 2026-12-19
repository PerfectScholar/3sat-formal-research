import ResidualNAEQuadraticSignedBalanceWidePortCubeCompilerNative
import ResidualNAEQuadraticSignedBalanceFourPortFixed
import PvsNPNativeBridge

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Cubes.Direct

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encBalances encVertices)
open BoundaryAgreement (support)
open BoundaryStates (Fits)
open FourPortProjection.Aggregate (fold_max_mem max_list_poly support_poly)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def denials (f : CNF Nat) : Cover := f.map (List.map flip)

theorem deny_exact (a : Nat→Bool) (c : Clause Nat) :
    ¬Fits a (c.map flip)↔c.eval a=true := by
  have localBit (l : Vertex) : a (flip l).1=(flip l).2↔l.eval a=false := by
    rcases l with ⟨v,b⟩
    cases b <;> cases h : a v <;> simp [flip,Literal.eval,h]
  rw [Clause.eval_eq_true_iff]
  constructor
  · intro no
    classical
    by_contra absent
    apply no
    intro l lm
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp lm
    apply (localBit v).mpr
    cases hv : v.eval a with
    | false => rfl
    | true => exact (absent ⟨v,vm,by simpa only [Literal.eval_eq_true_iff] using hv⟩).elim
  · rintro ⟨v,vm,yes⟩ fit
    have bad := (localBit v).mp (fit (flip v) (List.mem_map_of_mem vm))
    have good : v.eval a=true := by simpa only [Literal.eval_eq_true_iff] using yes
    rw [good] at bad
    contradiction

theorem clear_exact (root : Nat) (f : CNF Nat) (a : Nat→Bool) :
    Clear root (denials f) a↔f.eval (Articulation.normalize root a)=true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro no c cm
    exact (deny_exact _ c).mp (fun fit=>no ⟨_,List.mem_map_of_mem cm,fit⟩)
  · rintro all ⟨q,qm,fit⟩
    obtain ⟨c,cm,rfl⟩ := List.mem_map.mp qm
    exact (deny_exact _ c).mpr (all c cm) fit

def root (f : CNF Nat) : Nat := (support f).foldl max 0+1

theorem root_scope (f : CNF Nat) (c : Clause Nat) (cm : c∈f) (l : Vertex) (lm : l∈c) :
    l.1<root f := by
  have used : l.1∈support f := List.mem_flatMap.mpr ⟨c,cm,List.mem_map_of_mem lm⟩
  have h := fold_max_mem (support f) 0 l.1 used
  unfold root
  omega

theorem denial_scope (f : CNF Nat) (c : Cube) (cm : c∈denials f) (l : Vertex) (lm : l∈c) :
    l.1<root f+1 := by
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp cm
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp lm
  have h := root_scope f q qm v vm
  change v.1<root f+1
  omega

def reduceCNF (f : CNF Nat) : Balances := compile (root f) (root f+1) (denials f)

theorem reduce_exact (f : CNF Nat) :
    (∃ a : Nat→Bool,HoldsBalances a (reduceCNF f))↔f.Satisfiable := by
  constructor
  · rintro ⟨a,fit⟩
    have clear := (compile_exact (root f) (root f+1) (denials f) a (by omega) (denial_scope f)).mp
      ⟨a,fun _ _=>rfl,fit⟩
    exact ⟨Articulation.normalize (root f) a,(clear_exact _ _ _).mp clear⟩
  · rintro ⟨a,yes⟩
    let oriented := Function.update a (root f) false
    have sat : f.eval (Articulation.normalize (root f) oriented)=true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c cm
      obtain ⟨l,lm,fit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes c cm)
      have ne : l.1≠root f := (root_scope f c cm l lm).ne
      have read : Articulation.normalize (root f) oriented l.1=a l.1 := by
        simp [Articulation.normalize,oriented,Function.update_of_ne ne]
      refine (Clause.eval_eq_true_iff ..).mpr ⟨l,lm,?_⟩
      exact read.trans fit
    obtain ⟨b,_,fit⟩ := (compile_exact (root f) (root f+1) (denials f) oriented (by omega) (denial_scope f)).mpr
      ((clear_exact _ _ _).mpr sat)
    exact ⟨b,fit⟩

theorem reduction_rows (f : CNF Nat) : (reduceCNF f).length=f.length := by
  simp [reduceCNF,compile_count,denials]

theorem reduction_aux (f : CNF Nat) (thin : ∀ c∈f,c.length≤3) :
    Padding.Bank.privateCount (bank (root f) (denials f))≤f.length := by
  rw [private_count,denials,List.map_map]
  calc
    _≤(f.map (fun _=>1)).sum := by
      apply List.sum_le_sum
      intro c cm
      have h := thin c cm
      simp only [Function.comp_apply,List.length_map]
      omega
    _=f.length := by simp [List.map_const',List.sum_replicate]

theorem compile_width (rs : Balances) (base : Nat) (wide : ∀ r∈rs,r.length≤4) :
    ∀ q∈Padding.Bank.compile base rs,q.length≤5 := by
  induction rs generalizing base with
  | nil => simp [Padding.Bank.compile]
  | cons r rs ih =>
    intro q qm
    rw [Padding.Bank.compile] at qm
    rcases List.mem_cons.mp qm with rfl|tail
    · have h := wide r List.mem_cons_self
      simp only [Padding.Bank.padded,List.length_append,Padding.helper_length]
      omega
    · exact ih _ (fun v vm=>wide v (List.mem_cons_of_mem _ vm)) q tail

theorem reduction_width (f : CNF Nat) (thin : ∀ c∈f,c.length≤3) :
    ∀ r∈reduceCNF f,r.length≤5 := by
  apply compile_width
  intro q qm
  obtain ⟨c,cm,rfl⟩ := List.mem_map.mp qm
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp cm
  have h := thin r rm
  rw [row_length,List.length_map]
  omega

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev J := encPair N (encPair N RS)

theorem denials_poly : ComputableInPolyTime denials C RS := map (map flip_poly)

theorem root_poly : ComputableInPolyTime root C N :=
  binary_add' (max_list_poly.comp support_poly) (const 1)

theorem reduce_poly : ComputableInPolyTime reduceCNF C RS :=
  compile_poly.comp (root_poly.prod ((binary_add' root_poly (const 1)).prod denials_poly))

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool :=
  FourPortProjection.Search.Fixed.solve k ([],reduceCNF f)

theorem decide_exact (k : Nat) (f : CNF Nat) (b : Bool) (hit : decideCNF k f=some b) :
    b=true↔f.Satisfiable :=
  (FourPortProjection.Search.Fixed.solve_exact k _ b hit).trans
    ((exists_congr (ReducedReach.empty_pins _)).trans (reduce_exact f))

theorem decide_poly (k : Nat) : ComputableInPolyTime (decideCNF k) C O :=
  (FourPortProjection.Search.Fixed.solve_poly k).comp ((const (encOut:=encPins) []).prod reduce_poly)

def ternary (f : CNF Nat) : Bool := f.all fun r=>decide (r.length≤3)

theorem ternary_poly : ComputableInPolyTime ternary C B :=
  allWithInput (test:=fun (_ : CNF Nat) (r : Clause Nat)=>decide (r.length≤3)) (id' (encIn:=C))
    (binary_le' ((length_list_binary L).comp (snd C R)) (const 3))

def accept (k : Nat) (f : CNF Nat) : Bool := ternary f && (decideCNF k f).getD false

theorem accept_poly (k : Nat) : ComputableInPolyTime (accept k) C B :=
  bool_and' ternary_poly (optionGetDWithInput (decide_poly k) (const false))

theorem accept_sound (k : Nat) (f : CNF Nat) (hit : accept k f=true) : f∈ThreeSAT := by
  have h := Bool.and_eq_true_iff.mp hit
  have width : ∀ r∈f,r.length≤3 := by simpa [ternary,List.all_eq_true] using h.1
  cases hAns : decideCNF k f with
  | none => simp [hAns] at h
  | some b =>
    have bt : b=true := by simpa [hAns] using h.2
    exact ⟨width,(decide_exact k f b hAns).mp bt⟩

theorem P_eq_NP_of_positive_coverage (k : Nat)
    (covers : ∀ f∈ThreeSAT,decideCNF k f≠none) {Input : Type} (enc : Input ↪ List Bool) :
    P enc=NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (accept k) (accept_poly k) _ enc
  intro f
  constructor
  · exact accept_sound k f
  · intro sat
    have wt : ternary f=true := List.all_eq_true.mpr (fun r rm=>decide_eq_true (sat.1 r rm))
    cases h : decideCNF k f with
    | none => exact (covers f sat h).elim
    | some b =>
      have bt := (decide_exact k f b h).mpr sat.2
      simp [accept,wt,h,bt]

#print axioms reduce_exact
#print axioms reduction_rows
#print axioms reduction_aux
#print axioms reduction_width
#print axioms reduce_poly
#print axioms decide_exact
#print axioms decide_poly
#print axioms P_eq_NP_of_positive_coverage

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Cubes.Direct
