import ResidualNAEQuadraticSignedBalanceGramNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignScopeLattice

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrimitiveModFour

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Feedback (State Models)
open Constraint (Balances encVertices encBalances)
open CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective (baseDivisor base_divisor_poly listGcd list_gcd_dvd)
open Gram (Vector Weight spinVal entryValue)
open ModFourDense (E)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def dense (ns : List Nat) (r : Vertices) : Vector := ns.map (fun v=>(v,Gram.coefficient r v))

def scale (v : Vector) : Nat := max 1 (baseDivisor v)

def divide (d : Nat) (p : Weight) : Weight := (p.1,p.2/(d:Int))

def primitive (v : Vector) : Vector := v.map (divide (scale v))

theorem scale_positive (v : Vector) : 0<scale v := by unfold scale; omega

theorem scale_dvd (v : Vector) (p : Weight) (pm : p∈v) : (scale v:Int)∣p.2 := by
  by_cases empty : baseDivisor v=0
  · simp [scale,empty]
  · have h := list_gcd_dvd (v.map (fun d=>d.2.natAbs)) p.2.natAbs (List.mem_map_of_mem pm)
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast,scale,max_eq_right (Nat.one_le_iff_ne_zero.mpr empty)]
    exact h

theorem read_scaled (a : Nat→Bool) (v : Vector) :
    Gram.read a v=(scale v:Int)*Gram.read a (primitive v) := by
  unfold Gram.read primitive
  rw [List.map_map,←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p pm
  have div := Int.ediv_mul_cancel (scale_dvd v p pm)
  change p.2*spinVal (a p.1)=(scale v:Int)*(p.2/(scale v:Int)*spinVal (a p.1))
  rw [←mul_assoc,mul_comm (scale v:Int),div]

theorem dense_read (a : Nat→Bool) (ns : List Nat) (r : Vertices) (nd : ns.Nodup)
    (cover : r.map Prod.fst⊆ns) : Gram.read a (dense ns r)=tally a r := by
  unfold Gram.read dense
  rw [List.map_map]
  exact Gram.coefficient_sum a r ns nd cover

theorem primitive_zero (a : Nat→Bool) (ns : List Nat) (r : Vertices) (nd : ns.Nodup)
    (cover : r.map Prod.fst⊆ns) (even : r.length%2=0) (fit : |tally a r|≤1) :
    Gram.read a (primitive (dense ns r))=0 := by
  have e := read_scaled a (dense ns r)
  rw [dense_read a ns r nd cover,even_zero a r even fit] at e
  have nz : (scale (dense ns r):Int)≠0 := by
    exact_mod_cast Nat.ne_of_gt (scale_positive (dense ns r))
  exact (mul_eq_zero.mp e.symm).resolve_left nz

theorem primitive_zero_exact (a : Nat→Bool) (ns : List Nat) (r : Vertices) (nd : ns.Nodup)
    (cover : r.map Prod.fst⊆ns) (even : r.length%2=0) :
    Gram.read a (primitive (dense ns r))=0 ↔ |tally a r|≤1 := by
  constructor
  · intro zero
    have eq := read_scaled a (dense ns r)
    rw [dense_read a ns r nd cover,zero,mul_zero] at eq
    simp [eq]
  · exact primitive_zero a ns r nd cover even
def truth (b : Bool) : Int := if b then 1 else 0
def truthSum (a : Nat→Bool) (v : Vector) : Int := (v.map (fun p=>p.2*truth (a p.1))).sum
def weightSum (v : Vector) : Int := (v.map Prod.snd).sum

theorem read_split (a : Nat→Bool) (v : Vector) :
    Gram.read a v=2*truthSum a v-weightSum v := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
    change entryValue a p+Gram.read a ps=2*(p.2*truth (a p.1)+truthSum a ps)-(p.2+weightSum ps)
    rw [ih]
    cases h : a p.1 <;> simp [entryValue,spinVal,truth,h] <;> ring

def row (v : Vector) : ModFourDense.Row :=
  if weightSum v%2=0 then ⟨v.map (fun p=>(p.2:E)),[],((weightSum v/2:Int):E)⟩
  else ⟨v.map (fun _=>0),[],1⟩

theorem dot_truth (a : Nat→Bool) (v : Vector) :
    ModFourDense.dot (v.map (fun p=>(p.2:E))) (v.map (ModFour.bit ∘ a ∘ Prod.fst))=(truthSum a v:E) := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,ModFourDense.dot,ih]
    cases h : a p.1 <;> simp [truthSum,truth,ModFour.bit,h,Function.comp_def]

theorem row_zero (a : Nat→Bool) (v : Vector) (fit : Gram.read a v=0) :
    ModFourDense.value (row v) (v.map (ModFour.bit ∘ a ∘ Prod.fst)) []=(row v).rhs := by
  have eq := read_split a v
  rw [fit] at eq
  have even : weightSum v%2=0 := by omega
  have half : truthSum a v=weightSum v/2 := by omega
  simp only [row,even,ite_true]
  change ModFourDense.dot (v.map (fun p=>(p.2:E))) (v.map (ModFour.bit ∘ a ∘ Prod.fst))+
    ModFourDense.dot [] []=((weightSum v/2:Int):E)
  rw [dot_truth,half]
  simp [ModFourDense.dot]

def encodeRow (ns : List Nat) (r : Vertices) : ModFourDense.Row := row (primitive (dense ns r))

theorem row_sound (a : Nat→Bool) (r : Vertices) (ns : List Nat) (nd : ns.Nodup)
    (cover : r.map Prod.fst⊆ns) (even : r.length%2=0) (fit : |tally a r|≤1) :
    ModFourDense.value (encodeRow ns r) (ns.map (ModFour.bit ∘ a)) []=(encodeRow ns r).rhs := by
  have h := row_zero a (primitive (dense ns r)) (primitive_zero a ns r nd cover even fit)
  have names : (primitive (dense ns r)).map (ModFour.bit ∘ a ∘ Prod.fst)=ns.map (ModFour.bit ∘ a) := by
    simp [primitive,dense,divide,List.map_map,Function.comp_def]
  rw [names] at h
  exact h

def compile (s : State) : ModFourDense.Input :=
  let ns := ModFour.columns s
  ⟨ns.length,(ModFour.rows s).map (encodeRow ns)⟩

theorem compile_width (s : State) : ModFourDense.Width (compile s).width (ModFourDense.start (compile s)) := by
  intro r used
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp used
  simp only [compile,ModFourDense.start,encodeRow,row]
  split <;> simp [primitive,dense]

theorem compile_sound (s : State) (a : Nat→Bool) (fit : Models s a) :
    ModFourDense.Feasible (compile s).width (ModFourDense.start (compile s)) := by
  refine ⟨(ModFour.columns s).map (ModFour.bit ∘ a),[],by simp [compile],rfl,?_⟩
  intro r used
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp used
  exact row_sound a q (ModFour.columns s) (List.nodup_dedup _) (ModFour.rows_cover s q qm)
    (ModFour.rows_even s q qm) (ModFour.rows_sound s a fit q qm)

def consistent (s : State) : Bool := ModFourDense.decide (compile s)

theorem consistent_of_model (s : State) (a : Nat→Bool) (fit : Models s a) : consistent s=true :=
  (ModFourDense.decide_exact _ (compile_width s)).mpr (compile_sound s a fit)

#print axioms read_scaled
#print axioms primitive_zero_exact
#print axioms row_sound
#print axioms compile_sound
#print axioms consistent_of_model

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrimitiveModFour
