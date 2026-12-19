import ResidualPhaseRelativeBorderPortChainPointedNative
import ProjectedParityCNFLower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Pointed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PolarityProjection (ChainVariable HasParityExtension parity3CNF paritySum xorRows)
open BooleanWitnessCircuitCNF (asBit)

def paritySource (n : Nat) : CNF Nat :=
  [[(n,false)],[(2*n,false)]] ++ (List.range n).flatMap (fun i => xorRows (n+i) i (n+i+1))

private def chainName (n : Nat) : ChainVariable n → Nat :=
  Sum.elim Fin.val (fun j => n+j.val)

private theorem chainName_injective (n : Nat) : Function.Injective (chainName n) := by
  intro a b eq
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (Fin.ext eq)
  · have bound := a.isLt
    change a.val=n+b.val at eq
    omega
  · have bound := b.isLt
    change n+a.val=b.val at eq
    omega
  · exact congrArg Sum.inr (Fin.ext (by simpa [chainName] using eq))

private theorem finRange_vals (n : Nat) : (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intros
    simp

private theorem paritySource_eq (n : Nat) :
    paritySource n=(parity3CNF n).relabel (chainName n) := by
  rw [paritySource,← finRange_vals,List.flatMap_map]
  simp [parity3CNF,CNF.relabel,Clause.relabel,List.map_flatMap,xorRows,chainName,
    Nat.two_mul,Nat.add_assoc]

theorem paritySource_width (n : Nat) : ∀ r∈paritySource n, r.length≤3 := by
  rw [paritySource_eq]
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  simpa [Clause.relabel] using PolarityProjection.parity3CNF_width n s hs

private theorem paritySource_live {n : Nat} (i : Fin n) : i.val∈(paritySource n).vars := by
  have block : [(n+i.val,true),(i.val,true),(n+i.val+1,false)] ∈ paritySource n := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,by simp [xorRows]⟩
  change i.val∈(paritySource n).flatten.map Prod.fst
  exact List.mem_map.mpr ⟨(i.val,true),List.mem_flatten.mpr ⟨_,block,by simp⟩,rfl⟩

private theorem paritySource_vars (n : Nat) : (paritySource n).vars.length=12*n+2 := by
  have len (xs : List Nat) :
      (CNF.vars (xs.flatMap fun i => xorRows (n+i) i (n+i+1))).length=12*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,CNF.vars_append,List.length_append,ih,List.length_cons]
      change 12+12*xs.length=12*(xs.length+1)
      omega
  rw [paritySource,CNF.vars_append,List.length_append,len,List.length_range]
  change 2+12*n=12*n+2
  omega

def parityPorts (n : Nat) (i : Fin n) : Nat := port (paritySource n) i.val

def parityInstance (n : Nat) : WithPorts := compileWithPorts (paritySource n,List.range n)

theorem parityInstance_shape (n : Nat) :
    Valid (parityInstance n).1 ∧ (parityInstance n).1.length=28*n+6 ∧
      (parityInstance n).2=(List.finRange n).map (parityPorts n) := by
  refine ⟨network_valid (paritySource_width n),?_ ,?_⟩
  · have rows : (paritySource n).length=4*n+2 := by
      simpa [paritySource_eq,CNF.relabel] using PolarityProjection.parity3CNF_count n
    change (network (paritySource n)).length=28*n+6
    rw [network_length (paritySource_width n),rows,paritySource_vars]
    omega
  · change (List.range n).map (port (paritySource n))=_
    rw [← finRange_vals,List.map_map]
    rfl

theorem parityPorts_injective (n : Nat) : Function.Injective (parityPorts n) :=
  (port_injective _).comp Fin.val_injective

theorem parityPorts_live {n : Nat} (i : Fin n) :
    ∃ gs∈(parityInstance n).1, parityPorts n i∈freePorts gs :=
  network_port_live (paritySource_width n) (paritySource_live i)

theorem parityInstance_exact {n : Nat} (x : Fin n → Bool) :
    Projection (parityInstance n).1 (parityPorts n) x ↔ paritySum x=0 := by
  refine (network_projection (paritySource_width n) Fin.val x).trans
    (Iff.trans ?_ (PolarityProjection.parity3CNF_projection x))
  rw [paritySource_eq]
  simp only [CNF.eval_relabel,HasParityExtension]
  constructor
  · rintro ⟨a,model,pins⟩
    have same : a ∘ chainName n=Sum.elim x (fun j => a (n+j.val)) := by
      funext j
      cases j with
      | inl i => exact pins i
      | inr i => rfl
    exact ⟨_,same ▸ model⟩
  · rintro ⟨y,model⟩
    let a := Function.extend (chainName n) (Sum.elim x y) (fun _ => false)
    have same : a ∘ chainName n=Sum.elim x y := by
      funext j
      change a (chainName n j)=Sum.elim x y j
      exact (chainName_injective n).extend_apply _ _ j
    exact ⟨a,same.symm ▸ model,fun i => congrFun same (.inl i)⟩

theorem parityInstance_cnf_lower (n : Nat) (f : CNF (Fin (n+1)))
    (represents : ∀ x, f.eval x=true ↔ Projection (parityInstance (n+1)).1 (parityPorts (n+1)) x) :
    2^n≤f.length :=
  ProjectedParityCNFLower.parity_clause_lower n f (fun x => (represents x).trans (parityInstance_exact x))

theorem parityInstance_cnf_attains (n : Nat) :
    ∃ f : CNF (Fin (n+1)), f.length=2^n ∧
      ∀ x, f.eval x=true ↔ Projection (parityInstance (n+1)).1 (parityPorts (n+1)) x :=
  ⟨ProjectedParityCNFLower.directParity n,ProjectedParityCNFLower.directParity_size n,
    fun x => (ProjectedParityCNFLower.directParity_exact n x).trans (parityInstance_exact x).symm⟩

set_option maxHeartbeats 1500000

private theorem xorRows_poly :
    ComputableInPolyTime (fun p : Nat × Nat × Nat => xorRows p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encCNF := by
  let a := fst encNat (encPair encNat encNat)
  let b := (snd encNat (encPair encNat encNat)).fst'
  let c := (snd encNat (encPair encNat encNat)).snd'
  have row (s t u : Bool) := cons' (a.prod (const (encOut := encBool) s))
    (cons' (b.prod (const (encOut := encBool) t))
      (cons' (c.prod (const (encOut := encBool) u)) (const [])))
  exact cons' (row true true false)
    (cons' (row true false true) (cons' (row false true true)
      (cons' (row false false false) (const []))))

private theorem paritySource_poly : ComputableInPolyTime paritySource encUnary encCNF := by
  let index := unary_to_binary
  let left := unary_to_binary.comp (fst encUnary encUnary)
  let right := unary_to_binary.comp (snd encUnary encUnary)
  let total := binary_add' left right
  have blocks := flatMapWithInput (f := fun n i => xorRows (n+i) i (n+i+1)) range
    (xorRows_poly.comp (total.prod (right.prod (binary_add' total (const 1)))))
  have first := cons' (index.prod (const (encOut := encBool) false)) (const [])
  have last := cons' ((binary_mul' (const 2) index).prod (const (encOut := encBool) false)) (const [])
  exact cons' first (cons' last blocks)

theorem parityInstance_poly : ComputableInPolyTime parityInstance encUnary encodeWithPorts := by
  have names : ComputableInPolyTime List.range encUnary encodeNames :=
    ((map unary_to_binary).comp range).of_enc_eq (fun n => by simp [encodeNames])
  exact compileWithPorts_poly.comp (paritySource_poly.prod names)

theorem parityInstance_bits : ∃ c d : Nat, ∀ n, (encodeWithPorts (parityInstance n)).length≤c*(n+1)^d := by
  obtain ⟨c,d,h⟩ := parityInstance_poly.polyBounded_length.exists_le
  exact ⟨c,d,fun n => by simpa [encUnary_apply] using h n⟩

private def wordParity (x : List Bool) : Bool := x.foldr Bool.xor false

def useParitySummary (x : List Bool) : Bool := !wordParity x

theorem useParitySummary_exact {n : Nat} (x : Fin n → Bool) :
    useParitySummary (List.ofFn x)=true ↔ Projection (parityInstance n).1 (parityPorts n) x := by
  rw [parityInstance_exact]
  have xorValue (a b : Bool) : asBit (a ^^ b)=asBit a+asBit b := by
    cases a <;> cases b <;> decide
  have tally {m : Nat} (y : Fin m → Bool) : asBit (wordParity (List.ofFn y))=paritySum y := by
    induction m with
    | zero => simp [wordParity,asBit,paritySum]
    | succ m ih =>
      rw [List.ofFn_succ,show ∀ b w, wordParity (b::w)=(b ^^ wordParity w) by intros; rfl,xorValue,ih]
      simp only [paritySum,Fin.sum_univ_succ]
  rw [useParitySummary,Bool.not_eq_true_eq_eq_false,← BooleanWitnessCircuitCNF.asBit_eq_zero,tally]

theorem useParitySummary_poly : ComputableInPolyTime useParitySummary (encList encBool) encBool := by
  suffices h : ComputableInPolyTime wordParity (encList encBool) encBool from bool_not.comp h
  unfold wordParity
  simp only [List.foldr_eq_foldl]
  apply foldl_of_bounded_growth (encA := encBool) (encL := encList encBool) (encB := encBool)
    (id' (encIn := encList encBool)) (const false)
    (show ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2) (encPair encBool encBool) encBool from by fun_prop)
    (growth := 0)
  intro state value
  cases state <;> cases value <;> decide

def recognizeParity (p : WithPorts) : Bool := p == parityInstance p.2.length

theorem recognizeParity_accepts (n : Nat) : recognizeParity (parityInstance n)=true := by
  have size : (parityInstance n).2.length=n := by
    rw [(parityInstance_shape n).2.2,List.length_map,List.length_finRange]
  simp [recognizeParity,size]

theorem recognizeParity_sound (p : WithPorts) (h : recognizeParity p=true) :
    ∃ n, p.2=(List.finRange n).map (parityPorts n) ∧
      ∀ x : Fin n → Bool, useParitySummary (List.ofFn x)=true ↔
        Projection p.1 (parityPorts n) x := by
  have same : p=parityInstance p.2.length := by simpa [recognizeParity] using h
  refine ⟨p.2.length,(congrArg Prod.snd same).trans (parityInstance_shape _).2.2,fun x => ?_⟩
  exact (useParitySummary_exact x).trans (by rw [← congrArg Prod.fst same])

theorem recognizeParity_poly : ComputableInPolyTime recognizeParity encodeWithPorts encBool := by
  have size : ComputableInPolyTime (fun p : WithPorts => p.2.length) encodeWithPorts encUnary :=
    (length_list encNat).comp (snd encodeNet encodeNames)
  exact beq id' (parityInstance_poly.comp size)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Pointed
