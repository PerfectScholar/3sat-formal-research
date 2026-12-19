import ResidualGuardedLayerBankHornNative
import SupportBlindNative

namespace CanonicalResidual.GuardedLayerCut.Bank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime DistinctSupports

def singletonPlan (r : Clause Nat) : Plan := r.map (fun l => [l])

def encode (f : CNF Nat) : Query := ([],f.map singletonPlan)

theorem singleton_cut (r : Clause Nat) (a : Assignment) : Cut (singletonPlan r) a ↔ r.eval a = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨p,used,reads⟩
    obtain ⟨l,hit,rfl⟩ := List.mem_map.mp used
    exact ⟨l,hit,by simpa [Literal.eval] using reads l List.mem_cons_self⟩
  · rintro ⟨l,hit,here⟩
    refine ⟨[l],List.mem_map_of_mem hit,?_⟩
    intro x used
    obtain rfl := List.mem_singleton.mp used
    simpa [Literal.eval] using here

theorem encode_exact (f : CNF Nat) (a : Assignment) : Holds (encode f) a ↔ f.eval a = true := by
  simp only [encode,Holds,CNF.eval_nil,true_and,List.forall_mem_map,singleton_cut,CNF.eval_eq_true_iff]

private theorem singleton_flatten (r : Clause Nat) : (singletonPlan r).flatten = r := by
  induction r with
  | nil => rfl
  | cons l ls ih => simp [singletonPlan] at ih ⊢; exact ih

theorem local_orientation {r : Clause Nat} (distinct : (r.map Prod.fst).Nodup) :
    ∃ m, Horn.Compatible ([],[singletonPlan r]) m := by
  let m (v : Nat) := r.any fun l => (l.1 == v) && l.2
  refine ⟨m,by simp [PolarityChange.formula,CNF.IsHorn],?_⟩
  have same : Horn.guardList [singletonPlan r] = r := by simp [Horn.guardList,singleton_flatten]
  rw [same]
  intro l used
  cases sign : l.2
  · have off : m l.1 = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨p,here,hit⟩ := List.any_eq_true.mp yes
      obtain ⟨eq,pos⟩ := Bool.and_eq_true_iff.mp hit
      have same := List.inj_on_of_nodup_map distinct here used (beq_iff_eq.mp eq)
      exact Bool.false_ne_true (sign.symm.trans ((congrArg Prod.snd same).symm.trans pos))
    simp [Literal.eval,sign,off]
  · have on : m l.1 = true := List.any_eq_true.mpr ⟨l,used,by simp [sign]⟩
    simp [Literal.eval,sign,on]

theorem encode_shape {f : CNF Nat} (shape : DistinctThree f) :
    ∀ p ∈ (encode f).2, p.length = 3 ∧ (∀ r ∈ p,r.length = 1) ∧ ∃ m, Horn.Compatible ([],[p]) m := by
  intro p used
  obtain ⟨r,here,rfl⟩ := List.mem_map.mp used
  obtain ⟨width,cardinality⟩ := shape.1 r here
  refine ⟨by simpa [singletonPlan] using width,?_,?_⟩
  · intro layer hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    rfl
  · apply local_orientation
    apply Twin.BinaryConsequences.nodup_of_full_card
    rw [List.length_map]
    exact cardinality.trans width.symm

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF

theorem encode_poly : ComputableInPolyTime encode C encodeQuery := by
  have singleton : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := cons' id' (const [])
  exact (const ([] : CNF Nat) (encOut := C)).prod (map (map singleton))

abbrev SingletonImage := {g : CNF Nat // ∃ f, DistinctThree f ∧ g = source (encode f)}

def encSingletonImage : SingletonImage ↪ List Bool := (Function.Embedding.subtype _).trans C

def SingletonSAT : Set SingletonImage := {g | g.1.Satisfiable}

private def lift (f : CNF Nat) : SingletonImage :=
  ⟨source (encode (SupportBlindReduction.reduceThreeSAT f)),_,SupportBlindReduction.reduceThreeSAT_shape f,rfl⟩

private theorem lift_poly : ComputableInPolyTime lift C encSingletonImage :=
  (source_poly.comp (encode_poly.comp SupportBlindReduction.reduceThreeSAT_poly)).of_enc_eq (fun _ => rfl)

theorem lift_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ lift f ∈ SingletonSAT := by
  change f ∈ ThreeSAT ↔ (source (encode (SupportBlindReduction.reduceThreeSAT f))).Satisfiable
  rw [source_sat]
  exact (SupportBlindReduction.reduceThreeSAT_correct f).trans ((and_iff_right
    (SupportBlindReduction.reduceThreeSAT_shape f)).trans (exists_congr (encode_exact _)).symm)

theorem singleton_complete : NPComplete encSingletonImage SingletonSAT := by
  have forward : PolyTimeReducible C encSingletonImage ThreeSAT SingletonSAT := ⟨lift,lift_poly,lift_exact⟩
  have project : ComputableInPolyTime (fun g : SingletonImage => g.1) encSingletonImage C := by
    obtain ⟨d,e,code⟩ := (id' : ComputableInPolyTime id C C).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encSingletonImage C SingletonSAT ThreeSAT := by
    refine ⟨Subtype.val,project,?_⟩
    intro g
    obtain ⟨f,_,shape⟩ := g.2
    change g.1.Satisfiable ↔ (∀ r ∈ g.1,r.length ≤ 3) ∧ g.1.Satisfiable
    rw [shape]
    exact (and_iff_right (source_width (q := encode f) (by simp [encode]))).symm
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans forward⟩

theorem P_eq_NP_of_singleton_solver (solve : SingletonImage → Bool)
    (time : ComputableInPolyTime solve encSingletonImage encBool) (correct : ∀ g, solve g = true ↔ g.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solve ∘ lift) (time.comp lift_poly)
    (fun f => (correct (lift f)).trans (lift_exact f).symm) enc

end CanonicalResidual.GuardedLayerCut.Bank
