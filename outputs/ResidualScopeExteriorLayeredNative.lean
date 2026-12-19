import ResidualScopeExteriorLayered
import ResidualScopeExteriorPolarityAdaptive
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

/-! The layered embedding charges binary labels and the full scope description. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.Layered

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev K := encList N
private abbrev I := encPair R U

abbrev encQuery := encPair C K

private theorem node_poly : ComputableInPolyTime node U N :=
  binary_mul' (const 2) unary_to_binary

private theorem next_poly : ComputableInPolyTime (fun i => node (i+1)) U N :=
  node_poly.comp (unary_add' id' (const 1))

private theorem label_poly : ComputableInPolyTime label L L := by
  have name := binary_add' (binary_mul' (const 2) (fst N B)) (const 3)
  exact name.prod (snd N B)

private theorem forward_poly : ComputableInPolyTime (fun p : Nat × Literal Nat => forward p.1 p.2)
    (encPair U L) R := by
  let i := fst U L
  let l := snd U L
  let low := (node_poly.comp i).prod (const (encOut := B) false)
  let high := (next_poly.comp i).prod (const (encOut := B) true)
  let edge := l.fst'.prod (bool_not.comp l.snd')
  exact cons' low (cons' high (cons' edge (const [])))

private theorem backward_poly : ComputableInPolyTime backward U R :=
  cons' (next_poly.prod (const (encOut := B) false))
    (cons' (node_poly.prod (const (encOut := B) true)) (const []))

private theorem head_poly : ComputableInPolyTime headRows U C := by
  let tail : ComputableInPolyTime (fun m => [(node (m+1),false)]) U R :=
    cons' (next_poly.prod (const (encOut := B) false)) (const [])
  let control := forward_poly.comp ((id' (encIn := U)).prod (const (encOut := L) (gate,true)))
  exact cons' (const (encOut := R) [(node 0,true)]) (cons' tail (cons' control (const [])))

attribute [local irreducible] forward label

set_option maxHeartbeats 650000 in
private theorem block_poly : ComputableInPolyTime block I C := by
  have arg : ComputableInPolyTime (fun p : (Clause Nat × Nat) × Literal Nat =>
      (p.1.2,label p.2)) (encPair I L) (encPair U L) :=
    (fst I L).snd'.prod (label_poly.comp (snd I L))
  have machine := mapWithInput (f := fun (p : Clause Nat × Nat) l => forward p.2 (label l))
    (fst R U) (forward_poly.comp arg)
  exact machine.of_enc_eq (fun p => by simp only [block]; rfl)

set_option maxHeartbeats 650000 in
theorem encode_poly : ComputableInPolyTime encode C C := by
  have n : ComputableInPolyTime (fun f : CNF Nat => f.length) C U := length_list R
  have links : ComputableInPolyTime (fun f : CNF Nat => (List.range (f.length+1)).map backward) C C :=
    (map backward_poly).comp (unary_range' (unary_add' n (const 1)))
  have generated : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.flatMap block) C C :=
    flatMapWithInput (f := fun (_ : CNF Nat) p => block p)
    (zipIdx R) (block_poly.comp (snd C I))
  have machine := listAppend' (listAppend' (head_poly.comp n) links) generated
  exact machine.of_enc_eq (fun f => by simp only [encode,Function.comp_apply]; rfl)

theorem scope_poly : ComputableInPolyTime scope C K :=
  (map node_poly).comp (unary_range' (unary_add' (length_list R) (const 2)))

theorem query_poly : ComputableInPolyTime query C encQuery := encode_poly.prod scope_poly

def Shape (q : Polarity.Query) : Prop :=
  WidthThree q.1 ∧ q.2 ⊆ q.1.distinctVars ∧ Polarity.binaryInside q.1 q.2 = true

def Failure : Set Polarity.Query := {q | Shape q ∧ ∃ a, Fails q.1 q.2 a}

theorem query_shape (f : CNF Nat) : Shape (query f) := ⟨encode_width f,scope_live f,binary_inside f⟩

theorem reduce_sat : PolyTimeReducible encCNF encQuery SAT Failure :=
  ⟨query,query_poly,fun f => ⟨fun h => ⟨query_shape f,(failed_exterior_iff_sat f).mpr h⟩,
    fun h => (failed_exterior_iff_sat f).mp h.2⟩⟩

theorem failure_npHard : NPHard encQuery Failure := CookLevin.SAT_npComplete.2.trans reduce_sat

theorem P_eq_NP_if_layered_answers (ask : Polarity.Query → Bool)
    (native : ComputableInPolyTime ask encQuery encBool)
    (correct : ∀ f : CNF Nat, ask (query f) = true ↔ Universal (encode f) (scope f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have decideSat : SAT ∈ P encCNF := by
    refine mem_P.mpr ⟨fun f => !ask (query f),bool_not.comp (native.comp query_poly),?_⟩
    intro f
    have flag := (correct f).trans (universal_iff_unsat f)
    classical
    change f.Satisfiable ↔ (!ask (query f)) = true
    simpa [Bool.not_eq_true',← Bool.not_eq_true] using not_congr flag.symm
  exact CookLevin.SAT_npComplete.P_eq_NP_of_mem_P decideSat enc

theorem P_eq_NP_if_scoped_universal (ask : Polarity.Query → Bool)
    (native : ComputableInPolyTime ask encQuery encBool)
    (correct : ∀ q, Shape q → q.1.Satisfiable → (ask q = true ↔ Universal q.1 q.2))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_if_layered_answers ask native (fun f => correct (query f) (query_shape f) (encode_sat f)) enc

theorem P_eq_NP_if_adaptive_poly
    (native : ComputableInPolyTime Polarity.adaptive encQuery (encOption encBool))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_if_layered_answers (fun q => (Polarity.adaptive q).getD false)
    (optionGetDWithInput native (const false)) _ enc
  intro f
  have ready := (Polarity.adaptive_ready (query f)).mpr (prepared_binary_inside f)
  cases h : Polarity.adaptive (query f) with
  | none => simp [h] at ready
  | some result =>
    change result = true ↔ Universal (query f).1 (query f).2
    exact Polarity.adaptive_exact (query f) result h

end CanonicalResidual.PinSummary.ExteriorScope.Layered
