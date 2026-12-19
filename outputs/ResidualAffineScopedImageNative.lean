import ResidualAffineScopedImage
import ResidualAffineScopedShorteningNative
import ResidualAffinePropagationBarrierNative

/-! Compose the earlier selector reduction with the exact scoped compiler image. -/
namespace CanonicalResidual.AffineScopedImage

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineScopedShortening (Mixed Prepared)
open PhaseJoin.AffinePropagationBarrier
  (selector original lifted link links row asCNF asCNF_exact asCNF_width asCNF_poly bad
    admissible admissible_iff admissible_poly widths_and_live board_satisfiable)

local notation "selectorEncode" => PhaseJoin.AffinePropagationBarrier.encode

def gate (i : Nat) : AffineCertificate.Gate :=
  (selector i 0,selector i 1,selector i 2,true)

def gates (f : CNF Nat) : List AffineCertificate.Gate :=
  f.zipIdx.map fun p => gate p.2

theorem gates_equations (f : CNF Nat) :
    (gates f).map AffineCertificate.equation = (selectorEncode f).1 := by
  simp only [gates,PhaseJoin.AffinePropagationBarrier.encode,List.map_map]
  rfl

private theorem gate_encoding (i : Nat) :
    AffineScopes.boundedClauses 3 (row i).vars (row i).rhs = AffineCertificate.rows (gate i) := rfl

theorem encoded_source (f : CNF Nat) : asCNF (selectorEncode f) = reify (gates f) (selectorEncode f).2 := by
  simp only [asCNF,reify,PhaseJoin.AffinePropagationBarrier.encode,gates,List.flatMap_map,
    gate_encoding]

private theorem link_clean (p : Clause Nat × Nat) (k : Nat) (cap : k ≤ 2) :
    SignedPropagationSubstitution.tautology (link p k) = false := by
  let l := PhaseJoin.AffinePropagationBarrier.pickLiteral p.1 k
  have apart : selector p.2 k ≠ original l.1 := by
    unfold selector original
    omega
  have reverse : original l.1 ≠ selector p.2 k := Ne.symm apart
  unfold link
  change SignedPropagationSubstitution.tautology [(selector p.2 k,false),(original l.1,l.2)] = false
  cases bit : l.2 <;>
    simp [SignedPropagationSubstitution.tautology,PropagationRepair.opposite,apart,reverse]

private theorem links_clean (f : CNF Nat) (c : Clause Nat) (hc : c ∈ (selectorEncode f).2) :
    SignedPropagationSubstitution.tautology c = false := by
  obtain ⟨p,_,member⟩ := List.mem_flatMap.mp hc
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> exact link_clean p _ (by decide)

def source (f : CNF Nat) : CNF Nat :=
  asCNF (PhaseJoin.AffinePropagationBarrier.prepare f)

def image (f : CNF Nat) : Prepared := AffineScopedShortening.prepare (source f)

theorem source_poly : ComputableInPolyTime source encCNF encCNF :=
  asCNF_poly.comp PhaseJoin.AffinePropagationBarrier.prepare_poly

def encPrepared : Prepared ↪ List Bool := encPair encBool (encPair XORSAT.encoding encCNF)

theorem image_poly : ComputableInPolyTime image encCNF encPrepared :=
  AffineScopedShortening.prepare_poly.comp source_poly

theorem source_width (f : CNF Nat) : ∀ r ∈ source f, r.length ≤ 3 := by
  have fixed := PhaseJoin.AffinePropagationBarrier.prepare_fixed f
  exact asCNF_width _ (fun e he => (fixed.rows e he).le)
    (fun c hc => (fixed.binary c hc).le.trans (by decide))

theorem encoded_image (f : CNF Nat) :
    AffineScopedShortening.prepare (asCNF (selectorEncode f)) = (true,(repeated (gates f),(selectorEncode f).2)) := by
  rw [encoded_source]
  have short : ∀ c ∈ (selectorEncode f).2, c.length ≤ 2 := fun c hc => (((widths_and_live f).2 c hc).1).le
  have body := body_reify (gates f) (selectorEncode f).2 short (links_clean f)
  have board : (AffineScopedShortening.prepare (reify (gates f) (selectorEncode f).2)).2.1 =
      repeated (gates f) := extract_reify _ _ short
  have live : (AffineScopedShortening.prepare (reify (gates f) (selectorEncode f).2)).1 = true := by
    apply (AffineScopedShortening.prepare_live _).mpr
    obtain ⟨a,ha⟩ := board_satisfiable f
    rw [board]
    refine ⟨a,(repeated_holds _ _).mpr ?_⟩
    rwa [gates_equations]
  exact Prod.ext live (Prod.ext board body)

theorem image_layout (f : CNF Nat) :
    image f = if admissible f then (true,(repeated (gates f),(selectorEncode f).2)) else (true,([],bad.2)) := by
  by_cases h : admissible f = true
  · simpa only [image,source,PhaseJoin.AffinePropagationBarrier.prepare,h,ite_true] using encoded_image f
  · simp only [image,source,PhaseJoin.AffinePropagationBarrier.prepare,ite_eq_right h]
    decide +kernel

theorem image_live (f : CNF Nat) : (image f).1 = true := by
  rw [image_layout]
  split <;> rfl

theorem image_binary (f : CNF Nat) : ∀ c ∈ (image f).2.2, c.length = 2 := by
  by_cases h : admissible f = true
  · simpa only [image_layout,h,ite_true] using (fun c hc => ((widths_and_live f).2 c hc).1)
  · rw [image_layout,ite_eq_right h]
    decide +kernel

theorem source_pointwise (f : CNF Nat) (a : Nat → Bool) :
    (source f).eval a = true ↔
      PhaseJoin.AffineUnitPropagation.Holds (PhaseJoin.AffinePropagationBarrier.prepare f) a :=
  asCNF_exact _ (fun e he => ((PhaseJoin.AffinePropagationBarrier.prepare_fixed f).rows e he).le) a

def Satisfiable (p : Prepared) : Prop := ∃ a, p.2.Holds a

theorem image_exact (f : CNF Nat) : Satisfiable (image f) ↔ f ∈ ThreeSAT := by
  calc
    Satisfiable (image f) ↔ (source f).Satisfiable :=
      exists_congr (AffineScopedShortening.prepare_exact (source f))
    _ ↔ PhaseJoin.AffineClauseVolume.Satisfiable (PhaseJoin.AffinePropagationBarrier.prepare f) :=
      exists_congr (source_pointwise f)
    _ ↔ f ∈ ThreeSAT := PhaseJoin.AffinePropagationBarrier.prepare_exact f

def BinaryImage (p : Prepared) : Prop :=
  (∃ s : CNF Nat, (∀ r ∈ s, r.length ≤ 3) ∧ AffineScopedShortening.prepare s = p) ∧
    p.1 = true ∧ ∀ r ∈ p.2.2, r.length = 2

theorem image_in_range (f : CNF Nat) : BinaryImage (image f) :=
  ⟨⟨source f,source_width f,rfl⟩,image_live f,image_binary f⟩

def binarySAT : Set {p : Prepared // BinaryImage p} := {p | Satisfiable p.1}

def encBinary : {p : Prepared // BinaryImage p} ↪ List Bool :=
  (Function.Embedding.subtype _).trans encPrepared

def toBinary (f : CNF Nat) : {p : Prepared // BinaryImage p} := ⟨image f,image_in_range f⟩

theorem toBinary_poly : ComputableInPolyTime toBinary encCNF encBinary :=
  image_poly.of_enc_eq (fun _ => rfl)

theorem binary_reduction : PolyTimeReducible encCNF encBinary ThreeSAT binarySAT :=
  ⟨toBinary,toBinary_poly,fun f => (image_exact f).symm⟩

theorem binary_hardness : NPHard encBinary binarySAT :=
  ThreeSAT_npComplete.2.trans binary_reduction

theorem image_equation_width {p : Prepared} (promised : BinaryImage p) :
    ∀ e ∈ p.2.1, e.vars.length = 3 := by
  obtain ⟨s,_,rfl⟩ := promised.1
  intro e he
  change e ∈ AffineCertificate.extract s at he
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem binary_complete : NPComplete encBinary binarySAT := by
  let Q := PhaseJoin.AffineDenialFusion.encQuery
  let read := snd encBool Q
  have project : ComputableInPolyTime (fun p : {p : Prepared // BinaryImage p} => p.1.2) encBinary Q := by
    obtain ⟨d,b,code⟩ := read.exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encBinary encCNF binarySAT ThreeSAT := by
    refine ⟨fun p => asCNF p.1.2,asCNF_poly.comp project,fun p => ?_⟩
    have equations : ∀ e ∈ p.1.2.1, e.vars.length ≤ 3 := fun e he => (image_equation_width p.2 e he).le
    have rows : ∀ r ∈ p.1.2.2, r.length ≤ 3 := fun r hr => (p.2.2.2 r hr).le.trans (by decide)
    have exact' : (asCNF p.1.2).Satisfiable ↔ Satisfiable p.1 :=
      exists_congr (asCNF_exact p.1.2 equations)
    change Satisfiable p.1 ↔ (∀ c ∈ asCNF p.1.2, c.length ≤ 3) ∧ (asCNF p.1.2).Satisfiable
    exact ⟨fun h => ⟨asCNF_width _ equations rows,exact'.mpr h⟩,fun h => exact'.mp h.2⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,binary_hardness⟩

theorem P_eq_NP_of_binary_image_solver (ask : {p : Prepared // BinaryImage p} → Bool)
    (native : ComputableInPolyTime ask encBinary encBool)
    (correct : ∀ p, ask p = true ↔ Satisfiable p.1)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ toBinary)
    (native.comp toBinary_poly) (fun f => (correct _).trans (image_exact f)) enc

end CanonicalResidual.AffineScopedImage
