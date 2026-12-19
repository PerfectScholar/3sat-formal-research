import ResidualColourNeighbourhoodBoundaryNAE

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier

open Cslib.Logic.PL
open Cslib.Complexity
open ColourApexFold.SquareParityPadding (Scoped)

set_option maxRecDepth 18000
set_option maxHeartbeats 1450000

def signedName (l : Literal Nat) : Nat := 3*l.1 + if l.2 then 0 else 1

def bitColour (b : Bool) : Fin 3 := if b then 1 else 0

def itsBit (c : Fin 3) : Bool := decide (c = 1)

def signedPaint (a : Nat → Bool) (x : Nat) : Fin 3 :=
  bitColour (if x%3 = 1 then !(a (x/3)) else a (x/3))

theorem signed_paint_reads (a : Nat → Bool) (l : Literal Nat) :
    signedPaint a (signedName l) = bitColour (l.eval a) := by
  rcases l with ⟨v,flag⟩
  cases flag with
  | false =>
    have r : (3*v+1)%3 = 1 := by omega
    have q : (3*v+1)/3 = v := by omega
    cases b : a v <;> simp [signedPaint,signedName,Literal.eval,r,q,b]
  | true =>
    have r : (3*v)%3 = 0 := by omega
    have q : (3*v)/3 = v := by omega
    simp [signedPaint,signedName,Literal.eval,r,q]

theorem signed_paint_binary (a : Nat → Bool) (x : Nat) : signedPaint a x ≠ 2 := by
  unfold signedPaint
  cases (if x%3 = 1 then !(a (x/3)) else a (x/3)) <;> decide

private theorem name_safe (l : Literal Nat) : IsPort (signedName l) := by
  rcases l with ⟨v,flag⟩
  cases flag <;> simp [signedName,IsPort]

private theorem binary_shade : ∀ x : Fin 3, x ≠ 2 → x = bitColour (itsBit x) := by decide

private theorem binary_opposites : ∀ x y : Fin 3, x ≠ 2 → y ≠ 2 → x ≠ y → itsBit y = !(itsBit x) := by decide

private theorem opposite_colour : ∀ b : Bool, bitColour b ≠ bitColour (!b) := by decide

private theorem bit_colour_injective : Function.Injective bitColour := by
  have fact : ∀ x y : Bool, bitColour x = bitColour y → x = y := by decide
  intro x y
  exact fact x y

def sourceWire (v : Nat) : Site := wire (signedName (v,true)) (signedName (v,false))

def clausePorts (c : Clause Nat) : Triple :=
  (signedName (c.getD 0 (0,false)),signedName (c.getD 1 (0,false)),signedName (c.getD 2 (0,false)))

def sourcePalette (f : CNF Nat) : List Nat :=
  f.distinctVars.flatMap fun v => [signedName (v,true),signedName (v,false)]

def image (f : CNF Nat) : Bank :=
  palette (sourcePalette f) :: (f.distinctVars.map sourceWire ++ f.map (fun c => triangleSite (clausePorts c)))

theorem encoded_bank_legal (f : CNF Nat) :
    ∀ s ∈ image f, Scoped s.1 ∧ s.2 ⊆ s.1.1 := by
  intro s present
  rcases List.mem_cons.mp present with rfl | more
  · exact palette_legal _
  · rcases List.mem_append.mp more with wires | clauses
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp wires
      exact wire_legal ..
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp clauses
      exact triangle_legal _

theorem clause_ports_safe (c : Clause Nat) : ∀ x ∈ ports (clausePorts c), IsPort x := by
  intro x used
  simp only [ports,clausePorts,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> exact name_safe _

private theorem name_live {f : CNF Nat} {v : Nat} (live : v ∈ f.vars) (flag : Bool) :
    signedName (v,flag) ∈ sourcePalette f := by
  have known : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr live
  exact List.mem_flatMap.mpr ⟨v,known,by cases flag <;> simp⟩

private theorem literal_live {f : CNF Nat} {c : Clause Nat} {l : Literal Nat} (clauseIn : c ∈ f) (read : l ∈ c) :
    l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨c,clauseIn,l.2,read⟩

private theorem clause_truth (a : Nat → Bool) (l m n : Literal Nat) :
    (¬ (l.eval a = m.eval a ∧ m.eval a = n.eval a)) ↔
      Clause.eval a [l,m,n] = true ∧ Clause.eval (fun v => !(a v)) [l,m,n] = true := by
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_complement]
  cases l.eval a <;> cases m.eval a <;> cases n.eval a <;> decide

theorem signed_wire_support (a : Nat → Bool) (v : Nat) : LocalFit (sourceWire v) (signedPaint a) := by
  apply (wire_exact (signed_paint_binary a _) (signed_paint_binary a _)).mpr
  rw [signed_paint_reads,signed_paint_reads]
  cases b : a v <;> simp [Literal.eval,bitColour,b]

theorem signed_palette_support (a : Nat → Bool) (ns : List Nat) : LocalFit (palette ns) (signedPaint a) :=
  (palette_exact ..).mpr (fun v _ => signed_paint_binary a v)

theorem signed_triangle_support (a : Nat → Bool) (l m n : Literal Nat) :
    LocalFit (triangleSite (clausePorts [l,m,n])) (signedPaint a) ↔
      ¬ (l.eval a = m.eval a ∧ m.eval a = n.eval a) := by
  rw [triangle_exact (clause_ports_safe _) (fun v _ => signed_paint_binary a v)]
  change (¬ (signedPaint a (signedName l) = signedPaint a (signedName m) ∧
    signedPaint a (signedName m) = signedPaint a (signedName n))) ↔ _
  simp only [signed_paint_reads,bit_colour_injective.eq_iff]

theorem image_exact {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    Represented (image f) ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨paint,model⟩
    let a (v : Nat) := itsBit (paint (signedName (v,true)))
    have paletteFit : LocalFit (palette (sourcePalette f)) paint := model _ List.mem_cons_self
    have binary {v : Nat} (used : v ∈ f.vars) (flag : Bool) : paint (signedName (v,flag)) ≠ 2 :=
      (palette_exact ..).mp paletteFit _ (name_live used flag)
    have reads (l : Literal Nat) (used : l.1 ∈ f.vars) : paint (signedName l) = bitColour (l.eval a) := by
      rcases l with ⟨v,flag⟩
      cases flag with
      | true =>
        exact binary_shade _ (binary used true)
      | false =>
        have inImage : sourceWire v ∈ image f := List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr used)))
        have apart := (wire_exact (binary used true) (binary used false)).mp (model _ inImage)
        have opposite := binary_opposites _ _ (binary used true) (binary used false) apart
        have negative : (show Literal Nat from (v,false)).eval a = !(a v) := by
          cases h : a v <;> simp [Literal.eval,h]
        rw [negative]
        exact (binary_shade _ (binary used false)).trans (congrArg bitColour opposite)
    refine ⟨a,?_⟩
    simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff]
    have all (c : Clause Nat) (seen : c ∈ f) :
        c.eval a = true ∧ c.eval (fun v => !(a v)) = true := by
      obtain ⟨l,m,n,rfl⟩ := List.length_eq_three.mp (width c seen).1
      have known : triangleSite (clausePorts [l,m,n]) ∈ image f :=
        List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem seen))
      have aLive := literal_live seen (show l ∈ [l,m,n] by simp)
      have bLive := literal_live seen (show m ∈ [l,m,n] by simp)
      have cLive := literal_live seen (show n ∈ [l,m,n] by simp)
      have noUniform := (triangle_exact (clause_ports_safe [l,m,n]) (a := paint) (by
        intro x used
        change x ∈ [signedName l,signedName m,signedName n] at used
        simp only [List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with rfl | rfl | rfl
        · exact binary aLive l.2
        · exact binary bLive m.2
        · exact binary cLive n.2)).mp (model _ known)
      apply (clause_truth a l m n).mp
      intro ⟨same₁,same₂⟩
      apply noUniform
      change paint (signedName l) = paint (signedName m) ∧ paint (signedName m) = paint (signedName n)
      simp only [reads l aLive,reads m bLive,reads n cLive,same₁,same₂,and_self]
    exact ⟨fun c live => (all c live).1,fun c live => (all c live).2⟩
  · rintro ⟨a,model⟩
    have check : ∀ c ∈ f, c.eval a = true ∧ c.eval (fun v => !(a v)) = true := by
      simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff] at model
      exact fun c used => ⟨model.1 c used,model.2 c used⟩
    refine ⟨signedPaint a,?_⟩
    intro s used
    rcases List.mem_cons.mp used with rfl | tail
    · exact signed_palette_support a _
    · rcases List.mem_append.mp tail with wires | clauses
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp wires
        exact signed_wire_support a v
      · obtain ⟨c,seen,rfl⟩ := List.mem_map.mp clauses
        obtain ⟨l,m,n,rfl⟩ := List.length_eq_three.mp (width c seen).1
        exact (signed_triangle_support a l m n).mpr ((clause_truth a l m n).mpr (check [l,m,n] seen))

def guardedImage (f : CNF Nat) : Bank :=
  if EUThreeSAT.syntaxCheck f then image f else [wire 0 0]

theorem guarded_image_exact (f : CNF Nat) : Represented (guardedImage f) ↔ f ∈ NAEEUThreeSAT := by
  by_cases accepted : EUThreeSAT.syntaxCheck f = true
  · have width := (EUThreeSAT.syntaxCheck_iff f).mp accepted
    rw [guardedImage,ite_eq_left accepted,image_exact width]
    exact ⟨fun r => ⟨width,r⟩,And.right⟩
  · rw [guardedImage,ite_eq_right accepted]
    refine iff_of_false ?_ (fun answer => accepted ((EUThreeSAT.syntaxCheck_iff f).mpr answer.1))
    rintro ⟨paint,fit⟩
    obtain ⟨_,_,f',proper,_,_⟩ := fit (wire 0 0) List.mem_cons_self
    have self : ColourApexFold.adjacent (wire 0 0).1 0 0 = true := by decide
    exact proper 0 (by simp [wire]) 0 (by simp [wire]) self rfl

#print axioms image_exact
#print axioms guarded_image_exact

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier
