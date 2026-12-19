import ModThreeResidueReadoutsNative
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Foundations.Data.List.Lookup

/-! Two pivot packets realize a forbidden affine line in the pair
of readouts. Signed copies realize graph disequality on the same domain. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.Hard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ResiduePairs (Ban)
open ParallelPivot (lookup)

set_option maxHeartbeats 2900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

def positive (g : Graph) (v : Nat) : Nat := 2 * g.vertices.idxOf v

def negative (g : Graph) (v : Nat) : Nat := positive g v + 1

def relevant (g : Graph) : List (Nat × Nat) :=
  g.edges.filter (fun e => g.vertices.contains e.1 && g.vertices.contains e.2 && e.1 != e.2)

def line (u v : Nat) (c : F) : List Ban :=
  [((u,0),(v,c+1)),((u,1),(v,c))]

def mirror (g : Graph) (v : Nat) : List Ban :=
  line (positive g v) (negative g v) 1 ++ line (positive g v) (negative g v) 2

def links (g : Graph) : List Ban :=
  g.vertices.flatMap (mirror g) ++
    (relevant g).flatMap (fun e => line (positive g e.1) (negative g e.2) 0)

def copies (vs : List Nat) : List (List F) := vs.flatMap (fun _ => [[1,1],[1,1]])

def encode (g : Graph) : Input := (copies g.vertices,links g)

def Consistent (es : List Ban) (f : Nat → F) : Prop :=
  ∀ e ∈ es,∃ b : Bool,f e.1.1 + bit b ≠ e.1.2 ∧ f e.2.1 + bit b ≠ e.2.2

private theorem two_pivots : ∀ x y c : F,
    ((∃ a : Bool,x + bit a ≠ 0 ∧ y + bit a ≠ c+1) ∧
      (∃ b : Bool,x + bit b ≠ 1 ∧ y + bit b ≠ c)) ↔ x+y ≠ c := by
  decide +kernel

theorem line_exact (u v : Nat) (c : F) (f : Nat → F) :
    Consistent (line u v c) f ↔ f u + f v ≠ c := by
  simpa [Consistent,line] using two_pivots (f u) (f v) c

private theorem nonzero_residues : ∀ x : F,(x ≠ 1 ∧ x ≠ 2) ↔ x = 0 := by decide +kernel

theorem mirror_exact (g : Graph) (v : Nat) (f : Nat → F) :
    Consistent (mirror g v) f ↔ f (negative g v) = -f (positive g v) := by
  have joined : Consistent (mirror g v) f ↔
      Consistent (line (positive g v) (negative g v) 1) f ∧
        Consistent (line (positive g v) (negative g v) 2) f := by
    simp only [mirror,Consistent,List.forall_mem_append]
  rw [joined,line_exact,line_exact,nonzero_residues]
  constructor <;> intro e <;> linear_combination e

theorem links_exact (g : Graph) (f : Nat → F) :
    Consistent (links g) f ↔
      (∀ v ∈ g.vertices,f (negative g v) = -f (positive g v)) ∧
      (∀ (e : Nat × Nat),e ∈ relevant g → f (positive g e.1) ≠ f (positive g e.2)) := by
  have split : Consistent (links g) f ↔
      (∀ v ∈ g.vertices,Consistent (mirror g v) f) ∧
      (∀ e ∈ relevant g,Consistent (line (positive g e.1) (negative g e.2) 0) f) := by
    simp only [Consistent,links,List.forall_mem_append,List.forall_mem_flatMap]
  rw [split]
  constructor
  · rintro ⟨copy,edges⟩
    have mirror := fun v hv => (mirror_exact g v f).mp (copy v hv)
    refine ⟨mirror,fun e he => ?_⟩
    have v : e.2 ∈ g.vertices := by
      have check := (List.mem_filter.mp he).2
      simp [and_assoc] at check
      exact check.2.1
    have no := (line_exact _ _ _ f).mp (edges e he)
    rw [mirror _ v,← sub_eq_add_neg] at no
    exact sub_ne_zero.mp no
  · rintro ⟨copy,edges⟩
    refine ⟨fun v hv => (mirror_exact g v f).mpr (copy v hv),fun e he => ?_⟩
    have v : e.2 ∈ g.vertices := by
      have check := (List.mem_filter.mp he).2
      simp [and_assoc] at check
      exact check.2.1
    apply (line_exact _ _ _ f).mpr
    rw [copy _ v,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (edges e he)

private theorem copies_eq (vs : List Nat) : copies vs = List.replicate (2*vs.length) [1,1] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [copies,List.flatMap_cons] at ih ⊢
    rw [ih,show 2*(v::vs).length = 2*vs.length+1+1 by simp; omega]
    rfl

private theorem block_inside {g : Graph} {i : Nat} (h : i < 2*g.vertices.length) :
    block (encode g) i = [1,1] := by
  simp [block,encode,copies_eq,List.getD_eq_getElem?_getD,h]

private theorem block_outside {g : Graph} {i : Nat} (h : ¬ i < 2*g.vertices.length) :
    block (encode g) i = [] := by
  simp [block,encode,copies_eq,List.getD_eq_getElem?_getD,h]

private def colorSignals (g : Graph) (c : Nat → Nat) (i : Nat) : F :=
  if i < 2*g.vertices.length then
    let w : F := c (g.vertices.getD (i/2) 0)
    if i % 2 = 0 then w else -w
  else 0

private theorem read_positive (g : Graph) (c : Nat → Nat) {v : Nat} (used : v ∈ g.vertices) :
    colorSignals g c (positive g v) = (c v : F) := by
  have fit := List.idxOf_lt_length_iff.mpr used
  have size : positive g v < 2*g.vertices.length := by unfold positive; omega
  have even : positive g v % 2 = 0 := by unfold positive; omega
  have div : positive g v / 2 = g.vertices.idxOf v := by unfold positive; omega
  simp only [colorSignals,ite_eq_left size,even,ite_true,div,List.getD_idxOf used]

private theorem read_negative (g : Graph) (c : Nat → Nat) {v : Nat} (used : v ∈ g.vertices) :
    colorSignals g c (negative g v) = -(c v : F) := by
  have fit := List.idxOf_lt_length_iff.mpr used
  have size : negative g v < 2*g.vertices.length := by unfold negative positive; omega
  have odd : negative g v % 2 ≠ 0 := by unfold negative positive; omega
  have div : negative g v / 2 = g.vertices.idxOf v := by unfold negative positive; omega
  simp only [colorSignals,ite_eq_left size,ite_eq_right odd,div,List.getD_idxOf used]

private theorem full_readout : ∀ v : F,lookup (reachable [1,1]) v = true := by decide +kernel

private theorem val_distinct : ∀ x y : F,x ≠ y → x.val ≠ y.val := by decide +kernel

theorem encode_exact (g : Graph) : Satisfiable (encode g) ↔ g ∈ ThreeColoring := by
  rw [← board_preserves,mem_KColoring_iff]
  constructor
  · rintro ⟨f,model⟩
    have force := (links_exact g f).mp ((board_exact (encode g) f).mp model).2
    refine ⟨fun v => (f (positive g v)).val,fun v _ => (f (positive g v)).val_lt,?_⟩
    intro u hu v hv adj
    obtain ⟨off,edge⟩ := Graph.toSimpleGraph_adj.mp adj
    apply val_distinct
    rcases edge with h | h
    · exact force.2 (u,v) (List.mem_filter.mpr ⟨h,by simp [hu,hv,off]⟩)
    · exact (force.2 (v,u) (List.mem_filter.mpr ⟨h,by simp [hu,hv,off.symm]⟩)).symm
  · rintro ⟨c,bound,proper⟩
    let f := colorSignals g c
    refine ⟨f,(board_exact (encode g) f).mpr ⟨?_,?_⟩⟩
    · intro v _
      apply (reachable_exact _ _).mp
      by_cases fit : v < 2*g.vertices.length
      · rw [block_inside fit]
        exact full_readout _
      · rw [block_outside fit]
        change lookup first (f v) = true
        simp [f,colorSignals,fit,lookup,first]
    · apply (links_exact g f).mpr
      refine ⟨fun v hv => by simp [f,read_negative g c hv,read_positive g c hv],?_⟩
      intro e he
      obtain ⟨edge,mask⟩ := List.mem_filter.mp he
      have h : e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices ∧ e.1 ≠ e.2 := by
        simpa [and_assoc] using mask
      have different := proper e.1 h.1 e.2 h.2.1 (Graph.toSimpleGraph_adj.mpr ⟨h.2.2,Or.inl edge⟩)
      rw [show f (positive g e.1) = (c e.1 : F) from read_positive g c h.1,
        show f (positive g e.2) = (c e.2 : F) from read_positive g c h.2.1]
      intro eq
      apply different
      have a : ((c e.1 : F)).val = c e.1 := ZMod.val_natCast_of_lt (bound _ h.1)
      have b : ((c e.2 : F)).val = c e.2 := ZMod.val_natCast_of_lt (bound _ h.2.1)
      simpa only [a,b] using congrArg ZMod.val eq

private abbrev N := encNat
private abbrev U := encUnary
private abbrev E := encElem
private abbrev B := encBool
private abbrev V := encList N
private abbrev P := encPair N N
private abbrev R := ResiduePairs.encBan
private abbrev S := ResiduePairs.encState
private abbrev J := encPair encGraph N

private theorem vertices_poly : ComputableInPolyTime Graph.vertices encGraph V :=
  encGraph_vertices_polyTime id'

private theorem edges_poly : ComputableInPolyTime Graph.edges encGraph (encList P) :=
  encGraph_edges_polyTime id'

private theorem positive_poly :
    ComputableInPolyTime (fun p : Graph × Nat => positive p.1 p.2) J N := by
  let g := vertices_poly.comp (fst encGraph N)
  let atIndex := (idxOf N).comp (g.prod (snd encGraph N))
  have twice : ComputableInPolyTime (fun i : Nat => 2*i) U U := by
    exact (unary_add.comp ((id' (encIn := U)).prod id')).of_enc_eq (fun i => by simp [two_mul])
  exact unary_to_binary.comp (twice.comp atIndex)

private theorem negative_poly :
    ComputableInPolyTime (fun p : Graph × Nat => negative p.1 p.2) J N :=
  binary_add.comp (positive_poly.prod (const (encOut := N) 1))

private theorem relevant_poly : ComputableInPolyTime relevant encGraph (encList P) := by
  let e := snd encGraph P
  let vs := vertices_poly.comp (fst encGraph P)
  let checks := bool_and' (contains vs e.fst') (contains vs e.snd')
  exact filterWithInput (test := fun g e => g.vertices.contains e.1 && g.vertices.contains e.2 && e.1 != e.2)
    edges_poly (bool_and' checks (bne e.fst' e.snd'))

private theorem line_poly : ComputableInPolyTime (fun p : (Nat × Nat) × F => line p.1.1 p.1.2 p.2)
    (encPair P E) S := by
  let first := (fst P E).fst'
  let second := (fst P E).snd'
  let c := snd P E
  have plus : ComputableInPolyTime (fun c : F => c+1) E E := .of_finite _
  let a := (first.prod (const (encOut := E) (0 : F))).prod (second.prod (plus.comp c))
  let b := (first.prod (const (encOut := E) (1 : F))).prod (second.prod c)
  exact cons' a (cons' b (const []))

private theorem links_poly : ComputableInPolyTime links encGraph S := by
  let sign := positive_poly.prod negative_poly
  let each (c : F) := line_poly.comp (sign.prod (const c))
  let mirrors := flatMapWithInput (f := fun g v => mirror g v) vertices_poly
    (listAppend' (each 1) (each 2))
  let src := fst encGraph P
  let e := snd encGraph P
  let tag := (positive_poly.comp (src.prod e.fst')).prod (negative_poly.comp (src.prod e.snd'))
  let near := flatMapWithInput (f := fun (g : Graph) (e : Nat × Nat) =>
    line (positive g e.1) (negative g e.2) 0)
    relevant_poly (line_poly.comp (tag.prod (const 0)))
  exact listAppend' mirrors near

theorem encode_poly : ComputableInPolyTime encode encGraph encInput := by
  let blocks := flatMapWithInput (f := fun (_ : Graph) (_ : Nat) => ([[1,1],[1,1]] : List (List F)))
    vertices_poly (const (encOut := encList encWord) [[1,1],[1,1]])
  exact blocks.prod links_poly

def Language : Set Input := {q | Satisfiable q}

theorem reduction : PolyTimeReducible encGraph encInput ThreeColoring Language :=
  ⟨encode,encode_poly,fun g => (encode_exact g).symm⟩

theorem npHard : NPHard encInput Language := ThreeColoring_npHard.trans reduction

theorem encode_two_bits (g : Graph) : ∀ cs ∈ (encode g).1,cs = [1,1] := by
  simp [encode,copies_eq]

private theorem line_scope {u v : Nat} {c : F} {e : Ban} (h : e ∈ line u v c) :
    e.1.1 = u ∧ e.2.1 = v := by
  simp only [line,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> simp

theorem encode_live_blocks (g : Graph) (v : Nat) (used : v ∈ ResiduePairs.names (encode g).2) :
    block (encode g) v = [1,1] := by
  apply block_inside
  obtain ⟨e,he,mentions⟩ := ResiduePairs.names_exact.mp used
  have pos {x : Nat} (h : x ∈ g.vertices) : positive g x < 2*g.vertices.length := by
    have fit := List.idxOf_lt_length_iff.mpr h
    unfold positive
    omega
  have neg {x : Nat} (h : x ∈ g.vertices) : negative g x < 2*g.vertices.length := by
    have fit := List.idxOf_lt_length_iff.mpr h
    unfold negative positive
    omega
  have ends : e.1.1 < 2*g.vertices.length ∧ e.2.1 < 2*g.vertices.length := by
    rcases List.mem_append.mp he with first | second
    · obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp first
      have same : e.1.1 = positive g w ∧ e.2.1 = negative g w := by
        rcases List.mem_append.mp h with one | two
        · exact line_scope one
        · exact line_scope two
      exact ⟨same.1 ▸ pos hw,same.2 ▸ neg hw⟩
    · obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp second
      have named : r.1 ∈ g.vertices ∧ r.2 ∈ g.vertices ∧ r.1 ≠ r.2 := by
        simpa [and_assoc] using (List.mem_filter.mp hr).2
      have same := line_scope h
      exact ⟨same.1 ▸ pos named.1,same.2 ▸ neg named.2.1⟩
  rcases mentions with same | same
  · exact same ▸ ends.1
  · exact same ▸ ends.2

def TwoBitLanguage : Set Input := {q |
  (∀ cs ∈ q.1,cs = [1,1]) ∧
  (∀ v ∈ ResiduePairs.names q.2,block q v = [1,1]) ∧ Satisfiable q}

theorem two_bit_reduction : PolyTimeReducible encGraph encInput ThreeColoring TwoBitLanguage :=
  ⟨encode,encode_poly,fun g => ⟨fun h => ⟨encode_two_bits g,encode_live_blocks g,(encode_exact g).mpr h⟩,
    fun h => (encode_exact g).mp h.2.2⟩⟩

theorem two_bit_npHard : NPHard encInput TwoBitLanguage := ThreeColoring_npHard.trans two_bit_reduction

theorem P_eq_NP_of_total (d : Input → Bool) (cost : ComputableInPolyTime d encInput encBool)
    (valid : ∀ q,d q = true ↔ Satisfiable q) {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = NP enc :=
  ThreeColoring_npComplete.P_eq_NP_of_mem_P (reduction.mem_P ⟨d,cost,fun q => (valid q).symm⟩) enc

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.Hard
