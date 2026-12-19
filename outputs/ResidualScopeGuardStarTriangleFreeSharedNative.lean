import ResidualScopeGuardStarTriangleFreeSharedRanks
import ResidualScopeGuardStarTriangleFreeNative
import ResidualUniqueAutarky

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget Shape freshName pad)
open LinearEncoding (Indexed original)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev U := encUnary
private abbrev J := encPair R U
private abbrev S := encPair J U

set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

private theorem sites_native : ComputableInPolyTime sites C (encList S) :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => slots p) (zipIdx R)
    ((mapWithInput (f := fun (p : Indexed) j => (p,j))
      (const (encOut := encList U) (List.range 3)) id').comp (snd C J))

private theorem copy_native : ComputableInPolyTime copy S N :=
  binary_add' (binary_mul' (const 4)
    (binary_add' (binary_mul' (const 3) (unary_to_binary.comp (fst J U).snd'))
      (unary_to_binary.comp (snd J U)))) (const 1)

private theorem reads_native : ComputableInPolyTime reads S L := by
  change ComputableInPolyTime (fun s : Site => s.1.1.getD s.2 (0,false)) S L
  simpa only [List.getD_eq_getElem?_getD] using
    listGetDWithInput (fst J U).fst' (snd J U) (0,false)

private theorem core_native : ComputableInPolyTime core J R := by
  have atSlot (j : Nat) := (copy_native.prod (const (encOut := encBool) true)).comp ((id' (encIn := J)).prod (const j))
  exact cons' (atSlot 0) (cons' (atSlot 1) (cons' (atSlot 2) (const [])))

private theorem fresh_native (g : Gadget) :
    ComputableInPolyTime (fun p : Nat × Nat => freshName g p.1 p.2) (encPair N N) N :=
  binary_add' (binary_mul' (const 4)
    (binary_add' (binary_mul' (const g.bound) (fst N N)) (snd N N))) (const 3)

private theorem pad_native (g : Gadget) : ComputableInPolyTime (pad g) N C := by
  let ctx := fst (encPair N R) L
  let atom := snd (encPair N R) L
  have tagged := ((fresh_native g).comp (ctx.fst'.prod atom.fst')).prod atom.snd'
  exact mapWithInput (f := fun c r => r.relabel (freshName g c)) (const g.formula)
    (mapWithInput (f := fun (p : Nat × Clause Nat) (l : Literal Nat) =>
      (freshName g p.1 l.1,l.2)) (snd N R) tagged)

private abbrev Q := encPair C S
private abbrev T := encPair Q S

theorem colour_poly : ComputableInPolyTime (fun p : CNF Nat × Site => colour p.1 p.2) Q N := by
  let s := (fst Q S).snd'
  let t := snd Q S
  have same : ComputableInPolyTime (fun p : (CNF Nat × Site) × Site => samePosition p.1.2 p.2) T encBool :=
    bool_and' (beq s.snd' t.snd') (beq (reads_native.comp s).fst' (reads_native.comp t).fst')
  have earlier : ComputableInPolyTime (fun p : (CNF Nat × Site) × Site => before p.1.2 p.2) T encBool :=
    unary_lt' t.fst'.snd' s.fst'.snd'
  have counted : ComputableInPolyTime (fun p : CNF Nat × Site => rank p.1 p.2) Q N :=
    length_list_binary' (filterWithInput (filterWithInput (sites_native.comp (fst C S)) same) earlier)
  exact binary_add' (binary_mul' (const 3) counted) (unary_to_binary.comp (snd C S).snd')

theorem compress_poly (g : Gadget) : ComputableInPolyTime (compress g) C C := by
  let s := snd C S
  have source := (binary_mul' (const 2) (reads_native.comp s).fst').prod (reads_native.comp s).snd'
  have port := ((fresh_native g).comp (colour_poly.prod (const g.port.1))).prod (const (encOut := encBool) g.port.2)
  have links : ComputableInPolyTime (fun f : CNF Nat => (sites f).map (sharedLink g (colour f))) C C :=
    mapWithInput sites_native (cons' ((copy_native.comp s).prod (const false))
      (cons' source (cons' port (const []))))
  have cores := (map core_native).comp (zipIdx R)
  have keys := (AutarkyProfile.dedup_poly N).comp (mapWithInput sites_native colour_poly)
  have extras := flatMapWithInput (f := fun (_ : CNF Nat) c => pad g c) keys
    ((pad_native g).comp (snd C N))
  exact listAppend' (listAppend' cores links) extras

/-- The same reduction to the linear triangle-free class, with shared pads. -/
def reduce (g : Gadget) (f : CNF Nat) : CNF Nat := compress g (Barrier.source f)

theorem reduce_poly (g : Gadget) : ComputableInPolyTime (reduce g) C C :=
  (compress_poly g).comp Barrier.source_poly

theorem reduce_shape (g : Gadget) (f : CNF Nat) : Shape (reduce g f) ∧ reduce g f ≠ [] := by
  have shape := Barrier.source_shape f
  refine ⟨compress_shape shape.1,?_⟩
  obtain ⟨r,tail,found⟩ := List.exists_cons_of_ne_nil shape.2
  simp [reduce,compress,encode,assemble,found,List.zipIdx_cons]

theorem reduce_exact (g : Gadget) (f : CNF Nat) : (reduce g f).Satisfiable ↔ f ∈ EUThreeSAT :=
  (sat_iff g _ (fun r hr => ((Barrier.source_shape f).1 r hr).1)).trans (Barrier.source_exact f)

theorem linear_triangle_free_hard :
    NPHard C {f : CNF Nat | (Shape f ∧ f ≠ []) ∧ f.Satisfiable} := by
  obtain ⟨g⟩ := Padding.gadget_exists
  refine EUThreeSAT_npHard.trans ⟨reduce g,reduce_poly g,fun f => ?_⟩
  change f ∈ EUThreeSAT ↔ (Shape (reduce g f) ∧ reduce g f ≠ []) ∧ (reduce g f).Satisfiable
  exact ((and_iff_right (reduce_shape g f)).trans (reduce_exact g f)).symm

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads

