import ResidualAffineSharedEliminationNative

/-! Compile the union of binary labels once, then test all equations against common pivots. -/
namespace CanonicalResidual.AffineSharedElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open XORSAT.Dense (Row Holds Width dot encSystem)
open scoped Cslib.Complexity.XORSAT.Dense

abbrev Batch := XORSAT.System × XORSAT.System
abbrev DenseBatch := Nat × (XORSAT.Dense.System × XORSAT.Dense.System)

private def partition (p : XORSAT.Dense.Input × Nat) : DenseBatch :=
  (p.1.width,(p.1.rows.take p.2,p.1.rows.drop p.2))

def pack (p : Batch) : DenseBatch :=
  partition (XORSAT.compile (p.1 ++ p.2),p.1.length)

def rowAt (p : Batch) (e : AffineEquation Nat) : Row :=
  ⟨(XORSAT.labels (p.1 ++ p.2)).map (XORSAT.coefficient e.vars),e.rhs⟩

theorem pack_eq (p : Batch) :
    pack p = ((XORSAT.labels (p.1 ++ p.2)).length,(p.1.map (rowAt p),p.2.map (rowAt p))) := by
  simp [pack,partition,XORSAT.compile,rowAt,List.map_append]

theorem width (p : Batch) : Width (pack p).1 (pack p).2.1 := by
  rw [pack_eq]
  intro r hr
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  exact List.length_map _

theorem map_holds (p : Batch) (a : Nat → Bool) :
    Holds (pack p).2.1 ((XORSAT.labels (p.1 ++ p.2)).map a) ↔ p.1.Holds a := by
  rw [pack_eq]
  constructor
  · intro core e he
    have bit := core (rowAt p e) (List.mem_map_of_mem he)
    change dot ((rowAt p e).coeffs) ((XORSAT.labels (p.1 ++ p.2)).map a) = e.rhs at bit
    rw [rowAt,XORSAT.dot_compile_row (p.1 ++ p.2) e (List.mem_append_left _ he) a] at bit
    exact bit
  · intro core _ used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    change dot ((rowAt p e).coeffs) ((XORSAT.labels (p.1 ++ p.2)).map a) = e.rhs
    rw [rowAt,XORSAT.dot_compile_row (p.1 ++ p.2) e (List.mem_append_left _ he) a]
    exact core e he

theorem labels_assignment (ns : List Nat) (unique : ns.Nodup)
    (bits : List Bool) (len : bits.length = ns.length) : ∃ a : Nat → Bool, ns.map a = bits := by
  induction ns generalizing bits with
  | nil => exact ⟨fun _ => false,(List.length_eq_zero_iff.mp len).symm⟩
  | cons v ns ih =>
    cases bits with
    | nil => simp at len
    | cons b rest =>
      obtain ⟨a,model⟩ := ih (List.nodup_cons.mp unique).2 rest (Nat.add_right_cancel len)
      refine ⟨Function.update a v b,?_⟩
      simp only [List.map_cons,Function.update_self,List.cons.injEq,true_and]
      rw [← model]
      exact List.map_congr_left fun w used => Function.update_of_ne
        (fun eq : w = v => (List.nodup_cons.mp unique).1 (eq ▸ used)) b a

def runDense (p : DenseBatch) : Bool × List Bool :=
  let shared := scan p.1 p.2.1
  (shared.2,p.2.2.map (query shared))

def run (p : Batch) : Bool × List Bool := runDense (pack p)

theorem run_live (p : Batch) : (run p).1 = true ↔ XORSAT.Satisfiable p.1 := by
  change (scan (pack p).1 (pack p).2.1).2 = true ↔ _
  rw [scan_decides (width p)]
  constructor
  · rintro ⟨bits,len,model⟩
    have n : (pack p).1 = (XORSAT.labels (p.1 ++ p.2)).length := by rw [pack_eq]
    obtain ⟨a,ha⟩ := labels_assignment _ (XORSAT.nodup_labels _) bits (len.trans n)
    exact ⟨a,(map_holds p a).mp (ha.symm ▸ model)⟩
  · rintro ⟨a,ha⟩
    exact ⟨_,by rw [pack_eq,List.length_map],(map_holds p a).mpr ha⟩

private theorem reply_exact (p : Batch) (e : AffineEquation Nat) (used : e ∈ p.2) :
    query (scan (pack p).1 (pack p).2.1) (rowAt p e) = true ↔ ∀ a, p.1.Holds a → e.Holds a := by
  rw [query_exact (width p) (by rw [pack_eq]; exact List.length_map _)]
  have n : (pack p).1 = (XORSAT.labels (p.1 ++ p.2)).length := by rw [pack_eq]
  have row (a : Nat → Bool) :
      dot (rowAt p e).coeffs ((XORSAT.labels (p.1 ++ p.2)).map a) = (rowAt p e).rhs ↔ e.Holds a := by
    rw [rowAt,XORSAT.dot_compile_row (p.1 ++ p.2) e (List.mem_append_right _ used) a]
    rfl
  constructor
  · intro exact' a core
    exact (row a).mp (exact' _ ((List.length_map _).trans n.symm) ((map_holds p a).mpr core))
  · intro lies bits len model
    obtain ⟨a,ha⟩ := labels_assignment _ (XORSAT.nodup_labels _) bits (len.trans n)
    rw [← ha]
    exact (row a).mpr (lies a ((map_holds p a).mp (ha.symm ▸ model)))

theorem run_replies (p : Batch) (i : Nat) :
    (run p).2[i]? = some true ↔
      ∃ e, p.2[i]? = some e ∧ ∀ a, p.1.Holds a → e.Holds a := by
  change ((pack p).2.2.map (query (scan (pack p).1 (pack p).2.1)))[i]? = _ ↔ _
  conv_lhs => lhs; rw [List.getElem?_map]
  have qs : (pack p).2.2 = p.2.map (rowAt p) := by rw [pack_eq]
  rw [qs,List.getElem?_map]
  cases h : p.2[i]? with
  | none => simp
  | some e =>
    have used := List.mem_of_getElem? h
    simpa using reply_exact p e used

private abbrev C := XORSAT.encoding
private abbrev D := encPair encUnary (encPair encSystem encSystem)
private abbrev K := encPair (encList (encOption XORSAT.Dense.encRow)) encBool
private abbrev O := encPair encBool (encList encBool)

theorem pack_poly : ComputableInPolyTime pack (encPair C C) D := by
  have separate : ComputableInPolyTime partition (encPair XORSAT.Dense.encInput encUnary) D := by
    unfold partition
    fun_prop
  have joined := listAppend' (fst C C) (snd C C)
  exact separate.comp ((XORSAT.computableInPolyTime_compile.comp joined).prod
    ((length_list (encAffineEquation encNat)).comp (fst C C)))

theorem runDense_poly : ComputableInPolyTime runDense D O := by
  let lists := snd encUnary (encPair encSystem encSystem)
  let widthAndSource := (fst encUnary (encPair encSystem encSystem)).prod lists.fst'
  let tape := scan_poly.comp widthAndSource
  let pair := encPair K encSystem
  have answers := mapWithInput
    (f := fun p : (Tape × Bool) × XORSAT.Dense.System => query p.1)
    (snd K encSystem) (query_poly.comp ((fst pair XORSAT.Dense.encRow).fst'.prod (snd pair XORSAT.Dense.encRow)))
  exact (((fst K encSystem).snd'.prod answers).comp (tape.prod lists.snd')).of_enc_eq (fun _ => rfl)

theorem run_poly : ComputableInPolyTime run (encPair C C) O := runDense_poly.comp pack_poly

end CanonicalResidual.AffineSharedElimination
