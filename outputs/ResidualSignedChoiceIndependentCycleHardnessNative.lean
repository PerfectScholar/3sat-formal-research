import ResidualSignedChoiceIndependentCycleHardness

namespace CanonicalResidual.SignedChoice.CyclicSupport.IndependentCycles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (Core encCore coreSAT core_complete)

set_option maxHeartbeats 1100000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev GraphEnc := encPair V G
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev H := encPair N R
private abbrev T := encList H
abbrev encQuery : Query ↪ List Bool := encPair T C

theorem name_poly (slot : Nat) : ComputableInPolyTime (fun v => name v slot) N N :=
  binary_add' (binary_mul' (const 3) id') (const slot)

theorem block_poly : ComputableInPolyTime block N T := by
  let a := name_poly 0
  let b := name_poly 1
  let c := name_poly 2
  let ar := cons' (a.prod (const (encOut := B) false))
    (cons' (c.prod (const (encOut := B) true)) (const (encOut := R) []))
  let br := cons' (b.prod (const (encOut := B) false))
    (cons' (a.prod (const (encOut := B) true)) (const (encOut := R) []))
  let cr := cons' (c.prod (const (encOut := B) false))
    (cons' (b.prod (const (encOut := B) true)) (const (encOut := R) []))
  exact cons' (a.prod ar) (cons' (b.prod br) (cons' (c.prod cr) (const (encOut := T) [])))

theorem instanceFor_poly : ComputableInPolyTime instanceFor C encQuery := by
  have listed := (flatMapWithInput (f := fun (_ : List Nat) v => block v)
    (id' (encIn := V)) (block_poly.comp (snd V N))).comp (CNF.computableInPolyTime_distinctVars N)
  exact listed.prod (CNF.computableInPolyTime_relabel (name_poly 0))

theorem formula_poly : ComputableInPolyTime formula encQuery C :=
  listAppend' ((map (snd N R)).comp (fst T C)) (snd T C)

theorem graphOf_poly : ComputableInPolyTime graphOf encQuery GraphEnc := by
  have edges := mapWithInput (f := fun (row : Nat × Clause Nat) l => (l.1,row.1))
    (snd N R) ((snd H L).fst'.prod (fst H L).fst')
  have graphEdges := flatMapWithInput (f := fun (_ : Held) row => row.2.map (fun l => (l.1,row.1)))
    (id' (encIn := T)) (edges.comp (snd T H))
  exact (((map (fst N R))).prod graphEdges).comp (fst T C)

theorem matching_recognizer_poly : ComputableInPolyTime (fun f => compress (graphOf (instanceFor f))) C
    (encOption G) := compress_poly.comp (graphOf_poly.comp instanceFor_poly)

abbrev EasySupport := {q : Query // (∀ r ∈ formula q,r.length ≤ 3) ∧
    Closed (graphOf q) ∧ (compress (graphOf q)).isSome = true}

def encEasy : EasySupport ↪ List Bool := (Function.Embedding.subtype _).trans encQuery

def easySAT : Set EasySupport := {q | (formula q.val).Satisfiable}

def toEasy (f : Core) : EasySupport :=
  ⟨instanceFor f.val,lifted_width (fun r hr => (f.property.1.1 r hr).1.le),closed_graph _,compressed_exists _⟩

theorem toEasy_poly : ComputableInPolyTime toEasy encCore encEasy := by
  have project : ComputableInPolyTime Subtype.val encCore encCNF := by
    obtain ⟨_,_,code⟩ := (id' (encIn := encCNF)).exists_degree
    exact (code.restrict _).computableInPolyTime
  exact (instanceFor_poly.comp project).of_enc_eq (fun _ => rfl)

theorem toEasy_correct (f : Core) : (formula (toEasy f).val).Satisfiable ↔ f ∈ coreSAT :=
  lifted_satisfiable f.val

theorem easySupport_hard : NPHard encEasy easySAT :=
  core_complete.2.trans ⟨toEasy,toEasy_poly,fun f => (toEasy_correct f).symm⟩

theorem easySupport_complete : NPComplete encEasy easySAT := by
  have project : ComputableInPolyTime Subtype.val encEasy encQuery := by
    obtain ⟨_,_,code⟩ := (id' (encIn := encQuery)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encEasy encCNF easySAT ThreeSAT := by
    refine ⟨fun q => formula q.val,formula_poly.comp project,fun q => ?_⟩
    change (formula q.val).Satisfiable ↔ (∀ r ∈ formula q.val,r.length ≤ 3) ∧ (formula q.val).Satisfiable
    exact (and_iff_right q.property.1).symm
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,easySupport_hard⟩

theorem P_eq_NP_of_easySupport_solver (ask : EasySupport → Bool)
    (native : ComputableInPolyTime ask encEasy encBool) (correct : ∀ q,ask q = true ↔ (formula q.val).Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  easySupport_complete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun q => (correct q).symm⟩) enc

end CanonicalResidual.SignedChoice.CyclicSupport.IndependentCycles
