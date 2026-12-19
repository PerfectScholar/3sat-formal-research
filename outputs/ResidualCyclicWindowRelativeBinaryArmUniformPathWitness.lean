import ResidualCyclicWindowRelativeBinaryArmUniformPathNative
import ResidualColourSignedPairProjectionNative
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRelativeBasis (holds_append)
open ParityHub (Repair)

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

def locks (k : Nat) (g : Rows) (a : Nat → Bool) : Rows :=
  ((XORSAT.labels g).filter fun v => !(targetNames k).contains v).map fun v => pin v (a v)

def demands (k : Nat) (a : Nat → Bool) : Rows :=
  ((List.range k).filter a).map fun i => pin (k+i) true

def query (k : Nat) (g : Rows) (a : Nat → Bool) : Rows := g ++ locks k g a ++ demands k a

private theorem locks_exact (k : Nat) (g : Rows) (a b : Nat → Bool) :
    (locks k g a).Holds b ↔ ∀ v ∈ XORSAT.labels g,v ∉ targetNames k → b v = a v := by
  simp only [locks,AffineSystem.Holds,List.forall_mem_map,List.mem_filter,pin_exact,and_imp]
  simp

private theorem demands_exact (k : Nat) (a b : Nat → Bool) :
    (demands k a).Holds b ↔ ∀ i < k,a i = true → b (k+i) = true := by
  simp only [demands,AffineSystem.Holds,List.forall_mem_map,List.mem_filter,List.mem_range,pin_exact,and_imp]

theorem query_exact (k : Nat) (g : Rows) (a : Nat → Bool) :
    XORSAT.Satisfiable (query k g a) ↔ Repair k g a := by
  constructor
  · rintro ⟨x,all⟩
    have result := (holds_append ..).mp all
    obtain ⟨model,kept⟩ := (holds_append ..).mp result.1
    let b (v : Nat) := if v ∈ targetNames k then x v else a v
    have agrees : Cofactor.AgreesOutside (targetNames k) b a := fun _ hv => ite_eq_right hv
    refine ⟨b,agrees,?_,(board_exact k b).mpr ?_⟩
    · intro e he
      have same : e.vars.map b = e.vars.map x := List.map_congr_left fun v hv => by
        by_cases touched : v ∈ targetNames k
        · simp [b,touched]
        · have label := XORSAT.mem_labels.mpr ⟨e,he,hv⟩
          exact (agrees v touched).trans (((locks_exact k g a x).mp kept v label touched).symm)
      simpa only [AffineEquation.Holds,same] using model e he
    · intro i hi on
      have outside : i ∉ targetNames k := fun h => by have lo := ((targetNames_exact k i).mp h).1; omega
      have activeA := (agrees i outside).symm.trans on
      have requested := (demands_exact k a x).mp result.2 i hi activeA
      have inside : k+i ∈ targetNames k := (targetNames_exact ..).mpr (by omega)
      simpa [b,inside] using requested
  · rintro ⟨b,agrees,model,sat⟩
    refine ⟨b,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨model,?_⟩,?_⟩⟩
    · exact (locks_exact k g a b).mpr fun v _ off => agrees v off
    · apply (demands_exact k a b).mpr
      intro i hi on
      have outside : i ∉ targetNames k := fun h => by have lo := ((targetNames_exact k i).mp h).1; omega
      exact (board_exact k b).mp sat i hi ((agrees i outside).trans on)

theorem query_congr {k : Nat} {g : Rows} {a b : Nat → Bool}
    (labels : ∀ v ∈ XORSAT.labels g,a v = b v) (guards : ∀ i < k,a i = b i) :
    query k g a = query k g b := by
  have l : locks k g a = locks k g b := by
    apply List.map_congr_left
    intro v hv
    rw [labels v (List.mem_filter.mp hv).1]
  have d : demands k a = demands k b := by
    unfold demands
    rw [List.filter_congr fun i hi => guards i (List.mem_range.mp hi)]
  simp only [query,l,d]

def names (s : State) : List Nat := XORSAT.labels s.1 ++ List.range s.2.length

def certificate (p : State × List Nat) : Bool :=
  let a := p.2.contains
  AffineRows.test p.1.1 a && !XORSAT.solve (query p.1.2.length p.1.1 a)

theorem certificate_exact (s : State) (w : List Nat) :
    certificate (s,w) = true ↔ s.1.Holds w.contains ∧ ¬ Repair s.2.length s.1 w.contains := by
  simp [certificate,AffineRows.test_exact,Bool.eq_false_iff,XORSAT.solve_eq_true_iff,query_exact]

theorem certificate_sound (s : State) (w : List Nat) (yes : certificate (s,w) = true) : s ∈ Nonuniform := by
  obtain ⟨model,fail⟩ := (certificate_exact s w).mp yes
  exact fun uniform => fail (uniform w.contains model)

theorem certificate_complete (s : State) (bad : s ∈ Nonuniform) :
    ∃ w, certificate (s,w) = true ∧ w.Sublist (names s) := by
  change ¬ ∀ a,s.1.Holds a → Repair s.2.length s.1 a at bad
  push Not at bad
  obtain ⟨a,model,fail⟩ := bad
  let w := (names s).filter a
  have same (v : Nat) (hv : v ∈ names s) : w.contains v = a v := by
    apply Bool.eq_iff_iff.mpr
    simp [w,hv]
  have labels (v : Nat) (hv : v ∈ XORSAT.labels s.1) : w.contains v = a v :=
    same v (List.mem_append_left _ hv)
  have guards (v : Nat) (hv : v < s.2.length) : w.contains v = a v :=
    same v (List.mem_append_right _ (List.mem_range.mpr hv))
  have newModel : s.1.Holds w.contains := by
    intro e he
    have reads : e.vars.map w.contains = e.vars.map a := List.map_congr_left fun v hv =>
      labels v (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
    simpa only [AffineEquation.Holds,reads] using model e he
  refine ⟨w,(certificate_exact ..).mpr ⟨newModel,?_⟩,List.filter_sublist⟩
  intro yes
  apply fail
  apply (query_exact ..).mp
  rw [← query_congr labels guards]
  exact (query_exact ..).mpr yes

private abbrev U := encUnary
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev W := encPair S Ns
private abbrev Job := encPair (encPair U G) Ns

attribute [local irreducible] ComputableInPolyTime

private theorem pin_poly : ComputableInPolyTime (fun p : Nat × Bool => pin p.1 p.2)
    (encPair N B) E := by
  unfold pin
  exact encAffineEquation_mk_polyTime N (cons' (fst N B) (const (encOut := Ns) [])) (snd N B)

private theorem indices_poly : ComputableInPolyTime (fun k : Nat => List.range k) U Ns :=
  ((map unary_to_binary).comp range).of_enc_eq (fun k => by simp [Function.comp_apply])

theorem query_poly : ComputableInPolyTime (fun p : (Nat × Rows) × List Nat => query p.1.1 p.1.2 p.2.contains)
    Job G := by
  let c := fst (encPair U G) Ns
  let base := fst Job N
  let v := snd Job N
  let names := AffineRows.labels_poly.comp c.snd'
  let hidden := targetNames_poly.comp c.fst'
  let keep := bool_not.comp (contains (hidden.comp base) v)
  let exterior := filterWithInput (test := fun (p : (Nat × Rows) × List Nat) v =>
    !(targetNames p.1.1).contains v) names keep
  let truth := contains base.snd' v
  let locks_ := mapWithInput (f := fun (p : (Nat × Rows) × List Nat) v => pin v (p.2.contains v))
    exterior (pin_poly.comp (v.prod truth))
  let guards := indices_poly.comp c.fst'
  let requested := filterWithInput (test := fun (p : (Nat × Rows) × List Nat) i => p.2.contains i) guards truth
  let k := unary_to_binary.comp base.fst'.fst'
  let add := pin_poly.comp ((binary_add' k v).prod (const (encOut := B) true))
  let req := mapWithInput (f := fun (p : (Nat × Rows) × List Nat) i => pin (p.1.1+i) true) requested add
  unfold query locks demands
  exact listAppend' (listAppend' c.snd' locks_) req

private theorem certBoard_poly : ComputableInPolyTime (fun p : Rows × List Nat => AffineRows.test p.1 p.2.contains)
    (encPair G Ns) B := by
  let data := encPair G Ns
  let ctx := fst data E
  let row := snd data E
  let q := encPair data E
  let vals := mapWithInput (f := fun (p : (Rows × List Nat) × AffineEquation Nat) v => p.1.2.contains v)
    (encAffineEquation_vars_polyTime N row) (contains (fst q N).fst'.snd' (snd q N))
  let result := ColourApexFold.SignedPairs.sum_bool_poly.comp vals
  let test := result.decide_eq' (encAffineEquation_rhs_polyTime N row)
  unfold AffineRows.test
  exact allWithInput (test := fun (p : Rows × List Nat) e => decide (e.Holds p.2.contains)) (fst G Ns) test

theorem certificate_poly : ComputableInPolyTime certificate W B := by
  let s := fst S Ns
  let w := snd S Ns
  let k := (length_list BatchBinary.encRow).comp s.snd'
  let answer := certBoard_poly.comp (s.fst'.prod w)
  let q := query_poly.comp ((k.prod s.fst').prod w)
  unfold certificate
  exact bool_and' answer (bool_not.comp (XORSAT.computableInPolyTime_solve.comp q))

theorem names_poly : ComputableInPolyTime names S Ns := by
  let old := AffineRows.labels_poly.comp (fst G F)
  let guardList := indices_poly.comp ((length_list BatchBinary.encRow).comp (snd G F))
  unfold names
  exact listAppend' old guardList

theorem nonuniform_mem_NP : Nonuniform ∈ NP S := by
  obtain ⟨p,hp⟩ := names_poly.polyBounded_length.exists_polynomial
  apply mem_NP_of_check (p := p) (Decoder.list Decoder.nat) certificate_poly certificate_sound
  intro s yes
  obtain ⟨w,valid,sub⟩ := certificate_complete s yes
  exact ⟨w,valid,(length_encList_sublist N sub).trans (hp s)⟩

theorem nonuniform_npComplete : NPComplete S Nonuniform :=
  ⟨nonuniform_mem_NP,nonuniform_npHard⟩

theorem uniform_coNPComplete : coNPComplete S {s | Uniform s} := by
  have same : Nonuniformᶜ = {s | Uniform s} := by
    ext s
    change (¬ ¬ Uniform s) ↔ Uniform s
    exact not_not
  rw [← same]
  exact nonuniform_npComplete.compl

#print axioms query_exact
#print axioms certificate_exact
#print axioms certificate_complete
#print axioms query_poly
#print axioms certificate_poly
#print axioms nonuniform_npComplete
#print axioms uniform_coNPComplete

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath
