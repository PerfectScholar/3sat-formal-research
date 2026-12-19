import ResidualAffineSignalTriangleBarrier
import ResidualAffineSignalProjectionNative
import ResidualColourTileKeysNative

namespace CanonicalResidual.AffineSignalProjection.TriangleBarrier

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ColourApexFold.TileKeys (lookup lookup_poly lookup_map)

set_option maxRecDepth 5800
set_option maxHeartbeats 1900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev S := encList N
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev I := encPair R encUnary
private abbrev E := encAffineEquation N
private abbrev Elt := encPair N E
private abbrev Es := encList Elt
private abbrev O := encCNFOver S

def encOutput := encOption O

private theorem master_poly : ComputableInPolyTime master N N :=
  binary_add' (binary_mul' (const 8) id') (const 8)

private theorem site_poly (k : Nat) :
    ComputableInPolyTime (fun p : Indexed => site p.2 k) I N :=
  binary_add' (binary_mul' (const 8) (unary_to_binary.comp (snd R encUnary))) (const k)

private theorem master_site_poly (k : Nat) :
    ComputableInPolyTime (fun l : Literal Nat => site l.1 k) L N :=
  binary_add' (binary_mul' (const 8) (fst N B)) (const k)

private theorem slot_poly (j : Nat) :
    ComputableInPolyTime (fun p : Indexed => slot p.1 j) I L := by
  have relabel : ComputableInPolyTime rename L L :=
    (master_poly.comp (fst N B)).prod (snd N B)
  exact listGetDWithInput ((ComputableInPolyTime.map relabel).comp (fst R encUnary)) (const j) (0,true)

private theorem block_poly : ComputableInPolyTime block I C := by
  let t := site_poly 1
  let z := site_poly 2
  let yz := site_poly 3
  let x := slot_poly 0
  let y := slot_poly 1
  let w := slot_poly 2
  let negW := w.fst'.prod (bool_not.comp w.snd')
  let nilRow := const (encIn := I) (encOut := R) []
  let r₁ := cons' x (cons' (t.prod (const true)) nilRow)
  let r₂ := cons' y (cons' (yz.prod (const false)) nilRow)
  let r₃ := cons' (z.prod (const false)) (cons' w nilRow)
  let r₄ := cons' (z.prod (const true)) (cons' negW nilRow)
  exact (cons' r₁ (cons' r₂ (cons' r₃ (cons' r₄ (const (encOut := C) []))))).of_enc_eq
    (fun _ => rfl)

private theorem masterBinding_poly : ComputableInPolyTime masterBinding L Elt := by
  let first := master_site_poly 0
  let second := master_site_poly 4
  let edge := cons' first (cons' second (const (encOut := S) []))
  let eqn := encAffineEquation_mk_polyTime N edge (const false)
  exact ((master_poly.comp (fst N B)).prod eqn).of_enc_eq (fun _ => rfl)

private theorem localBindings_poly : ComputableInPolyTime localBindings I Es := by
  let nilSupport := const (encIn := I) (encOut := S) []
  let off := const (encIn := I) (encOut := B) false
  let p₁ := site_poly 1
  let p₂ := site_poly 2
  let p₃ := site_poly 3
  let a := p₁.prod (encAffineEquation_mk_polyTime N (cons' p₁ (cons' p₂ nilSupport)) off)
  let b := p₂.prod (encAffineEquation_mk_polyTime N (cons' p₁ (cons' p₃ nilSupport)) off)
  let c := p₃.prod (encAffineEquation_mk_polyTime N (cons' p₂ (cons' p₃ nilSupport)) off)
  let old := (ComputableInPolyTime.map masterBinding_poly).comp (fst R encUnary)
  exact (listAppend' old (cons' a (cons' b (cons' c (const (encOut := Es) []))))).of_enc_eq
    (fun _ => rfl)

theorem make_poly : ComputableInPolyTime make C (encPair C Es) := by
  let indexed := zipIdx R
  let rowWork := flatMapWithInput (f := fun (_ : CNF Nat) p => block p) indexed
    (block_poly.comp (snd C I))
  let edgeWork := flatMapWithInput (f := fun (_ : CNF Nat) p => localBindings p) indexed
    (localBindings_poly.comp (snd C I))
  exact (cons' (const (encOut := R) [(0,false)]) rowWork).prod
    (cons' (const (encOut := Elt) (rowBinding 0 dummyEdge)) edgeWork)

def compile (f : CNF Nat) : Option (CNF Signal) := project (make f)

theorem compile_poly : ComputableInPolyTime compile encCNF encOutput := project_poly.comp make_poly

theorem compile_some (f : CNF Nat) : ∃ m,compile f = some m := by
  simp [compile,project,fits_make]

theorem compile_projection {f : CNF Nat} {m : CNF Signal}
    (done : compile f = some m) (width : ∀ c ∈ f,c.length ≤ 3) (source : Nat → Bool) :
    (∃ a,sourceAssignment a = source ∧ m.eval (value a) = true) ↔ f.eval source = true := by
  constructor
  · rintro ⟨a,rfl,eval⟩
    exact restrict_visible width ((project_exact done a).mp eval)
  · intro yes
    exact ⟨retained f source,retained_reads_source f source,
      (project_exact done _).mpr (model_extend width yes)⟩

abbrev Valuation := List (Nat × Bool)

def sourceNames (f : CNF Nat) : List Nat := f.flatten.map Prod.fst

def recover (q : Valuation × CNF Nat) : Valuation :=
  (sourceNames q.2).map fun n => (n,sourceAssignment (lookup false q.1) n)

theorem recover_poly : ComputableInPolyTime recover (encPair R C) R := by
  let input := encPair R C
  let names := (ComputableInPolyTime.map (fst N B)).comp ((flatten L).comp (snd R C))
  let q := fst input N
  let n := snd input N
  let first := binary_mul' (const 8) n
  let second := binary_add' first (const 4)
  let read := lookup_poly B false
  let bit := bool_xor.comp ((read.comp (q.fst'.prod first)).prod (read.comp (q.fst'.prod second)))
  exact (mapWithInput (f := fun (p : Valuation × CNF Nat) i =>
    (i,lookup false p.1 (8*i) ^^ lookup false p.1 (8*i+4))) names (n.prod bit)).of_enc_eq
      (fun _ => by simp [recover,sourceNames,sourceAssignment,masterEdge,site,value_pair])

theorem recover_correct {f : CNF Nat} {m : CNF Signal} (done : compile f = some m)
    (width : ∀ c ∈ f,c.length ≤ 3) (w : Valuation)
    (found : m.eval (value (lookup false w)) = true) :
    f.eval (lookup false (recover (w,f))) = true := by
  let a := sourceAssignment (lookup false w)
  have sourceModel := (compile_projection done width a).mp ⟨_,rfl,found⟩
  apply (eval_agreement f a (lookup false (recover (w,f))) ?_).mp sourceModel
  intro c hc l hl
  have used : l.1 ∈ sourceNames f :=
    List.mem_map_of_mem (List.mem_flatten.mpr ⟨c,hc,hl⟩)
  exact (lookup_map false a used).symm

def language : Set (Option (CNF Signal)) :=
  {m | ∃ out,m = some out ∧ Shaped out ∧ ∃ a,out.eval (value a) = true}

theorem compile_exact (f : CNF Nat) (width : ∀ c ∈ f,c.length ≤ 3) :
    compile f ∈ language ↔ f.Satisfiable := by
  obtain ⟨m,done⟩ := compile_some f
  change project (make f) = some m at done
  have actual : (∃ a,m.eval (value a) = true) ↔ f.Satisfiable := by
    simp only [project_exact done,boundary_exists_iff f width]
  change (∃ out,project (make f) = some out ∧ Shaped out ∧ ∃ a,out.eval (value a) = true) ↔ f.Satisfiable
  constructor
  · rintro ⟨out,eq,_,a,eval⟩
    have same : m = out := Option.some.inj (done.symm.trans eq)
    subst out
    exact actual.mp ⟨a,eval⟩
  · intro sat
    exact ⟨m,done,output_shaped f done,actual.mpr sat⟩

def reduce (f : CNF Nat) : Option (CNF Signal) := compile (toThreeSAT f)

theorem reduce_shaped (f : CNF Nat) : ∃ m,reduce f = some m ∧ Shaped m := by
  obtain ⟨m,done⟩ := compile_some (toThreeSAT f)
  exact ⟨m,done,output_shaped (toThreeSAT f) done⟩

theorem reduce_exact (f : CNF Nat) : f ∈ SAT ↔ reduce f ∈ language := by
  have width : ∀ c ∈ toThreeSAT f,c.length ≤ 3 := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    simpa using CNF.length_le_three_of_mem_to3CNF hd
  rw [reduce,compile_exact _ width]
  exact (mem_ThreeSAT_toThreeSAT_iff f).symm.trans (and_iff_right width)

theorem reduction : PolyTimeReducible encCNF encOutput SAT language :=
  ⟨reduce,compile_poly.comp computableInPolyTime_toThreeSAT,reduce_exact⟩

theorem projected_npHard : NPHard encOutput language := CookLevin.SAT_npHard.trans reduction

theorem P_eq_NP_of_shaped_decider (solve : Option (CNF Signal) → Bool)
    (fast : ComputableInPolyTime solve encOutput encBool)
    (exactOnShape : ∀ m,Shaped m → (solve (some m) = true ↔ ∃ a,m.eval (value a) = true))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (mem_P.mpr
    ⟨solve ∘ reduce,fast.comp (compile_poly.comp computableInPolyTime_toThreeSAT),fun f => by
      obtain ⟨m,done,shape⟩ := reduce_shaped f
      rw [reduce_exact f,Function.comp_apply,done,exactOnShape m shape]
      change (∃ out,some m = some out ∧ Shaped out ∧ ∃ a,out.eval (value a) = true) ↔ _
      constructor
      · rintro ⟨out,eq,_,a,eval⟩
        cases eq
        exact ⟨a,eval⟩
      · intro yes
        exact ⟨m,rfl,shape,yes⟩⟩) enc

end CanonicalResidual.AffineSignalProjection.TriangleBarrier
