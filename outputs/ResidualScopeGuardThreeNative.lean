import ResidualScopeGuardThreeShape

/-! The full bounded-component encoding has a deterministic binary bit-time bound. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardThreeBlock

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query)

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev I := encPair R U
private abbrev NS := encList N

abbrev encQuery := encPair C NS

theorem visible_poly : ComputableInPolyTime visible N N := binary_mul' (const 2) id'

private theorem lo_poly : ComputableInPolyTime lo U N :=
  binary_add' (binary_mul' (const 4) unary_to_binary) (const 1)

private theorem hi_poly : ComputableInPolyTime hi U N :=
  binary_add' (binary_mul' (const 4) unary_to_binary) (const 3)

private theorem liftLit_poly : ComputableInPolyTime liftLit L L :=
  (visible_poly.comp (fst N B)).prod (snd N B)

set_option maxHeartbeats 1200000 in
theorem block_poly : ComputableInPolyTime block I C := by
  let row := fst R U
  let index := snd R U
  have read (i : Nat) := liftLit_poly.comp (listGetDWithInput row (const (encOut := U) i) (0,false))
  let lowPos := (lo_poly.comp index).prod (const (encOut := B) true)
  let lowNeg := (lo_poly.comp index).prod (const (encOut := B) false)
  let highPos := (hi_poly.comp index).prod (const (encOut := B) true)
  let highNeg := (hi_poly.comp index).prod (const (encOut := B) false)
  let zero := const (encIn := I) (encOut := R) []
  let x := cons' (read 0) (cons' lowPos zero)
  let y := cons' (read 1) (cons' lowNeg (cons' highPos zero))
  let z := cons' (read 2) (cons' highNeg zero)
  have full : ComputableInPolyTime (fun p : Clause Nat × Nat =>
      triple p.2 (p.1.getD 0 (0,false)) (p.1.getD 1 (0,false)) (p.1.getD 2 (0,false))) I C :=
    cons' x (cons' y (cons' z (const (encOut := C) [])))
  have single : ComputableInPolyTime (fun p : Clause Nat × Nat => [p.1.map liftLit]) I C :=
    cons' ((map liftLit_poly).comp row) (const (encOut := C) [])
  have size := decide_eq' ((length_list L).comp row) (const (encOut := U) 3)
  apply (size.ite full single).of_enc_eq
  intro p
  apply congrArg (fun rs : CNF Nat => C rs)
  by_cases three : p.1.length = 3 <;> simp [block,three]

theorem encode_poly : ComputableInPolyTime encode C C := by
  have machine := flatMapWithInput (f := fun (_ : CNF Nat) p => block p)
    (zipIdx R) (block_poly.comp (snd C I))
  exact machine.of_enc_eq (fun f => by rw [encode,pieces,List.flatMap_def]; rfl)

theorem scope_poly : ComputableInPolyTime scope C NS :=
  (map visible_poly).comp (CNF.computableInPolyTime_distinctVars N)

theorem query_poly : ComputableInPolyTime query C encQuery := encode_poly.prod scope_poly

def clean (f : CNF Nat) : CNF Nat := f.map List.dedup

theorem clean_eval (f : CNF Nat) (a : Nat → Bool) : (clean f).eval a = f.eval a := by
  have sub (r : Clause Nat) : Clause.eval a r.dedup = r.eval a := by
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff,List.mem_dedup]
  apply Bool.eq_iff_iff.mpr
  calc
    (clean f).eval a = true ↔ ∀ r ∈ f, Clause.eval a r.dedup = true :=
      CNF.eval_map_eq_true_iff a f List.dedup
    _ ↔ f.eval a = true := by rw [CNF.eval_eq_true_iff]; simp only [sub]

theorem clean_poly : ComputableInPolyTime clean C C := map (AutarkyProfile.dedup_poly L)

def Language : Set Query := {q | Shape q ∧ AllShared q ∧ q.1.Satisfiable}

def reduce (f : CNF Nat) : Query := query (clean (toThreeSAT f))

private theorem source_width (f : CNF Nat) : WidthThree (toThreeSAT f) := by
  intro c used
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp used
  simpa using CNF.length_le_three_of_mem_to3CNF seen

theorem reduced_shape (f : CNF Nat) : Shape (reduce f) := by
  apply query_shape
  intro c used
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp used
  exact (List.dedup_sublist r).length_le.trans (source_width f r seen)

theorem reduced_shared (f : CNF Nat) : AllShared (reduce f) := by
  apply query_all_shared
  intro c used
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp used
  exact List.nodup_dedup _

theorem reduce_poly : ComputableInPolyTime reduce C encQuery :=
  query_poly.comp (clean_poly.comp computableInPolyTime_toThreeSAT)

theorem reduce_satisfiable (f : CNF Nat) : (reduce f).1.Satisfiable ↔ f ∈ SAT := by
  change (encode (clean (toThreeSAT f))).Satisfiable ↔ f ∈ SAT
  rw [encode_sat]
  simp only [CNF.Satisfiable,clean_eval]
  constructor
  · exact fun model => (mem_ThreeSAT_toThreeSAT_iff f).mp ⟨source_width f,model⟩
  · exact fun yes => ((mem_ThreeSAT_toThreeSAT_iff f).mpr yes).2

theorem reduce_exact (f : CNF Nat) : reduce f ∈ Language ↔ f ∈ SAT := by
  change (Shape (reduce f) ∧ AllShared (reduce f) ∧ (reduce f).1.Satisfiable) ↔ f ∈ SAT
  rw [and_iff_right (reduced_shape f),and_iff_right (reduced_shared f),reduce_satisfiable]

theorem language_npHard : NPHard encQuery Language :=
  CookLevin.SAT_npHard.trans ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩

theorem P_eq_NP_if_small_component_decider (solve : Query → Bool)
    (time : ComputableInPolyTime solve encQuery B)
    (correct : ∀ q, Shape q → AllShared q → (solve q = true ↔ q.1.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  have sat : SAT ∈ P encCNF := by
    refine mem_P.mpr ⟨fun f => solve (reduce f),time.comp reduce_poly,fun f => ?_⟩
    exact ((correct _ (reduced_shape f) (reduced_shared f)).trans (reduce_satisfiable f)).symm
  exact CookLevin.SAT_npComplete.P_eq_NP_of_mem_P sat enc

theorem genuine_three_declines :
    GuardPrivate.run (query [[(0,true),(1,true),(2,true)]]) = none := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardThreeBlock
