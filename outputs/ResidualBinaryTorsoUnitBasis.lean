import ResidualBinaryTorsoSeedOverlay

/-! Retain a propagated unit on its first learning round only if the binary
cofactor fails to explain it using the earlier round's units. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.UnitBasis

open Cslib.Logic.PL Cslib.Complexity
open PropagationRepair (opposite)

set_option maxHeartbeats 1800000

abbrev Input := Frame × CNF Nat
abbrev State := Clause Nat × Clause Nat

def keep (p : (CNF Nat × State) × Literal Nat) : Bool :=
  p.1.2.2.contains p.2 || !(p.1.2.1.contains p.2 || p.1.1.any (enables p.1.2.1 p.2))

def advance (p : Input × State) : State :=
  let known := step (p.1.1,p.2.1)
  (known,known.filter (fun l => keep ((p.1.2,p.2),l)))

def run (p : Input) : State :=
  (fun state => advance (p,state))^[p.1.2.length] ([],[])

theorem basis_sublist (p : Input × State) : (advance p).2.Sublist (advance p).1 :=
  List.filter_sublist

private theorem advance_known_sublist (p : Input × State) : (advance p).1.Sublist p.1.1.2 :=
  step_sublist (p.1.1,p.2.1)

private theorem retain_known (f : Frame) {k : Clause Nat} (inside : k ⊆ f.2) :
    k ⊆ step (f,k) := by
  intro l used
  exact List.mem_filter.mpr ⟨inside used,Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used))⟩

private theorem retain_basis {p : Input × State} (valid : p.2.1 ⊆ p.1.1.2) (sub : p.2.2 ⊆ p.2.1) :
    p.2.2 ⊆ (advance p).2 := by
  intro l used
  exact List.mem_filter.mpr ⟨retain_known p.1.1 valid (sub used),
    Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used))⟩

theorem first_round_rule (p : Input × State) (l : Literal Nat)
    (fresh : l ∉ p.2.1) (notBasis : l ∉ p.2.2) (learned : l ∈ (advance p).1) :
    l ∈ (advance p).2 ↔ p.1.2.any (enables p.2.1 l) = false := by
  have absent := Bool.eq_false_iff.mpr fun h => fresh (List.contains_iff_mem.mp h)
  have absentBasis := Bool.eq_false_iff.mpr fun h => notBasis (List.contains_iff_mem.mp h)
  change l ∈ (advance p).1.filter (fun l => keep ((p.1.2,p.2),l)) ↔ _
  simp only [List.mem_filter,keep,learned,absent,absentBasis,Bool.false_or,true_and,Bool.not_eq_true']

private theorem enabled_value {f : CNF Nat} {k : Clause Nat} {l : Literal Nat} {a : Nat → Bool}
    (base : f.eval a = true) (known : Holds k a) (used : f.any (enables k l) = true) :
    a l.1 = l.2 := by
  obtain ⟨r,hr,why⟩ := List.any_eq_true.mp used
  obtain ⟨q,hq,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp base r hr)
  have blocked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp why).2 q hq
  rw [Bool.or_eq_true] at blocked
  rcases blocked with same | no
  · rwa [← beq_iff_eq.mp same]
  · have falseValue := known _ (List.contains_iff_mem.mp no)
    change a q.1 = !q.2 at falseValue
    rw [yes] at falseValue
    cases h : q.2 <;> simp [h] at falseValue

private theorem advance_holds {p : Input × State} (valid : p.2.1 ⊆ p.1.1.2) (sub : p.2.2 ⊆ p.2.1)
    {a : Nat → Bool} (base : p.1.2.eval a = true) (final : Holds (advance p).2 a)
    (prior : Holds p.2.2 a → Holds p.2.1 a) :
    Holds (advance p).1 a := by
  have known := prior (fun l hl => final l (retain_basis valid sub hl))
  intro l used
  by_cases old : l ∈ p.2.1
  · exact known l old
  by_cases narrow : p.1.2.any (enables p.2.1 l) = true
  · exact enabled_value base known narrow
  · have new : l ∈ (advance p).2 :=
      (first_round_rule p l old (fun h => old (sub h)) used).mpr (Bool.eq_false_of_not_eq_true narrow)
    exact final l new

private theorem run_invariant (p : Input) (n : Nat) :
    let t := (fun state => advance (p,state))^[n] ([],[])
    t.1.Sublist p.1.2 ∧ t.2.Sublist t.1 ∧
      ∀ a : Nat → Bool,p.2.eval a = true → Holds t.2 a → Holds t.1 a := by
  induction n with
  | zero => exact ⟨List.nil_sublist _,List.Sublist.refl _,fun _ _ h => h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step_sublist _,basis_sublist _,fun a base final =>
      advance_holds ih.1.subset ih.2.1.subset base final (ih.2.2 a base)⟩

theorem run_known (p : Input) : (run p).1 = collect p.1 := by
  have h (n : Nat) : ((fun state => advance (p,state))^[n] ([],[])).1 =
      (fun k => step (p.1,k))^[n] [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change step (p.1,((fun state => advance (p,state))^[n] ([],[])).1) = _
      rw [ih]
  exact h p.1.2.length

theorem run_basis (p : Input) : (run p).2.Sublist (collect p.1) := by
  rw [← run_known]
  exact (run_invariant p p.1.2.length).2.1

theorem run_exact {p : Input} {a : Nat → Bool} (base : p.2.eval a = true) :
    Holds (run p).2 a ↔ Holds (collect p.1) a := by
  rw [← run_known p]
  exact ⟨(run_invariant p p.1.2.length).2.2 a base,
    fun yes l hl => yes l ((run_invariant p p.1.2.length).2.1.subset hl)⟩

def compress (f : CNF Nat) (s : SeedPair) : State :=
  run ((cofactor (f,s),vocabulary f),cofactor (binaryPart f,s))

def overlayWith (wide : CNF Nat) (s : SeedPair) (t : State) : CNF Nat :=
  units (pins s ++ t.2) ++ BinaryConflict.project (cofactor (wide,s),t.1)

def compact (f : CNF Nat) (s : SeedPair) : CNF Nat :=
  overlayWith (widePart f) s (compress f s)

private theorem fixed_binary {f : CNF Nat} {s : SeedPair} {a : Nat → Bool}
    (base : (binaryPart f).eval a = true) (fixed : Holds (pins s) a) :
    (cofactor (binaryPart f,s)).eval a = true := by
  have left : a s.1.1 = !s.1.2 := fixed (opposite s.1) (by simp [pins])
  have right : a s.2.1 = !s.2.2 := fixed (opposite s.2) (by simp [pins])
  rwa [cofactor,CNF.eval_restrict_of_eq right,CNF.eval_restrict_of_eq left]

theorem compact_exact (f : CNF Nat) (s : SeedPair) (a : Nat → Bool) :
    (binaryPart f ++ compact f s).eval a = (binaryPart f ++
      overlay f s (collect (cofactor (f,s),vocabulary f))).eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [compact,overlayWith,overlay,overlayFrom,CNF.eval_append,Bool.and_eq_true,units_exact,
    Holds,List.forall_mem_append,compress,run_known]
  refine and_congr_right fun base => and_congr_left fun _ => and_congr_right fun fixed => ?_
  exact run_exact (fixed_binary base fixed)

theorem compact_row_subset (f : CNF Nat) (s : SeedPair) :
    compact f s ⊆ overlay f s (collect (cofactor (f,s),vocabulary f)) := by
  intro row used
  rcases List.mem_append.mp used with unit | fragment
  · obtain ⟨l,known,rfl⟩ := List.mem_map.mp unit
    apply List.mem_append_left
    apply List.mem_map_of_mem
    rcases List.mem_append.mp known with given | saved
    · exact List.mem_append_left _ given
    · exact List.mem_append_right _ ((run_basis _).subset saved)
  · apply List.mem_append_right
    simpa only [compact,overlayWith,compress,run_known] using fragment

theorem boundary_subset (f : CNF Nat) (s : SeedPair) :
    Overlay.boundary (Overlay.cache (binaryPart f),compact f s) ⊆
    Overlay.boundary (Overlay.cache (binaryPart f),overlay f s (collect (cofactor (f,s),vocabulary f))) := by
  intro v found
  obtain ⟨owns,shared⟩ := (Overlay.boundary_mem ..).mp found
  obtain ⟨r,used,b,hb⟩ := CNF.mem_vars.mp owns
  exact (Overlay.boundary_mem ..).mpr ⟨CNF.mem_vars.mpr ⟨r,compact_row_subset f s used,b,hb⟩,shared⟩

theorem boundary_length (f : CNF Nat) (s : SeedPair) :
    (Overlay.boundary (Overlay.cache (binaryPart f),compact f s)).length ≤
    (Overlay.boundary (Overlay.cache (binaryPart f),overlay f s (collect (cofactor (f,s),vocabulary f)))).length :=
  (((CNF.nodup_distinctVars _).filter _).length_le_of_subset (boundary_subset f s))

theorem compact_width (f : CNF Nat) (s : SeedPair) : ∀ r ∈ compact f s,r.length ≤ 2 :=
  fun r used => overlay_width f s _ r (compact_row_subset f s used)

theorem solve_compact_exact (f : CNF Nat) (s : SeedPair) :
    Overlay.solve (Overlay.cache (binaryPart f),compact f s) =
    Overlay.solve (Overlay.cache (binaryPart f),overlay f s (collect (cofactor (f,s),vocabulary f))) := by
  apply Bool.eq_iff_iff.mpr
  rw [Overlay.solve_exact (binary_width f) (compact_width f s),
    Overlay.solve_exact (binary_width f) (overlay_width f s _)]
  constructor <;> rintro ⟨a,yes⟩
  · exact ⟨a,(compact_exact f s a).symm ▸ yes⟩
  · exact ⟨a,compact_exact f s a ▸ yes⟩

abbrev Prepared := CNF Nat × SeedOverlay.Prepared

def prepare (f : CNF Nat) : Prepared :=
  let base := binaryPart f
  (base,Overlay.cache base,widePart f,(f,vocabulary f))

def denied (p : Prepared × SeedPair) : Bool :=
  let ((base,data,wide,source),s) := p
  if s.1.1 == s.2.1 then (BinaryConflict.report (source,s)).2.2
  else if static data.1 s then true
  else
    let cof := cofactor (source.1,s)
    let t := run ((cof,source.2),cofactor (base,s))
    if conflict (cof,t.1) then true
    else !Overlay.solve (data,overlayWith wide s t)

theorem denied_eq (f : CNF Nat) (s : SeedPair) :
    denied (prepare f,s) = SeedOverlay.denied (SeedOverlay.prepare f,s) := by
  simp only [denied,prepare,SeedOverlay.denied,SeedOverlay.prepare,run_known]
  rw [show Overlay.solve (Overlay.cache (binaryPart f),
    overlayWith (widePart f) s (run ((cofactor (f,s),vocabulary f),cofactor (binaryPart f,s)))) = _
    from solve_compact_exact f s]
  rfl

def learned (f : CNF Nat) : CNF Nat :=
  let data := prepare f
  ((seeds f).filter fun s => denied (data,s)).map pairClause

theorem learned_exact (f : CNF Nat) : learned f = BinaryConflict.upgradedLearned f := by
  rw [← SeedOverlay.learned_exact]
  simp only [learned,SeedOverlay.learned,denied_eq]

abbrev close := BatchSaturation.stabilize learned

theorem close_exact (f : CNF Nat) : close f = BatchSaturation.close f := by
  change BatchSaturation.stabilize learned f = BatchSaturation.stabilize BinaryConflict.upgradedLearned f
  rw [funext learned_exact]

section Native

open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open BinaryFrameMonomials.SharedProjection (clauseCheck_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev F := encPair C R
private abbrev I := encPair F C
private abbrev T := encPair R R
private abbrev S := encPair L L
private abbrev K := encPair GuardImplicationTable.encOracle (encList N)

private theorem keep_poly : ComputableInPolyTime keep (encPair (encPair C T) L) B := by
  let E := encPair (encPair C T) L
  let scope := fst (encPair C T) L
  let lit := snd (encPair C T) L
  let param := fst E R
  have old := contains scope.snd'.fst' lit
  have basis := contains scope.snd'.snd' lit
  have enabled := anyWithInput
    (test := fun (p : (CNF Nat × State) × Literal Nat) r => enables p.1.2.1 p.2 r)
    scope.fst'
    (enables_poly.comp ((param.fst'.snd'.fst'.prod param.snd').prod (snd E R)))
  exact bool_or' basis (bool_not.comp (bool_or' old enabled))

theorem advance_poly : ComputableInPolyTime advance (encPair I T) T := by
  let P := encPair I T
  let frame := (fst I T).fst'
  let prior := snd I T
  let next := step_poly.comp (frame.prod prior.fst')
  let data := (fst I T).snd'.prod prior
  let V := encPair (encPair C T) R
  have filter := filterWithInput (test := fun (p : (CNF Nat × State) × Clause Nat) l => keep (p.1,l))
    (snd (encPair C T) R) (keep_poly.comp ((fst V L).fst'.prod (snd V L)))
  have pack := (snd (encPair C T) R).prod filter
  exact (pack.comp (data.prod next)).of_enc_eq (fun _ => rfl)

private theorem three_part_bound {x y n : Nat} (hx : x ≤ n) (hy : y ≤ n) :
    2*x + 1 + y ≤ 3*n + 1 := by omega

private theorem state_bits (p : Input) (t : State)
    (first : t.1.Sublist p.1.2) (second : t.2.Sublist t.1) :
    (T t).length ≤ 3 * (R p.1.2).length + 1 := by
  rw [T,length_encPair]
  exact three_part_bound (length_encList_sublist L first) (length_encList_sublist L (second.trans first))

attribute [local irreducible] advance ComputableInPolyTime encPair encList in
theorem run_poly : ComputableInPolyTime run I T := by
  let letters := (fst F C).snd'
  have volume : PolyBounded (fun p : Input => (I p).length)
      (fun p => 3 * (R p.1.2).length + 1) :=
    (((PolyBounded.const 3).mul letters.polyBounded_length).add (.const 1))
  have compute := (iterateWith_spec (step := fun p t => advance (p,t)) (id' (encIn := I))
    ((length_list L).comp letters) (const (([],[]) : State)) advance_poly
    (fun (p : Input) _ s => s.1.Sublist p.1.2 ∧ s.2.Sublist s.1)
    (fun p => ⟨List.nil_sublist _,List.Sublist.refl _⟩)
    (fun p _ t _ _ => ⟨advance_known_sublist (p,t),basis_sublist (p,t)⟩)
    (size := fun p => 3 * (R p.1.2).length + 1) volume
    (fun p _ t _ h => state_bits p t h.1 h.2)).1
  exact compute.of_enc_eq (fun _ => rfl)

theorem compress_poly : ComputableInPolyTime (fun p : CNF Nat × SeedPair => compress p.1 p.2)
    (encPair C S) T := by
  let source := fst C S
  let seed := snd C S
  have full := cofactor_poly.comp (source.prod seed)
  have names := board_poly.fst'.snd'.comp source
  have binary := cofactor_poly.comp ((binary_part_poly.comp source).prod seed)
  exact run_poly.comp ((full.prod names).prod binary)

private theorem pins_poly : ComputableInPolyTime pins S R := by
  have flip : ComputableInPolyTime (opposite (V := Nat)) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact cons' (flip.comp (fst L L)) (cons' (flip.comp (snd L L)) (const []))

theorem overlay_with_poly :
    ComputableInPolyTime (fun p : CNF Nat × SeedPair × State => overlayWith p.1 p.2.1 p.2.2)
      (encPair C (encPair S T)) C := by
  let args := snd C (encPair S T)
  have facts := listAppend' (pins_poly.comp args.fst') args.snd'.snd'
  have one : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := cons' id' (const [])
  have body := cofactor_poly.comp ((fst C (encPair S T)).prod args.fst')
  exact listAppend' ((map one).comp facts) (BinaryConflict.project_poly.comp (body.prod args.snd'.fst'))

attribute [local irreducible] compress overlayWith ComputableInPolyTime encPair encList in
theorem compact_poly : ComputableInPolyTime (fun p : CNF Nat × SeedPair => compact p.1 p.2)
    (encPair C S) C := by
  let data := encPair C (encPair S T)
  have pack : ComputableInPolyTime (fun p : CNF Nat × SeedPair => (widePart p.1,p.2,compress p.1 p.2))
      (encPair C S) data :=
    (wide_part_poly.comp (fst C S)).prod ((snd C S).prod compress_poly)
  exact overlay_with_poly.comp pack

def check (p : CNF Nat × SeedPair) : Bool :=
  Overlay.solve (Overlay.cache (binaryPart p.1),compact p.1 p.2)

theorem check_poly : ComputableInPolyTime check (encPair C S) B :=
  Overlay.solve_poly.comp (((Overlay.cache_poly.comp binary_part_poly).comp (fst C S)).prod compact_poly)

private abbrev Q := GuardImplicationTable.encOracle
private abbrev D := encPair K (encPair C F)
private abbrev P := encPair C D
private abbrev E := encPair P S

theorem prepare_poly : ComputableInPolyTime prepare C P := by
  let base := fst C (encPair C F)
  have stage := binary_part_poly.prod (wide_part_poly.prod board_poly.fst')
  exact (base.prod ((Overlay.cache_poly.comp base).prod (snd C (encPair C F)))).comp stage

private theorem clause_poly : ComputableInPolyTime pairClause S R :=
  cons' (fst L L) (cons' (snd L L) (const []))

private theorem static_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Oracle × SeedPair => static p.1 p.2) (encPair Q S) B := by
  let s := snd Q S
  exact bool_and' (bool_not.comp (beq s.fst'.fst' s.snd'.fst'))
    (clauseCheck_poly.comp ((fst Q S).prod (clause_poly.comp s)))

attribute [local irreducible] BinaryConflict.report static Overlay.solve run overlayWith in
theorem denied_poly : ComputableInPolyTime denied E B := by
  let seed := snd P S
  let prep := fst P S
  let frame := prep.snd'.snd'.snd'
  let cache := prep.snd'.fst'
  let wide := prep.snd'.snd'.fst'
  let repeated := beq seed.fst'.fst' seed.snd'.fst'
  have fallback := (BinaryConflict.report_poly.comp (frame.prod seed)).snd'.snd'
  have early := static_poly.comp (cache.fst'.prod seed)
  have focus := cofactor_poly.comp (frame.fst'.prod seed)
  have bin := cofactor_poly.comp (prep.fst'.prod seed)
  let cores := encPair C C
  let restricted := snd E cores
  have steps := run_poly.comp ((restricted.fst'.prod (frame.snd'.comp (fst E cores))).prod restricted.snd')
  have phaseBits := ((fst E cores).prod (restricted.fst'.prod steps)).comp (id'.prod (focus.prod bin))
  let phase := encPair C T
  let prior := fst E phase
  let cert := snd E phase
  have direct := conflict_poly.comp (cert.fst'.prod cert.snd'.fst')
  have overlay := overlay_with_poly.comp ((wide.comp prior).prod ((seed.comp prior).prod cert.snd'))
  have test := bool_not.comp (Overlay.solve_poly.comp ((cache.comp prior).prod overlay))
  have dynamic := (direct.ite (const true) test).comp phaseBits
  exact (repeated.ite fallback (early.ite (const true) dynamic)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] prepare denied seeds pairClause in
theorem learned_poly : ComputableInPolyTime learned C C := by
  let plan := encPair C P
  have select := filterWithInput (test := fun (p : CNF Nat × Prepared) s => denied (p.2,s))
    (seeds_poly.comp (fst C P)) (denied_poly.comp ((fst plan S).snd'.prod (snd plan S)))
  exact ((map clause_poly).comp (select.comp (id'.prod prepare_poly))).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close C C :=
  BatchSaturation.stabilize_poly learned ((funext learned_exact).symm ▸ BatchSaturation.projectedCorrect) learned_poly

end Native

private def chain (n : Nat) : CNF Nat :=
  (List.range n).map fun v => [(v+2,false),(v+3,true)]

theorem chain_forces_units (n : Nat) (a : Nat → Bool) (base : (chain n).eval a = true)
    (first : a 2 = true) : ∀ i ≤ n,a (i+2) = true := by
  intro i
  induction i with
  | zero => exact fun _ => first
  | succ i ih =>
    intro bounded
    have row : [(i+2,false),(i+3,true)] ∈ chain n :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
    have prev := ih (by omega)
    obtain ⟨l,on,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp base _ row)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at on
    rcases on with rfl | rfl
    · exact Bool.noConfusion (prev.symm.trans yes)
    · exact yes

private def starter (v : Nat) : Clause Nat := [(0,true),(1,true),(v,true)]

private def exampleFormula (allStarters : Bool) : CNF Nat :=
  chain 8 ++ if allStarters then (List.range 9).map (fun i => starter (i+2)) else [starter 2]

private def testSeed : SeedPair := ((0,true),(1,true))

theorem same_chain_different_first_round :
    let f := exampleFormula false
    let g := exampleFormula true
    let c := Overlay.cache (binaryPart f)
    let ks (h : CNF Nat) := collect (cofactor (h,testSeed),vocabulary h)
    binaryPart f = binaryPart g ∧ (ks f).length = 9 ∧ (ks g).length = 9 ∧
    (compress f testSeed).2 = [(2,true)] ∧ (compress g testSeed).2.length = 9 ∧
    (Overlay.boundary (c,overlay f testSeed (ks f))).length = 9 ∧
    Overlay.boundary (c,compact f testSeed) = [2] ∧
    (Overlay.boundary (c,compact g testSeed)).length = 9 ∧
    (binaryPart f ++ compact f testSeed).eval (fun v => decide (2 ≤ v)) = true ∧
    (binaryPart g ++ compact g testSeed).eval (fun v => decide (2 ≤ v)) = true := by decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.UnitBasis
