import ResidualColourPaletteBoundaryBinaryRecognition

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.BinaryRelaxation

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open BoundaryStates (MajorityClosed majority)
open AnchorRigidity (ExactBinaryProjection phaseBits phase_twice swapped swapped_triangle same_base_fence compile_output)
open GuardedCoreProjection (Projects)
open CompactGeometry (compact_triangle outer_free_live_literal)
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)
open PalettePaths (AdjacencyImage)
open SAT (paletteVertex literalVertex)
open TerminalPadding.PairBank.Choice

set_option maxRecDepth 6500
set_option maxHeartbeats 950000

private def fixedWhenOff (v : Nat) : Clause Nat := [(0,true),(v,false)]

private def lockedNames (f : CNF Nat) : List Nat := (BinaryRecognition.source f).vars ++ [0,1,2,3]

def lockedInput (f : CNF Nat) : CNF Nat := BinaryRecognition.source f ++ (lockedNames f).map fixedWhenOff

theorem locked_input_eval (f : CNF Nat) (a : Nat → Bool) :
    (lockedInput f).eval a = true ↔ (BinaryRecognition.source f).eval a = true ∧
      ∀ v ∈ lockedNames f,a 0 = true ∨ a v = false := by
  simp [lockedInput,CNF.eval_append,CNF.eval_eq_true_iff,fixedWhenOff,Clause.eval_cons,Literal.eval,
    Bool.and_eq_true,Bool.or_eq_true]

theorem locked_input_width (f : CNF Nat) : ∀ c ∈ lockedInput f,c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with old | added
  · exact BinaryRecognition.source_width f c old
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp added
    simp [fixedWhenOff]

theorem locked_input_zero (f : CNF Nat) : (lockedInput f).eval (fun _ => false) = true :=
  (locked_input_eval f _).mpr ⟨BinaryRecognition.source_model f,fun _ _ => .inr rfl⟩

theorem locked_input_active_iff (f : CNF Nat) :
    (∃ a,(lockedInput f).eval a = true ∧ a 0 = true) ↔ f.Satisfiable := by
  have native := (SemanticBinary.native_active_iff (toThreeSAT f)).trans
    ((mem_ThreeSAT_toThreeSAT_iff f).trans mem_SAT)
  constructor
  · rintro ⟨a,yes,on⟩
    exact native.mp ⟨a,((locked_input_eval f a).mp yes).1,on⟩
  · intro sat
    obtain ⟨a,good,on⟩ := native.mpr sat
    exact ⟨a,(locked_input_eval f a).mpr ⟨good,fun _ _ => .inl on⟩,on⟩

theorem locked_monitor_sound {f : CNF Nat} {a : Nat → Bool} (model : (lockedInput f).eval a = true) :
    a 0 = (a 1 || a 2) := by
  obtain ⟨source, locks⟩ := (locked_input_eval f a).mp model
  have active := SemanticBinary.native_monitor_sound source
  cases phase : a 0 with
  | false =>
    have off (v : Nat) (hv : v ∈ ([0,1,2,3] : List Nat)) : a v = false :=
      (locks v (List.mem_append_right _ hv)).resolve_left (by simp [phase])
    simp [off 1 (by decide), off 2 (by decide)]
  | true => simpa [phase,Bool.or_eq_true] using active

theorem locked_monitor_model {f : CNF Nat} (sat : f.Satisfiable) (u v : Bool) :
    ∃ a,(lockedInput f).eval a = true ∧ a 0 = (u || v) ∧ a 1 = u ∧ a 2 = v := by
  cases h : u || v with
  | false =>
    obtain ⟨rfl,rfl⟩ := Bool.or_eq_false_iff.mp h
    exact ⟨fun _ => false,locked_input_zero f,rfl,rfl,rfl⟩
  | true =>
    have satThree := (mem_ThreeSAT_toThreeSAT_iff f).mpr (mem_SAT.mpr sat)
    obtain ⟨a, source, on, left, right⟩ := SemanticBinary.native_monitor_active satThree (Bool.or_eq_true_iff.mp h)
    exact ⟨a,(locked_input_eval f a).mpr ⟨source,fun _ _ => .inl on⟩,on,left,right⟩

theorem locked_monitor_family {f : CNF Nat} (sat : f.Satisfiable) :
    ∃ a : Bool → Bool → Nat → Bool,
      (∀ u v,(u || v) = true → (lockedInput f).eval (a u v) = true) ∧
      (∀ u v,a u v 0 = true ∧ a u v 1 = u ∧ a u v 2 = v) ∧
      (∀ u v w z x,x ≠ 1 → x ≠ 2 → a u v x = a w z x) := by
  have normalized := (mem_ThreeSAT_toThreeSAT_iff f).mpr (mem_SAT.mpr sat)
  obtain ⟨a,models,flags,stable⟩ := SemanticBinary.native_monitor_family normalized
  exact ⟨a,fun u v on => (locked_input_eval f _).mpr
    ⟨models u v on,fun _ _ => .inl (flags u v).1⟩,flags,stable⟩

private theorem pad_vars_locked {f : CNF Nat} {x : Nat} (hx : x ∈ (AnchorRigidity.pad (lockedInput f)).vars) :
    x ∈ lockedNames f := by
  rcases AnchorRigidity.pad_vars hx with live | byPadding
  · rw [lockedInput,CNF.vars_append] at live
    rcases List.mem_append.mp live with source | covered
    · exact List.mem_append_left _ source
    · obtain ⟨c,hc,b,hit⟩ := CNF.mem_vars.mp covered
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
      have eq : x = 0 ∨ x = v := by
        simp only [fixedWhenOff,List.mem_pair,Prod.mk.injEq] at hit
        exact hit.imp And.left And.left
      exact eq.elim (fun h => h.symm ▸ List.mem_append_right _ List.mem_cons_self) (fun h => h.symm ▸ hv)
  · exact List.mem_append_right _ byPadding

theorem unsat_fixes_source {f : CNF Nat} (unsat : ¬ f.Satisfiable) {a : Nat → Bool}
    (yes : (lockedInput f).eval a = true) {v : Nat} (live : v ∈ (AnchorRigidity.pad (lockedInput f)).vars) :
    a v = false := by
  have off : a 0 ≠ true := fun on => unsat ((locked_input_active_iff f).mp ⟨a,yes,on⟩)
  exact ((locked_input_eval f a).mp yes).2 v (pad_vars_locked live) |>.resolve_left off

theorem locked_input_poly : ComputableInPolyTime lockedInput encCNF encCNF := by
  let L := encPair encNat encBool
  let R := encList L
  let N := encList encNat
  have names : ComputableInPolyTime (CNF.vars (V := Nat)) encCNF N := by
    unfold encCNF
    fun_prop
  have namesCost : ComputableInPolyTime lockedNames encCNF N :=
    listAppend' (names.comp BinaryRecognition.source_poly) (const [0,1,2,3])
  have pin : ComputableInPolyTime fixedWhenOff encNat R :=
    cons' (const (0,true)) (cons' (id'.prod (const false)) (const []))
  exact listAppend' BinaryRecognition.source_poly ((ComputableInPolyTime.map pin).comp namesCost)

theorem unpinned_swap {p : Input} (x : Nat) :
    pinned (swapped p) x = none ↔ pinned p x = none := by
  have all : ∀ a b c l r : Bool,
      (if b then some (0 : Nat) else if a then some 1 else if c then some 2 else
        if r then some 1 else if l then some 0 else none) = none ↔
      (if a then some (0 : Nat) else if b then some 1 else if c then some 2 else
        if l then some 1 else if r then some 0 else none) = none := by decide +kernel
  exact all (x == p.2.1) (x == p.2.2.1) (x == base p)
    (adjacent p.1 x p.2.1) (adjacent p.1 x p.2.2.1)

attribute [local irreducible] compactAttack in
theorem actual_support {f s : CNF Nat} {h : Graph} {t : PalettePaths.Trio} {code : Nat → Nat} {flip : Bool}
    (img : AdjacencyImage (compactInput f).1 h code) (compiledHit : compile 8 3 (h,t) = some s)
    (order : t = (if flip then (code (paletteVertex 1),code (paletteVertex 0),code (paletteVertex 2))
      else (code (paletteVertex 0),code (paletteVertex 1),code (paletteVertex 2)))) {x : Nat} (hx : x ∈ s.vars) :
    ∃ l : Literal Nat,l.1 ∈ f.vars ∧ x = code (literalVertex f l) := by
  let p := compactInput f
  let q := if flip then swapped p else p
  have qGraph : q.1 = p.1 := by cases flip <;> rfl
  have qImg : AdjacencyImage q.1 h code := by rwa [qGraph]
  have baseTri : Triangle p := compact_triangle f
  have triangle : Triangle q := by
    cases flip
    · exact baseTri
    · exact swapped_triangle baseTri
  have movedEq : moved q h code = (h,t) := by
    have same := congrArg (fun u : PalettePaths.Trio => (h,u)) order.symm
    cases flip <;> exact same
  have found : x ∈ free (moved q h code) (outer (moved q h code)) := by
    rw [movedEq]
    rw [compile_output compiledHit] at hx
    exact compiled_vars_free_outer hx
  obtain ⟨v,hv,eq⟩ := (outer_image qImg triangle x).mp (mem_free.mp found).1
  have pin : pinned q v = none :=
    (pin_image qImg triangle (mem_outer.mp hv).1).symm.trans (by simpa only [← eq] using (mem_free.mp found).2)
  have outerQ : outer q = outer p := by
    have fenceEq : fence q = fence p := by
      cases flip
      · rfl
      · exact same_base_fence triangle baseTri rfl
    simp only [outer,qGraph,fenceEq]
  have pinP : pinned p v = none := by
    cases flip
    · exact pin
    · exact (unpinned_swap v).mp pin
  obtain ⟨l,live,eqV⟩ := outer_free_live_literal (outerQ ▸ hv) pinP
  exact ⟨l,live,eq.trans (congrArg code eqV)⟩

private theorem phase_congr (flip : Bool) {a b : Nat → Bool} {x : Nat} (same : a x = b x) :
    phaseBits flip a x = phaseBits flip b x := by
  cases flip
  · exact same
  · exact congrArg Bool.not same

private theorem phase_at_inj (flip : Bool) {a b : Nat → Bool} {x : Nat}
    (same : phaseBits flip a x = phaseBits flip b x) : a x = b x := by
  have next := phase_congr flip same
  rwa [phase_twice,phase_twice] at next

private def decoded (f : CNF Nat) (code : Nat → Nat) (flip : Bool) (a : Nat → Bool) : Nat → Bool :=
  RailSemantics.sourceAssignment (AnchorRigidity.pad f) (phaseBits flip a ∘ code)

private def ReadsSource (f s : CNF Nat) (code : Nat → Nat) (flip : Bool) : Prop :=
  ∀ a,s.eval a = true ↔
    RailSemantics.railConsistent (AnchorRigidity.pad f) (phaseBits flip a ∘ code) ∧ f.eval (decoded f code flip a) = true

private theorem bit_at_literal {f : CNF Nat} {a : Nat → Bool} (frame : RailSemantics.railConsistent f a)
    {l : Literal Nat} (present : l.1 ∈ f.vars) :
    a (literalVertex f l) = (RailSemantics.sourceAssignment f a l.1 != l.2) := by
  obtain ⟨v,b⟩ := l
  have opposite := frame v present
  cases h0 : a (literalVertex f (v,true)) <;>
    cases h1 : a (literalVertex f (v,false)) <;>
    cases b <;> simp_all [RailSemantics.sourceAssignment]

private theorem lifted_model {f s : CNF Nat} {code : Nat → Nat} {flip : Bool} (inj : Function.Injective code)
    (reads : ReadsSource f s code flip) {v : Nat → Bool} (model : f.eval v = true) :
    ∃ a,s.eval a = true ∧ ∀ x ∈ (AnchorRigidity.pad f).vars,decoded f code flip a x = v x := by
  classical
  let source := AnchorRigidity.pad f
  let lifted := RailSemantics.liftSource source v
  let a := phaseBits flip (lifted ∘ Function.invFun code)
  have readsLift : phaseBits flip a ∘ code = lifted := by
    change phaseBits flip (phaseBits flip _) ∘ code = lifted
    rw [phase_twice]
    exact funext fun x => congrArg lifted (Function.leftInverse_invFun inj x)
  have agrees (x : Nat) (hx : x ∈ source.vars) : decoded f code flip a x = v x := by
    rw [decoded,readsLift]
    exact RailSemantics.lift_recovers v hx
  have sourceModel : source.eval (decoded f code flip a) = true :=
    (CNF.eval_congr agrees).trans ((AnchorRigidity.pad_eval f v).trans model)
  have frame : RailSemantics.railConsistent source (phaseBits flip a ∘ code) :=
    readsLift.symm ▸ RailSemantics.lift_consistent source v
  exact ⟨a,(reads a).mpr ⟨frame,(AnchorRigidity.pad_eval f _).symm.trans sourceModel⟩,agrees⟩

private def toggle (a : Nat → Bool) (x y : Nat) : Bool := if y = x then !a y else a y

private theorem phase_toggle_here (flip : Bool) (a : Nat → Bool) (x : Nat) :
    phaseBits flip (toggle a x) x = !(phaseBits flip a x) := by
  cases flip
  · change toggle a x x = !a x
    simp [toggle]
  · change (!toggle a x x) = !(!a x)
    simp [toggle]

private theorem positive_rail_seen {f s : CNF Nat} {code : Nat → Nat} {flip : Bool}
    (inj : Function.Injective code) (reads : ReadsSource f s code flip)
    {v : Nat} (live : v ∈ (AnchorRigidity.pad f).vars) {a : Nat → Bool} (model : s.eval a = true) :
    code (literalVertex (AnchorRigidity.pad f) (v,true)) ∈ s.vars := by
  let p := literalVertex (AnchorRigidity.pad f) (v,true)
  let n := literalVertex (AnchorRigidity.pad f) (v,false)
  have separate : code n ≠ code p := by
    intro eq
    have bad := inj eq
    simp [n,p,literalVertex,Nat.pair_eq_pair] at bad
  by_contra missing
  let b := toggle a (code p)
  have bModel : s.eval b = true := (CNF.eval_congr fun x hx =>
    by simp [b,toggle,show x ≠ code p from fun eq => missing (eq ▸ hx)]).trans model
  have before := (reads a).mp model |>.1 v live
  have after := (reads b).mp bModel |>.1 v live
  change phaseBits flip a (code p) ≠ phaseBits flip a (code n) at before
  change phaseBits flip b (code p) ≠ phaseBits flip b (code n) at after
  have changed : phaseBits flip b (code p) = !(phaseBits flip a (code p)) :=
    phase_toggle_here flip a (code p)
  have unchanged : phaseBits flip b (code n) = phaseBits flip a (code n) :=
    phase_congr flip (by simp [b,toggle,separate])
  rw [changed,unchanged] at after
  cases phaseBits flip a (code p) <;> cases phaseBits flip a (code n) <;> simp_all

def summaryOf (f : CNF Nat) : CNF Nat := (observedSummary (AnchorRigidity.pad (lockedInput f))).getD [[]]

theorem observed_result (f : CNF Nat) :
    observedSummary (AnchorRigidity.pad (lockedInput f)) = some (summaryOf f) := by
  obtain ⟨s,hit⟩ := AnchorRigidity.padded_observation_total (locked_input_width f)
  simp [summaryOf,hit]

attribute [local irreducible] ComputableInPolyTime encOption observedSummary AnchorRigidity.pad lockedInput in
theorem summary_poly : ComputableInPolyTime summaryOf encCNF encCNF :=
  optionGetDWithInput (AnchorRigidity.padded_observation_poly.comp locked_input_poly) (const (encOut := encCNF) [[]])

def UniqueOnSupport (f : CNF Nat) : Prop :=
  ∀ a b,f.eval a = true → f.eval b = true → GuardedCoreProjection.Agree f.vars a b

def TwoValues (f : CNF Nat) (names : List Nat) : Prop :=
  ∃ x ∈ names,(∃ a : Nat → Bool,f.eval a = true ∧ a x = false) ∧ (∃ b : Nat → Bool,f.eval b = true ∧ b x = true)

private theorem read_summary (f : CNF Nat) :
    ∃ code flip,Function.Injective code ∧ ReadsSource (lockedInput f) (summaryOf f) code flip ∧
      ∀ x ∈ (summaryOf f).vars,∃ l : Literal Nat,l.1 ∈ (AnchorRigidity.pad (lockedInput f)).vars ∧
        x = code (literalVertex (AnchorRigidity.pad (lockedInput f)) l) := by
  obtain ⟨h,code,t,flip,_,img,hit,order,meaning⟩ :=
    AnchorRigidity.actual_padded_palette_semantics (locked_input_width f) (observed_result f)
  exact ⟨code,flip,img.injective,meaning,fun _ hx => actual_support img hit order hx⟩

theorem summary_model (f : CNF Nat) : (summaryOf f).Satisfiable := by
  obtain ⟨code,flip,inj,meaning,_⟩ := read_summary f
  obtain ⟨a,yes,_⟩ := lifted_model inj meaning (locked_input_zero f)
  exact ⟨a,yes⟩

theorem unsat_summary_unique {f : CNF Nat} (no : ¬ f.Satisfiable) : UniqueOnSupport (summaryOf f) := by
  obtain ⟨code,flip,_,meaning,scope⟩ := read_summary f
  intro a b ha hb x hx
  obtain ⟨l,hl,rfl⟩ := scope x hx
  obtain ⟨fa,sa⟩ := (meaning a).mp ha
  obtain ⟨fb,sb⟩ := (meaning b).mp hb
  have za := unsat_fixes_source no sa hl
  have zb := unsat_fixes_source no sb hl
  have ra := bit_at_literal fa hl
  have rb := bit_at_literal fb hl
  change RailSemantics.sourceAssignment _ (phaseBits flip a ∘ code) l.1 = false at za
  change RailSemantics.sourceAssignment _ (phaseBits flip b ∘ code) l.1 = false at zb
  rw [za] at ra
  rw [zb] at rb
  exact phase_at_inj flip (ra.trans rb.symm)

theorem sat_summary_two_values {f : CNF Nat} (sat : f.Satisfiable) :
    TwoValues (summaryOf f) (summaryOf f).vars := by
  obtain ⟨code,flip,inj,meaning,_⟩ := read_summary f
  obtain ⟨model,yes,active⟩ := (locked_input_active_iff f).mpr sat
  obtain ⟨a,ha,agreeA⟩ := lifted_model inj meaning yes
  obtain ⟨b,hb,agreeB⟩ := lifted_model inj meaning (locked_input_zero f)
  have guard := AnchorRigidity.pad_guard_live (lockedInput f)
  let x := code (literalVertex (AnchorRigidity.pad (lockedInput f)) (0,true))
  have seen : x ∈ (summaryOf f).vars := positive_rail_seen inj meaning guard ha
  have left : decoded (lockedInput f) code flip a 0 = true := (agreeA 0 guard).trans active
  have right := agreeB 0 guard
  change (!phaseBits flip a x) = true at left
  change (!phaseBits flip b x) = false at right
  cases flip
  · have la : a x = false := by simpa [phaseBits] using left
    have lb : b x = true := by simpa [phaseBits] using right
    exact ⟨x,seen,⟨a,ha,la⟩,⟨b,hb,lb⟩⟩
  · have la : a x = true := by
      change (!(!a x)) = true at left
      simpa using left
    have lb : b x = false := by
      change (!(!b x)) = false at right
      simpa using right
    exact ⟨x,seen,⟨b,hb,lb⟩,⟨a,ha,la⟩⟩

theorem two_values_iff (f : CNF Nat) : TwoValues (summaryOf f) (summaryOf f).vars ↔ f.Satisfiable := by
  constructor
  · rintro ⟨x,hx,⟨a,ha,fa⟩,⟨b,hb,tb⟩⟩
    by_contra no
    exact Bool.false_ne_true (fa.symm.trans ((unsat_summary_unique no a b ha hb x hx).trans tb))
  · exact sat_summary_two_values

private theorem unique_majority {f : CNF Nat} (unique : UniqueOnSupport f) :
    MajorityClosed (fun a => f.eval a = true) := by
  intro a b c ha hb hc
  have agree (x : Nat) (hx : x ∈ f.vars) : majority (a x) (b x) (c x) = a x := by
    rw [unique b a hb ha x hx,unique c a hc ha x hx]
    cases a x <;> rfl
  exact (CNF.eval_congr agree).trans ha

theorem exact_on_unsat {f : CNF Nat} (no : ¬ f.Satisfiable) : ExactBinaryProjection (summaryOf f) :=
  (RailSemantics.binary_projection_iff_majority _).mpr (unique_majority (unsat_summary_unique no))

def testPin (f : CNF Nat) (x : Nat) (b : Bool) : Bool := TwoSAT.solve ([(x,b)] :: f)

theorem test_pin_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) (x : Nat) (b : Bool) :
    testPin f x b = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a x = b := by
  have thin : ∀ c ∈ [(x,b)] :: f,c.length ≤ 2 := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | old
    · simp
    · exact width c old
  rw [testPin,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right thin]
  simp [CNF.Satisfiable,CNF.eval_cons,Clause.eval_cons,Literal.eval,and_comm]

def varies (p : CNF Nat × List Nat) : Bool :=
  p.2.any fun x => testPin p.1 x false && testPin p.1 x true

theorem varies_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) (names : List Nat) :
    varies (f,names) = true ↔ TwoValues f names := by
  simp [varies,TwoValues,List.any_eq_true,Bool.and_eq_true,test_pin_exact width]

private theorem test_pin_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => testPin p.1 p.2 b) (encPair encCNF encNat) encBool := by
  let L := encPair encNat encBool
  let R := encList L
  have lit : ComputableInPolyTime (fun p : CNF Nat × Nat => (p.2,b)) (encPair encCNF encNat) L :=
    (snd encCNF encNat).prod (const b)
  have row : ComputableInPolyTime (fun p : CNF Nat × Nat => [(p.2,b)]) (encPair encCNF encNat) R :=
    cons' lit (const [])
  exact TwoSAT.computableInPolyTime_solve.comp (cons' row (fst encCNF encNat))

attribute [local irreducible] ComputableInPolyTime encPair encList testPin in
theorem varies_poly : ComputableInPolyTime varies (encPair encCNF (encList encNat)) encBool := by
  let V := encList encNat
  let Q := encPair encCNF V
  let input := (fst Q encNat).fst'.prod (snd Q encNat)
  have probe (flag : Bool) :
      ComputableInPolyTime (fun p : (CNF Nat × List Nat) × Nat => testPin p.1.1 p.2 flag)
        (encPair Q encNat) encBool := (test_pin_poly flag).comp input
  exact anyWithInput (test := fun (p : CNF Nat × List Nat) x => testPin p.1 x false && testPin p.1 x true)
    (snd encCNF V) (bool_and' (probe false) (probe true))

theorem relaxation_two_values_iff {f b : CNF Nat}
    (sound : ∀ a,(summaryOf f).eval a = true → Projects b (summaryOf f).vars a)
    (tight : ExactBinaryProjection (summaryOf f) →
      ∀ a,Projects b (summaryOf f).vars a → (summaryOf f).eval a = true) :
    TwoValues b (summaryOf f).vars ↔ f.Satisfiable := by
  constructor
  · rintro ⟨x,hx,⟨a,ha,left⟩,⟨c,hc,right⟩⟩
    by_contra no
    have exactWhen := tight (exact_on_unsat no)
    have ah := exactWhen a ⟨a,ha,fun _ _ => rfl⟩
    have ch := exactWhen c ⟨c,hc,fun _ _ => rfl⟩
    exact Bool.false_ne_true (left.symm.trans ((unsat_summary_unique no a c ah ch x hx).trans right))
  · intro sat
    obtain ⟨x,hx,⟨u,hu,left⟩,⟨v,hv,right⟩⟩ := sat_summary_two_values sat
    obtain ⟨a,ha,pa⟩ := sound u hu
    obtain ⟨c,hc,pc⟩ := sound v hv
    exact ⟨x,hx,⟨a,ha,(pa x hx).trans left⟩,⟨c,hc,(pc x hx).trans right⟩⟩

attribute [local irreducible] ComputableInPolyTime encPair encList summaryOf varies in
theorem P_eq_NP_of_summary_relaxation (relax : CNF Nat → CNF Nat)
    (poly : ComputableInPolyTime relax encCNF encCNF)
    (width : ∀ f,∀ c ∈ relax (summaryOf f),c.length ≤ 2)
    (sound : ∀ f a,(summaryOf f).eval a = true → Projects (relax (summaryOf f)) (summaryOf f).vars a)
    (tight : ∀ f,ExactBinaryProjection (summaryOf f) →
      ∀ a,Projects (relax (summaryOf f)) (summaryOf f).vars a → (summaryOf f).eval a = true)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let decideSAT (f : CNF Nat) := varies (relax (summaryOf f),(summaryOf f).vars)
  have vars : ComputableInPolyTime (CNF.vars (V := Nat)) encCNF (encList encNat) := by
    unfold encCNF
    fun_prop
  have bundle : ComputableInPolyTime (fun f => (relax (summaryOf f),(summaryOf f).vars))
      encCNF (encPair encCNF (encList encNat)) := (poly.prod vars).comp summary_poly
  have cost : ComputableInPolyTime decideSAT encCNF encBool :=
    varies_poly.comp bundle
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  refine mem_P.mpr ⟨decideSAT,cost,fun f => ?_⟩
  exact mem_SAT.trans (((varies_exact (width f) (summaryOf f).vars).trans
    (relaxation_two_values_iff (sound f) (tight f))).symm)

private def control (b : Bool) : CNF Nat := [[(0,true)],[(0,b)]]

theorem matched_controls :
    (summaryOf (control false)).Satisfiable ∧ UniqueOnSupport (summaryOf (control false)) ∧
    (summaryOf (control true)).Satisfiable ∧ TwoValues (summaryOf (control true)) (summaryOf (control true)).vars := by
  have conflict : ¬ (control false).Satisfiable := by
    rintro ⟨a,yes⟩
    cases h : a 0 <;> simp [control,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at yes
  have model : (control true).Satisfiable := ⟨fun _ => true,by decide +kernel⟩
  exact ⟨summary_model _,unsat_summary_unique conflict,summary_model _,sat_summary_two_values model⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.BinaryRelaxation
