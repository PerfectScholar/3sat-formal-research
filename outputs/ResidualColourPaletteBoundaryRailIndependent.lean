import ResidualColourPaletteBoundaryRailRecognition

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.RailIndependent

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open RailInvariants (Models SignedRead SelfDual majorityOp parityOp signed_read_comm)
open BoundaryStates (Binding Fits majority)
open GuardedCoreProjection (Agree Projects)
open BinaryRelaxation (lockedInput locked_input_zero locked_monitor_family locked_monitor_sound)

set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

private abbrev reduced := RailRecognition.reduced

def Combination (op : (Fin 3 → Bool) → Bool) (f : CNF Nat) (h : Nat → Bool) : Prop :=
  ∃ a : Fin 3 → Nat → Bool,(∀ i,f.eval (a i) = true) ∧ (fun x => op (fun i => a i x)) = h

theorem combination_mem {op : (Fin 3 → Bool) → Bool} {f : CNF Nat} {h : Nat → Bool}
    (combo : Combination op f h) {R : Set (Nat → Bool)} (closed : IsPolymorphism op R)
    (includes : Models f ⊆ R) : h ∈ R := by
  obtain ⟨a,models,rfl⟩ := combo
  exact closed a (fun i => includes (models i))

private theorem locked_hole {f : CNF Nat} (sat : f.Satisfiable) :
    ∃ h, h 0 = true ∧ h 1 = false ∧ h 2 = false ∧ (lockedInput f).eval h = false ∧
      Combination majorityOp (lockedInput f) h ∧ Combination parityOp (lockedInput f) h := by
  obtain ⟨a,valid,flags,stable⟩ := locked_monitor_family sat
  let h := a false false
  obtain ⟨on,first,second⟩ := flags false false
  have bad : (lockedInput f).eval h = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have forbidden := locked_monitor_sound yes
    change h 0 = true at on
    change h 1 = false at first
    change h 2 = false at second
    simp [on,first,second] at forbidden
  have mt (x : Nat) : majority (a true false x) (a false true x) false = h x := by
    change majority (a true false x) (a false true x) false = a false false x
    by_cases front : x = 1
    · rcases front with rfl
      rw [(flags true false).2.1,(flags false true).2.1,(flags false false).2.1]
      rfl
    by_cases back : x = 2
    · rcases back with rfl
      rw [(flags true false).2.2,(flags false true).2.2,(flags false false).2.2]
      rfl
    rw [stable true false false false x front back,stable false true false false x front back]
    cases a false false x <;> rfl
  have pt (x : Nat) : ((a true false x ^^ a false true x) ^^ a true true x) = h x := by
    change ((a true false x ^^ a false true x) ^^ a true true x) = a false false x
    by_cases front : x = 1
    · rcases front with rfl
      rw [(flags true false).2.1,(flags false true).2.1,(flags true true).2.1,(flags false false).2.1]
      rfl
    by_cases back : x = 2
    · rcases back with rfl
      rw [(flags true false).2.2,(flags false true).2.2,(flags true true).2.2,(flags false false).2.2]
      rfl
    rw [stable true false false false x front back,stable false true false false x front back,
      stable true true false false x front back]
    cases a false false x <;> rfl
  have d₁ := valid true false rfl
  have d₂ := valid false true rfl
  have d₃ := valid true true rfl
  refine ⟨h,on,first,second,bad,⟨![a true false,a false true,fun _ => false],?_,funext mt⟩,
    ⟨![a true false,a false true,a true true],?_,funext pt⟩⟩
  · intro i
    fin_cases i
    · exact d₁
    · exact d₂
    · exact locked_input_zero f
  · intro i
    fin_cases i
    · exact d₁
    · exact d₂
    · exact d₃

private theorem restrict_pins (g : CNF Nat) {decode : (Nat → Bool) → Nat → Bool}
    (signed : SignedRead decode) (h : Nat → Bool)
    (reject : ∀ a,g.eval a = true → ¬(decode a 0 = decode h 0 ∧
      decode a 1 = decode h 1 ∧ decode a 2 = decode h 2)) :
    ∃ p : List (Binding Nat),p.length ≤ 3 ∧ (∀ v ∈ p,v.1 ∈ g.vars) ∧ Fits h p ∧
      ∀ a,g.eval a = true → ¬ Fits a p := by
  obtain ⟨r,b,first⟩ := signed 0
  obtain ⟨s,c,second⟩ := signed 1
  obtain ⟨t,d,third⟩ := signed 2
  let ns := [r,s,t].filter g.vars.contains
  let p := ns.map fun x => (x,h x)
  have small : ns.length ≤ 3 := List.length_filter_le g.vars.contains [r,s,t]
  have pinsSmall : p.length ≤ 3 := by
    change (ns.map fun x => (x,h x)).length ≤ 3
    simpa only [List.length_map] using small
  refine ⟨p,pinsSmall,?_,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  · intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    rfl
  · intro a yes fits
    let patch (x : Nat) := if x ∈ g.vars then a x else h x
    have model : g.eval patch = true :=
      (CNF.eval_congr (fun x hx => by simp [patch,hx])).trans yes
    have restore (x : Nat) (hx : x ∈ [r,s,t]) : patch x = h x := by
      by_cases active : x ∈ g.vars
      · have included : (x,h x) ∈ p :=
          List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,List.contains_iff_mem.mpr active⟩,rfl⟩
        simpa [patch,active] using fits _ included
      · simp [patch,active]
    exact reject patch model ⟨by rw [first,first,restore r (by simp)],
      by rw [second,second,restore s (by simp)],by rw [third,third,restore t (by simp)]⟩

theorem shared_pin_hole {f : CNF Nat} (sat : f.Satisfiable) :
    ∃ h p, (reduced f).eval h = false ∧ Combination majorityOp (reduced f) h ∧
      Combination parityOp (reduced f) h ∧
      p.length ≤ 3 ∧ (∀ v ∈ p,v.1 ∈ (reduced f).vars) ∧ Fits h p ∧
      ∀ a,(reduced f).eval a = true → ¬ Fits a p := by
  let s := BinaryRelaxation.summaryOf f
  obtain ⟨encode,decode,enc,dec,encodeEval,decoderSound,recovers⟩ :=
    RailInvariants.observed_signed_maps (BinaryRelaxation.locked_input_width f) (BinaryRelaxation.observed_result f)
  obtain ⟨restore,signed,restoreEval,restoreFix⟩ := RailInvariants.run_pullback s
  obtain ⟨h,on,off₁,off₂,bad,maj,par⟩ := locked_hole sat
  have fixed (a : Nat → Bool) (ok : (lockedInput f).eval a = true) : restore (encode a) = encode a :=
    restoreFix _ ((encodeEval a).trans ok)
  have transport {op : (Fin 3 → Bool) → Bool} (dual : SelfDual op) (combo : Combination op (lockedInput f) h) :
      Combination op (reduced f) (encode h) ∧ restore (encode h) = encode h := by
    obtain ⟨a,models,rfl⟩ := combo
    have agree (i : Fin 3) := fixed (a i) (models i)
    refine ⟨⟨fun i => encode (a i), fun i => ?_, (signed_read_comm dual enc a).symm⟩,?_⟩
    · change (RailQuotient.run s).eval (encode (a i)) = true
      rw [restoreEval,agree i,encodeEval]
      exact models i
    · rw [signed_read_comm dual enc, signed_read_comm dual signed]
      exact funext fun x => congrArg op (funext fun i => congrFun (agree i) x)
  obtain ⟨first,retains⟩ := transport RailInvariants.majority_dual maj
  have second := (transport RailInvariants.parity_dual par).1
  have lies : (reduced f).eval (encode h) = false := by
    change (RailQuotient.run s).eval (encode h) = false
    rw [restoreEval,retains,encodeEval,bad]
  have recovery (x : Nat) (hx : x ∈ ([0,1,2,3] : List Nat)) :
      (decode ∘ restore) (encode h) x = h x := by
    rw [Function.comp_apply,retains]
    exact recovers h x (AnchorRigidity.pad_guard_names _ hx)
  have reject (a : Nat → Bool) (model : (reduced f).eval a = true) :
      ¬((decode ∘ restore) a 0 = (decode ∘ restore) (encode h) 0 ∧
        (decode ∘ restore) a 1 = (decode ∘ restore) (encode h) 1 ∧
        (decode ∘ restore) a 2 = (decode ∘ restore) (encode h) 2) := by
    have raw : s.eval (restore a) = true := (restoreEval a).symm.trans model
    have rule := locked_monitor_sound (decoderSound (restore a) raw)
    change (decode ∘ restore) a 0 = ((decode ∘ restore) a 1 || (decode ∘ restore) a 2) at rule
    rintro ⟨value,left,right⟩
    rw [value,left,right,recovery 0 (by decide),recovery 1 (by decide),recovery 2 (by decide),on,off₁,off₂] at rule
    cases rule
  obtain ⟨p,small,live,fits,excluded⟩ := restrict_pins (reduced f)
    (RailInvariants.signed_read_comp dec signed) (encode h) reject
  exact ⟨encode h,p,lies,first,second,small,live,fits,excluded⟩

theorem independent_relaxations_admit {f : CNF Nat} (sat : f.Satisfiable) :
    ∃ p : List (Binding Nat), p.length ≤ 3 ∧ (∀ v ∈ p,v.1 ∈ (reduced f).vars) ∧
      (∀ a,(reduced f).eval a = true → ¬ Fits a p) ∧
      ∃ h,Fits h p ∧ ∀ B A : Set (Nat → Bool), Models (reduced f) ⊆ B → Models (reduced f) ⊆ A →
        IsPolymorphism majorityOp B → IsPolymorphism parityOp A → h ∈ B ∩ A := by
  obtain ⟨h,p,_,major,parity,small,scope,fits,excluded⟩ := shared_pin_hole sat
  exact ⟨p,small,scope,excluded,h,fits,fun _ _ bin aff mc pc =>
    ⟨combination_mem major mc bin,combination_mem parity pc aff⟩⟩

theorem short_pin_refuted_by_binary {f : CNF Nat} {p : List (Binding Nat)} (small : p.length ≤ 2)
    (excluded : ∀ a,f.eval a = true → ¬ Fits a p) :
    ∃ B : Set (Nat → Bool), Models f ⊆ B ∧ IsPolymorphism majorityOp B ∧ ∀ a ∈ B, ¬ Fits a p := by
  let row := p.map fun b => (b.1,!b.2)
  let g : CNF Nat := [row]
  have exact (a : Nat → Bool) : g.eval a = true ↔ ¬ Fits a p := by
    have blocked : g.eval a = false ↔ Fits a p := by
      simp [g,row,CNF.eval_cons,Clause.eval,List.any_map,Function.comp_def,Literal.eval,List.any_eq_false,Fits]
    refine ⟨fun yes hit => (by decide : (true : Bool) ≠ false) (yes.symm.trans (blocked.mpr hit)),fun miss => ?_⟩
    cases h : g.eval a with
    | false => exact (miss (blocked.mp h)).elim
    | true => rfl
  have width (c : Clause Nat) (hc : c ∈ g) : c.length ≤ 2 := by
    have same : c = row := List.mem_singleton.mp hc
    simpa [same,row] using small
  exact ⟨Models g,fun a ha => (exact a).mpr (excluded a ha),
    (RailInvariants.majority_iff _).mpr (BinaryCoreSummary.widthTwo_majority g width),fun a ha => (exact a).mp ha⟩

theorem three_pins_minimal {f : CNF Nat} (sat : f.Satisfiable) :
    ∃ p : List (Binding Nat),p.length = 3 ∧ (∀ v ∈ p,v.1 ∈ (reduced f).vars) ∧
      (∀ a,(reduced f).eval a = true → ¬ Fits a p) ∧
      ∃ h,Fits h p ∧ ∀ B A : Set (Nat → Bool),Models (reduced f) ⊆ B → Models (reduced f) ⊆ A →
        IsPolymorphism majorityOp B → IsPolymorphism parityOp A → h ∈ B ∩ A := by
  obtain ⟨p,small,live,excluded,h,fits,admitted⟩ := independent_relaxations_admit sat
  have lower : 2 < p.length := by
    by_contra! tooShort
    obtain ⟨B,includes,closed,reject⟩ := short_pin_refuted_by_binary tooShort excluded
    have both := admitted B Set.univ includes (Set.subset_univ _) closed (fun _ _ => Set.mem_univ _)
    exact reject h both.1 fits
  exact ⟨p,by omega,live,excluded,h,fits,admitted⟩

def SeparatelyExpressible (f : CNF Nat) : Prop :=
  ∃ (b : CNF Nat) (bn : List Nat) (e : AffineSystem Nat) (en : List Nat),
    (∀ c ∈ b,c.length ≤ 2) ∧ ∀ a,
      f.eval a = true ↔ Projects b bn a ∧ (∃ w,e.Holds w ∧ Agree en w a)

theorem separate_iff_unsat (f : CNF Nat) : SeparatelyExpressible (reduced f) ↔ ¬ f.Satisfiable := by
  constructor
  · rintro ⟨b,bn,e,en,short,reads⟩ sat
    let B : Set (Nat → Bool) := {a | Projects b bn a}
    let A : Set (Nat → Bool) := {a | ∃ w,e.Holds w ∧ Agree en w a}
    have closed : IsPolymorphism majorityOp B := by
      intro a model
      exact BinaryCoreSummary.projected_majority b bn short (a 0) (a 1) (a 2) (model 0) (model 1) (model 2)
    obtain ⟨p,_,_,excluded,h,fits,admitted⟩ := independent_relaxations_admit sat
    have joint := admitted B A (fun _ yes => ((reads _).mp yes).1) (fun _ yes => ((reads _).mp yes).2)
      closed (RailInvariants.projected_parity e en)
    exact excluded h ((reads h).mpr joint) fits
  · intro no
    obtain ⟨b,bn,short,rb⟩ := (RailRecognition.reduced_binary_iff f).mpr no
    obtain ⟨e,en,re⟩ := (RailRecognition.reduced_affine_iff f).mpr no
    exact ⟨b,bn,e,en,short,fun a => ⟨fun yes => ⟨(rb a).mp yes,(re a).mp yes⟩,
      fun joint => (rb a).mpr joint.1⟩⟩

def Language : Set (CNF Nat) := {f | SeparatelyExpressible f}

theorem separate_coNP_hard : coNPHard encCNF Language :=
  CookLevin.UNSAT_coNPComplete.2.trans
    ⟨reduced,RailRecognition.reduced_poly,fun f => mem_UNSAT.trans (separate_iff_unsat f).symm⟩

def ThreePinExact (f : CNF Nat) : Prop :=
  ∃ B A : Set (Nat → Bool),
    Models f ⊆ B ∧ Models f ⊆ A ∧ IsPolymorphism majorityOp B ∧ IsPolymorphism parityOp A ∧
    ∀ p : List (Binding Nat),p.length ≤ 3 → (∀ v ∈ p,v.1 ∈ f.vars) →
      ((∃ a,a ∈ B ∩ A ∧ Fits a p) ↔ (∃ a,f.eval a = true ∧ Fits a p))

theorem three_pin_exact_iff_unsat (f : CNF Nat) : ThreePinExact (reduced f) ↔ ¬ f.Satisfiable := by
  constructor
  · rintro ⟨B,A,bin,aff,major,parity,checks⟩ sat
    obtain ⟨p,small,scope,excluded,h,fits,admitted⟩ := independent_relaxations_admit sat
    obtain ⟨found,model,matched⟩ := (checks p small scope).mp ⟨h,admitted B A bin aff major parity,fits⟩
    exact excluded found model matched
  · intro no
    have binary := (RailRecognition.reduced_binary_iff f).mpr no
    have major := (RailInvariants.majority_iff _).mpr ((RailSemantics.binary_projection_iff_majority _).mp binary)
    exact ⟨Models (reduced f),Set.univ,fun _ h => h,Set.subset_univ _,major,fun _ _ => Set.mem_univ _,
      fun _ _ _ => ⟨fun ⟨a,hit,fits⟩ => ⟨a,hit.1,fits⟩,
        fun ⟨a,hit,fits⟩ => ⟨a,⟨hit,Set.mem_univ _⟩,fits⟩⟩⟩

theorem three_pin_exact_coNP_hard : coNPHard encCNF {f | ThreePinExact f} :=
  CookLevin.UNSAT_coNPComplete.2.trans
    ⟨reduced,RailRecognition.reduced_poly,fun f => mem_UNSAT.trans (three_pin_exact_iff_unsat f).symm⟩

theorem P_eq_NP_of_separate_recognizer (recognize : CNF Nat → Bool)
    (poly : ComputableInPolyTime recognize encCNF encBool)
    (correct : ∀ f,recognize (reduced f) = true ↔ SeparatelyExpressible (reduced f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  refine mem_P.mpr ⟨fun f => !recognize (reduced f), bool_not.comp (poly.comp RailRecognition.reduced_poly),?_⟩
  intro f
  have right := (correct f).trans (separate_iff_unsat f)
  constructor
  · intro sat
    have off : recognize (reduced f) = false :=
      Bool.eq_false_iff.mpr (fun hit => right.mp hit (mem_SAT.mp sat))
    simp [off]
  · intro bit
    by_contra fail
    have on := right.mpr (fun yes => fail (mem_SAT.mpr yes))
    simp only [on,Bool.not_true,Bool.false_eq_true] at bit

private def unitPair (sign : Bool) : CNF Nat := [[(0,true)],[(0,sign)]]

theorem matched_controls :
    (reduced (unitPair false)).Satisfiable ∧ (reduced (unitPair true)).Satisfiable ∧
      SeparatelyExpressible (reduced (unitPair false)) ∧ ¬ SeparatelyExpressible (reduced (unitPair true)) := by
  have no : ¬(unitPair false).Satisfiable := by
    rintro ⟨a,m⟩
    cases value : a 0 <;> simp [unitPair,CNF.eval_cons,Clause.eval_cons,Literal.eval,value] at m
  have yes : (unitPair true).Satisfiable := ⟨fun _ => true,by decide +kernel⟩
  exact ⟨RailRecognition.reduced_sat _,RailRecognition.reduced_sat _,(separate_iff_unsat _).mpr no,
    fun real => (separate_iff_unsat _).mp real yes⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.RailIndependent
