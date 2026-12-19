import ResidualFourCubeGuardedContextNative
import ResidualIncidenceContext

namespace CanonicalResidual.IncidenceGuarded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open IncidenceSaturated (Input ready bundle retained pairNames fill)
open FourCube (Models)

def wideRows (f : CNF Nat) : CNF Nat := f.filter fun r => !(decide (r.length ≤ 2))

def query (p : Input) : FourCube.Guarded.Query :=
  let kept := retained p
  (BinaryAffine.binaryCore kept,wideRows kept,bundle p)

private theorem query_model (p : Input) (a : Nat → Bool) :
    FourCube.Guarded.Holds (query p) a ↔ (retained p).eval a = true ∧ Models (bundle p) a := by
  simp only [FourCube.Guarded.Holds,query]
  have divide : (BinaryAffine.binaryCore (retained p)).eval a = true ∧ (wideRows (retained p)).eval a = true
      ↔ (retained p).eval a = true := by
    simp only [CNF.eval_eq_true_iff]
    constructor
    · rintro ⟨thin,wide⟩ r hr
      by_cases h : r.length ≤ 2
      · exact thin r (List.mem_filter.mpr ⟨hr,by simp [h]⟩)
      · exact wide r (List.mem_filter.mpr ⟨hr,by simp [h]⟩)
    · intro all
      exact ⟨fun r hr => all r (List.mem_filter.mp hr).1,fun r hr => all r (List.mem_filter.mp hr).1⟩
  rw [← and_assoc,divide]

private theorem kept_fill (p : Input) (a : Nat → Bool) :
    (retained p).eval (fill p a false false) = (retained p).eval a := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp hv
  have off : v ∉ pairNames p := by
    intro has
    have touch : IncidenceAutarky.touch (pairNames p) r = true :=
      List.any_eq_true.mpr ⟨(v,s),hl,List.contains_iff_mem.mpr has⟩
    have no := (List.mem_filter.mp hr).2
    simp [touch] at no
  have diff : v ≠ p.2.1 ∧ v ≠ p.2.2 := by simpa [pairNames] using off
  simp [fill,Function.update_of_ne,diff.1,diff.2]

def fix (p : Input) (g : CNF Nat) : CNF Nat := (g.restrict p.2.1 false).restrict p.2.2 false

private theorem fix_width (p : Input) (g : CNF Nat) (short : FourCube.Context.Binary g) :
    FourCube.Context.Binary (fix p g) := by
  intro r hr
  obtain ⟨c,hc,_,rfl⟩ := CNF.mem_restrict.mp hr
  obtain ⟨d,hd,_,rfl⟩ := CNF.mem_restrict.mp hc
  exact (List.length_filter_le ..).trans ((List.length_filter_le ..).trans (short d hd))

def compile (cap : Nat) (p : Input) : Option (CNF Nat) :=
  if ready p then (FourCube.Guarded.synth cap (query p)).map (fix p) else none

theorem compile_exact {cap : Nat} {p : Input} {g : CNF Nat} (hit : compile cap p = some g) :
    FourCube.Context.Binary g ∧ ∀ a, g.eval a = true ↔
      ∃ b, (∀ v ∉ pairNames p,b v = a v) ∧ p.1.eval b = true := by
  unfold compile at hit
  split at hit
  · rename_i ok
    obtain ⟨h,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨thin,summary⟩ := FourCube.Guarded.synth_exact found
    have meaning (a : Nat → Bool) := (summary a).trans (query_model p a)
    refine ⟨fix_width p h thin,fun a => ?_⟩
    have prior := IncidenceSaturated.finish_replace (g := h) ok (fun x ctx => by simp [meaning,ctx]) a
    refine Iff.trans ?_ prior
    simp only [IncidenceSaturated.finish,CNF.eval_append,Bool.and_eq_true]
    change (fix p h).eval a = true ↔ (retained p).eval a = true ∧ (fix p h).eval a = true
    refine ⟨fun got => ⟨?_,got⟩,And.right⟩
    have fixed : h.eval (fill p a false false) = true := by simpa [fix,CNF.eval_restrict,fill] using got
    exact (kept_fill p a).symm ▸ ((meaning _).mp fixed).1
  · contradiction

def entry (cap : Nat) (p : CNF Nat × List Nat) : Option (CNF Nat) :=
  if p.2.length == 2 then compile cap (p.1,p.2.getD 0 0,p.2.getD 1 0) else none

def reduce (cap : Nat) (f : CNF Nat) : Option (CNF Nat) :=
  (IncidenceAutarky.zones f).findSome? (fun ns => entry cap (f,ns))

theorem reduce_exact {cap : Nat} {f g : CNF Nat} (hit : reduce cap f = some g) :
    FourCube.Context.Binary g ∧ (g.Satisfiable ↔ f.Satisfiable) := by
  obtain ⟨ns,_,applied⟩ := List.exists_of_findSome?_eq_some hit
  unfold entry at applied
  split at applied
  · obtain ⟨short,exactOn⟩ := compile_exact applied
    exact ⟨short,⟨fun ⟨a,ha⟩ => by
      obtain ⟨b,_,hb⟩ := (exactOn a).mp ha
      exact ⟨b,hb⟩,fun ⟨a,ha⟩ => ⟨a,(exactOn a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩⟩⟩
  · contradiction

def binary (cap : Nat) (f : CNF Nat) : Option Bool := (reduce cap f).map TwoSAT.solve

theorem binary_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : binary cap f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨short,exactOn⟩ := reduce_exact found
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  exact (and_iff_right short).trans exactOn

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Ns := encList N
private abbrev I := encPair C (encPair N N)
private abbrev O := encOption C
private abbrev Result := encOption B

private theorem wideRows_poly : ComputableInPolyTime wideRows C C := by
  have long : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => !(decide (p.2.length ≤ 2)))
      (encPair C R) B :=
    bool_not.comp (unary_le' ((length_list BatchBinary.encLit).comp (snd C R)) (const 2))
  exact filterWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => !(decide (r.length ≤ 2))) id' long

theorem query_poly : ComputableInPolyTime query I FourCube.Guarded.encQuery := by
  let p := fst C FourCube.encQuad
  have frame := BinaryAffine.binaryCore_poly.comp p
  have long := wideRows_poly.comp p
  exact (frame.prod (long.prod (snd C FourCube.encQuad))).comp
    (IncidenceSaturated.retained_poly.prod IncidenceSaturated.bundle_poly)

private theorem fix_poly : ComputableInPolyTime (fun p : Input × CNF Nat => fix p.1 p.2) (encPair I C) C := by
  let names := (fst I C).snd'
  have first := TwoTerminal.restrict_poly.comp ((snd I C).prod (names.fst'.prod (const false)))
  exact TwoTerminal.restrict_poly.comp (first.prod (names.snd'.prod (const false)))

theorem compile_poly (cap : Nat) : ComputableInPolyTime (compile cap) I O := by
  have h := (FourCube.Guarded.synth_poly cap).comp query_poly
  exact IncidenceSaturated.ready_poly.ite (optionMapWithInput (f := fix) h fix_poly) (const none)

private theorem entry_poly (cap : Nat) : ComputableInPolyTime (entry cap) (encPair C Ns) O := by
  let ns := snd C Ns
  let first := listGetDWithInput ns (const 0) 0
  let second := listGetDWithInput ns (const 1) 0
  have h := (compile_poly cap).comp ((fst C Ns).prod (first.prod second))
  exact (beq ((length_list N).comp ns) (const 2)).ite h (const none)

private theorem find_bind {α β : Type} (xs : List α) (f : α → Option β) :
    ((xs.find? (fun x => (f x).isSome)).map f).getD none = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons,List.findSome?_cons]
    cases h : f x <;> simp [h,ih]

theorem reduce_poly (cap : Nat) : ComputableInPolyTime (reduce cap) C O := by
  have entry' := entry_poly cap
  have found := findWithInput (test := fun f ns => (entry cap (f,ns)).isSome)
    IncidenceAutarky.zones_poly (optionIsSome entry')
  have run := optionGetDWithInput (optionMapWithInput (f := fun f ns => entry cap (f,ns)) found entry') (const none)
  exact run.of_enc_eq (fun f => congrArg O (find_bind (IncidenceAutarky.zones f) (fun ns => entry cap (f,ns))).symm)

theorem binary_poly (cap : Nat) : ComputableInPolyTime (binary cap) C Result :=
  optionMapWithInput (f := fun (_ : CNF Nat) g => TwoSAT.solve g) (reduce_poly cap)
    (TwoSAT.computableInPolyTime_solve.comp (snd C C))

def probe (cap : Nat) (f : CNF Nat) : Option Bool :=
  (IncidenceContext.probe f).orElse (fun _ => binary cap f)

attribute [local irreducible] IncidenceContext.probe binary in
theorem probe_exact {cap : Nat} {f : CNF Nat} {b : Bool} (out : probe cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : IncidenceContext.probe f with
  | none => exact binary_exact (by simpa [probe,h] using out)
  | some q => exact IncidenceContext.probe_exact (h.trans (by simpa [probe,h] using out))

attribute [local irreducible] IncidenceContext.probe binary in
theorem probe_of_binary {cap : Nat} {f : CNF Nat} {b : Bool} (hit : binary cap f = some b) :
    probe cap f = some b := by
  cases old : IncidenceContext.probe f with
  | none => simpa [probe,old] using hit
  | some ans =>
    have same : (ans = true) ↔ (b = true) :=
      (IncidenceContext.probe_exact old).trans (binary_exact hit).symm
    simp [probe,old,Bool.eq_iff_iff.mpr same]

attribute [local irreducible] IncidenceContext.probe binary in
theorem probe_poly (cap : Nat) : ComputableInPolyTime (probe cap) C Result := by
  let old := IncidenceContext.probe_poly
  let next := binary_poly cap
  have check : ComputableInPolyTime (fun f : CNF Nat => if (IncidenceContext.probe f).isSome
      then IncidenceContext.probe f else binary cap f) C Result :=
    (optionIsSome old).ite old next
  apply check.of_enc_eq
  intro f
  cases h : IncidenceContext.probe f <;> simp [probe,h]

end CanonicalResidual.IncidenceGuarded
