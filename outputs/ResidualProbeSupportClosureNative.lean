import ResidualProbeSupportClosure
import ResidualSemanticSupportFloodClosureNative

namespace CanonicalResidual.Probe.SupportClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encPair C Ns
private abbrev S := encPair D Ns

set_option maxHeartbeats 750000

attribute [local irreducible] ComputableInPolyTime in
theorem missing_poly : ComputableInPolyTime (fun p : Names × Clause Nat => missing p.1 p.2) (encPair Ns R) Ns := by
  let data := fst (encPair Ns R) N
  let atom := snd (encPair Ns R) N
  have names := (map (fst N B)).comp (snd Ns R)
  have away := filterWithInput (test := fun (p : Names × Clause Nat) v => !p.1.contains v) names
    (bool_not.comp (contains data.fst' atom))
  exact (AutarkyProfile.dedup_poly N).comp away

theorem proposal_poly : ComputableInPolyTime (fun p : Names × Clause Nat => proposal p.1 p.2) (encPair Ns R) Ns := by
  have short := unary_le' (length_list N) (const 1)
  exact ((short.ite (id' (encIn := Ns)) (const [])).comp missing_poly).of_enc_eq fun p => by
    by_cases h : (missing p.1 p.2).length ≤ 1 <;> simp [proposal,h]

theorem proposals_poly : ComputableInPolyTime (fun q : CNF Nat × Names => proposals q.1 q.2) D Ns :=
  flatMapWithInput (f := fun (d : CNF Nat × Names) r => proposal d.2 r) (fst C Ns)
    (proposal_poly.comp ((fst D R).snd'.prod (snd D R)))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem grow_poly : ComputableInPolyTime (fun p : Frame × Names => grow p.1 p.2) S Ns := by
  let A := encPair Ns (encPair Ns Ns)
  let v := snd A N
  let ctx := fst A N
  have found := proposals_poly.comp ((fst D Ns).fst'.prod (snd D Ns))
  have prepared : ComputableInPolyTime (fun x : Frame × Names => (x.1.2,x.2,proposals x.1.1 x.2)) S A :=
    (fst D Ns).snd'.prod ((snd D Ns).prod found)
  have select := filterWithInput (test := fun (p : Names × Names × Names) v => p.2.1.contains v || p.2.2.contains v)
    (fst Ns (encPair Ns Ns)) (bool_or' (contains ctx.snd'.fst' v) (contains ctx.snd'.snd' v))
  exact select.comp prepared

theorem inventory_poly : ComputableInPolyTime inventory D Ns :=
  (AutarkyProfile.dedup_poly N).comp (listAppend' (snd C Ns) ((CNF.computableInPolyTime_vars N).comp (fst C Ns)))

attribute [local irreducible] inventory ComputableInPolyTime encPair encList in
theorem prepare_poly : ComputableInPolyTime prepare D S := by
  let U := encPair D Ns
  let query := fst D Ns
  let u := snd D Ns
  let saved := id'.prod inventory_poly
  let inputs := fst U N
  have start := filterWithInput (test := fun (p : Input × Names) v => p.1.2.contains v) u
    (contains inputs.fst'.snd' (snd U N))
  exact (((query.fst'.prod u).prod start).comp saved)

theorem tick_poly : ComputableInPolyTime tick S S := (fst D Ns).prod grow_poly

private abbrev W := encPair S B

attribute [local irreducible] tick ComputableInPolyTime encPair encList in
theorem walk_poly : ComputableInPolyTime walk W W := by
  let old := fst S B
  let prior := fst S S
  let next := snd S S
  let data := old.prod (tick_poly.comp old)
  let refreshed := (next.prod (beq next.snd' prior.snd')).comp data
  exact (snd S B).ite id' refreshed

private def budget (q : Input) : Nat := 3 * (D (q.1,inventory q)).length + 1

private theorem budget_poly : PolyBounded (fun q => (D q).length) budget := by
  have context := (fst C Ns).prod inventory_poly
  exact ((PolyBounded.const 3).mul context.polyBounded_length).add (PolyBounded.const 1)

theorem close_poly : ComputableInPolyTime close D Ns := by
  let count := (length_list N).comp inventory_poly
  let valid (q : Input) (_ : Nat) (s : State) : Prop := s.1 = (q.1,inventory q) ∧ s.2.Sublist (inventory q)
  have base (q : Input) : valid q 0 (prepare q) := ⟨rfl,List.filter_sublist⟩
  have later (q : Input) (i : Nat) (s : State) (_ : i < (inventory q).length) (h : valid q i s) :
      valid q (i+1) (tick s) := by
    have eq : s.1.2 = inventory q := congrArg Prod.snd h.1
    exact ⟨h.1,eq ▸ grow_sublist s.1 s.2⟩
  have bounded (q : Input) (i : Nat) (s : State) (_ : i ≤ (inventory q).length) (h : valid q i s) :
      (S s).length ≤ budget q := by
    change (encPair D Ns s).length ≤ 3 * (D (q.1,inventory q)).length + 1
    rw [length_encPair,h.1]
    have scope := length_encList_sublist N h.2
    have inFrame : (Ns (inventory q)).length ≤ (D (q.1,inventory q)).length :=
      length_le_encPair_right C Ns (q.1,inventory q)
    change (Ns s.2).length ≤ (Ns (inventory q)).length at scope
    omega
  let inv (q : Input) (i : Nat) (s : CachedState) := valid q i s.1
  have start (q : Input) : inv q 0 (prepare q,false) := base q
  have advance (q : Input) (i : Nat) (s : CachedState) (steps : i < (inventory q).length) (h : inv q i s) :
      inv q (i+1) (walk s) := by
    rcases s with ⟨s,b⟩
    cases b
    · exact later q i s steps h
    · exact h
  have capPoly : PolyBounded (fun q => (D q).length) (fun q => 2*budget q+2) :=
    ((PolyBounded.const 2).mul budget_poly).add (PolyBounded.const 2)
  have cap (q : Input) (i : Nat) (s : CachedState) (steps : i ≤ (inventory q).length) (h : inv q i s) :
      (W s).length ≤ 2*budget q+2 := by
    change (encPair S B s).length ≤ _
    rw [length_encPair]
    simp only [encBool_apply,List.length_singleton]
    have size := bounded q i s.1 steps h
    omega
  have run := (iterate_spec count (prepare_poly.prod (const false (encOut := B))) walk_poly inv start advance capPoly cap).1
  exact run.fst'.snd'

theorem internal_poly : ComputableInPolyTime (fun p : Input => internal p.1 p.2) D C := by
  let env := fst D R
  let d := fst (encPair D R) L
  have within := allWithInput (test := fun (p : Input × Clause Nat) l => p.1.2.contains l.1)
    (snd D R) (contains d.fst'.snd' (snd (encPair D R) L).fst')
  exact filterWithInput (test := fun (p : Input) r => r.all (fun l => p.2.contains l.1)) (fst C Ns) within

theorem focus_poly : ComputableInPolyTime focus D C := internal_poly.comp ((fst C Ns).prod close_poly)

def batch (q : Input) (paths : List (Clause Nat)) : List Bool :=
  let body := focus q
  paths.map fun pins => Probe.scan 0 (body.restrictList pins)

theorem batch_exact (q : Input) (paths : List (Clause Nat))
    (seeded : ∀ pins ∈ paths,∀ l ∈ pins,l.1 ∈ q.2) :
    batch q paths = paths.map (fun pins => Probe.scan 0 (q.1.restrictList pins)) := by
  apply List.map_congr_left
  exact fun pins used => scan_focus_eq q pins (seeded pins used)

theorem batch_poly : ComputableInPolyTime (fun p : Input × List (Clause Nat) => batch p.1 p.2)
    (encPair D C) (encList B) := by
  have pack := (focus_poly.comp (fst D C)).prod (snd D C)
  have checked := (Probe.scan_poly 0).comp (SemanticSupport.FloodClosure.restrictList_poly.comp
    ((fst (encPair C C) R).fst'.prod (snd (encPair C C) R)))
  exact (mapWithInput (f := fun (p : CNF Nat × CNF Nat) r => Probe.scan 0 (p.1.restrictList r)) (snd C C) checked).comp pack

def learned (q : Input) (paths : CNF Nat) : CNF Nat :=
  let body := focus q
  (paths.filter fun pins => Probe.scan 0 (body.restrictList pins)).map (List.map Std.Sat.Literal.negate)

theorem learned_sound (q : Input) (paths : CNF Nat) (a : Nat → Bool)
    (inScope : ∀ pins ∈ paths,∀ l ∈ pins,l.1 ∈ q.2) (model : q.1.eval a = true) :
    (learned q paths).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨pins,chosen,rfl⟩ := List.mem_map.mp hr
  obtain ⟨seen,conflict⟩ := List.mem_filter.mp chosen
  have rejects : Probe.scan 0 (q.1.restrictList pins) = true :=
    (scan_focus_eq q pins (inScope pins seen)) ▸ conflict
  apply Bool.eq_true_of_ne_false
  intro wrong
  have allPins (l : Literal Nat) (hl : l ∈ pins) : a l.1 = l.2 := by
    by_contra other
    have meets : a l.negate.1 = l.negate.2 := by
      rcases l with ⟨v,b⟩
      cases b <;> cases bit : a v <;> simp_all [Std.Sat.Literal.negate]
    have yes : Clause.eval a (pins.map Std.Sat.Literal.negate) = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨l.negate,List.mem_map_of_mem hl,meets⟩
    exact Bool.noConfusion (wrong.symm.trans yes)
  have leaves (ps : Clause Nat) (known : ∀ l ∈ ps,a l.1 = l.2) : CNF.applyAssignList ps a = a := by
    induction ps with
    | nil => rfl
    | cons l ps ih =>
      rw [CNF.applyAssignList_cons,ih (fun m hm => known m (List.mem_cons_of_mem _ hm)),
        Function.update_eq_self_iff.mpr (known l List.mem_cons_self).symm]
  have real : (q.1.restrictList pins).eval a = true := by rw [CNF.eval_restrictList,leaves pins allPins]; exact model
  exact Probe.scan_sound rejects ⟨a,real⟩

theorem append_learned_eval (q : Input) (paths : CNF Nat) (a : Nat → Bool)
    (inScope : ∀ pins ∈ paths,∀ l ∈ pins,l.1 ∈ q.2) :
    CNF.eval a (q.1 ++ learned q paths) = q.1.eval a := by
  rw [CNF.eval_append]
  cases model : q.1.eval a
  · simp
  · simp [learned_sound q paths a inScope model]

theorem learned_poly : ComputableInPolyTime (fun p : Input × CNF Nat => learned p.1 p.2) (encPair D C) C := by
  let packet := encPair C C
  have pack := (focus_poly.comp (fst D C)).prod (snd D C)
  have checked := (Probe.scan_poly 0).comp (SemanticSupport.FloodClosure.restrictList_poly.comp
    ((fst packet R).fst'.prod (snd packet R)))
  have rejected := filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => Probe.scan 0 (p.1.restrictList r))
    (snd C C) checked
  have negate := (fst N B).prod (bool_not.comp (snd N B))
  exact (map (map negate)).comp (rejected.comp pack)

end CanonicalResidual.Probe.SupportClosure
