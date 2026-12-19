import ResidualChoiceFrontierClauseSelector

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.ClauseSelector

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

abbrev encValue := encOption encBool
abbrev encWord := encList encValue
abbrev encNames := encList encNat
abbrev encTable := encPair encNames (encList encWord)
abbrev encNetwork := encList encTable

private abbrev L := BatchBinary.encLit
private abbrev C := BatchBinary.encRow
private abbrev J := encPair C encUnary
private abbrev E := encPair L encValue
private abbrev G := encPair encBool encValue

private theorem truthName_poly : ComputableInPolyTime truthName encNat encNat :=
  binary_mul' (const 2) id'

private theorem selectorName_poly : ComputableInPolyTime selectorName encUnary encNat :=
  binary_add' (binary_mul' (const 2) unary_to_binary) (const 1)

private theorem truth_poly : ComputableInPolyTime truth encValue encBool :=
  optionGetDWithInput id' (const false)

private theorem tagged_poly : ComputableInPolyTime tagged C (encList E) :=
  (zip L encValue).comp (id'.prod (const palette))

private theorem allowed_poly : ComputableInPolyTime allowed C (encList encWord) :=
  (map (cons' (snd L encValue) (const ([] : Word)))).comp tagged_poly

private theorem gates_poly : ComputableInPolyTime (fun p : Bool × Value => gates p.1 p.2) G (encList encWord) := by
  let J := encPair G encValue
  let context := fst J encValue
  let left := context.snd'
  let y := snd J encValue
  have noMatch := bool_not.comp (beq left context.fst'.snd')
  have value := beq (truth_poly.comp y) context.fst'.fst'
  have accepted := filterWithInput (test := fun (p : (Bool × Value) × Value) y =>
    p.2 != p.1.2 || truth y == p.1.1) (const palette) (bool_or' noMatch value)
  have packed := cons' (fst J encValue).snd' (cons' (snd J encValue) (const ([] : Word)))
  have rows := mapWithInput (f := fun (p : (Bool × Value) × Value) y => [p.2,y]) accepted packed
  exact flatMapWithInput (f := fun (p : Bool × Value) x =>
    (palette.filter fun y => x != p.2 || truth y == p.1).map fun y => [x,y]) (const palette) rows

private theorem pin_poly : ComputableInPolyTime pin J encTable := by
  have key := selectorName_poly.comp (snd C encUnary)
  exact (cons' key (const ([] : List Nat))).prod (allowed_poly.comp (fst C encUnary))

private theorem edge_poly : ComputableInPolyTime (fun p : Nat × Tagged => edge p.1 p.2)
    (encPair encUnary E) encTable := by
  let tag := snd encUnary E
  have pivot := selectorName_poly.comp (fst encUnary E)
  have wire := truthName_poly.comp tag.fst'.fst'
  have rows := gates_poly.comp (tag.fst'.snd'.prod tag.snd')
  exact (cons' pivot (cons' wire (const ([] : List Nat)))).prod rows

private theorem block_poly : ComputableInPolyTime block J encNetwork := by
  let p := fst J E
  let l := snd J E
  have edges := mapWithInput (f := fun (r : ClauseAt) p => edge r.2 p)
    (tagged_poly.comp (fst C encUnary)) (edge_poly.comp (p.snd'.prod l))
  exact cons' pin_poly edges

theorem compile_poly : ComputableInPolyTime compile encCNF encNetwork :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => block p) (zipIdx C)
    (block_poly.comp (snd encCNF J))

def narrow (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 3)

theorem narrow_iff (f : CNF Nat) : narrow f = true ↔ ∀ c ∈ f,c.length ≤ 3 := by
  simp [narrow,List.all_eq_true]

private theorem narrow_poly : ComputableInPolyTime narrow encCNF encBool := by
  have bounded : ComputableInPolyTime (fun c : Clause Nat => decide (c.length ≤ 3)) C encBool :=
    unary_le' (length_list L) (const 3)
  exact allWithInput (test := fun (_ : CNF Nat) c => decide (c.length ≤ 3)) id'
    (bounded.comp (snd encCNF C))

def image (f : CNF Nat) : Network :=
  if narrow f then compile f else [([],[])]

theorem image_rank (f : CNF Nat) : ∀ t ∈ image f,t.1.length ≤ 2 := by
  by_cases good : narrow f = true
  · simpa [image,good] using compile_rank f
  · intro t ht
    have same : t = ([],[]) := List.mem_singleton.mp (by simpa [image,good] using ht)
    rw [same]
    exact Nat.zero_le _

theorem image_exact (f : CNF Nat) : Sat (image f) ↔ f ∈ ThreeSAT := by
  by_cases good : narrow f = true
  · have cap := (narrow_iff f).mp good
    exact (show Sat (image f) ↔ Sat (compile f) by simp [image,good]).trans
      ((compile_exact cap).trans ⟨fun h => ⟨cap,h⟩,fun h => h.2⟩)
  · constructor
    · rintro ⟨a,valid⟩
      have test : eval ([],[]) a = true := valid _ (by simp [image,good])
      contradiction
    · intro yes
      exact (good ((narrow_iff f).mpr yes.1)).elim

theorem image_poly : ComputableInPolyTime image encCNF encNetwork :=
  narrow_poly.ite compile_poly (const [([],[])])

def BinaryTableSAT : Set Network := {ts | (∀ t ∈ ts,t.1.length ≤ 2) ∧ Sat ts}

theorem binary_reduction : PolyTimeReducible encCNF encNetwork ThreeSAT BinaryTableSAT :=
  ⟨image,image_poly,fun f => ⟨fun h => ⟨image_rank f,(image_exact f).mpr h⟩,
    fun h => (image_exact f).mp h.2⟩⟩

theorem binary_npHard : NPHard encNetwork BinaryTableSAT := ThreeSAT_npHard.trans binary_reduction

theorem P_eq_NP_of_binary_table_solver (ask : Network → Bool)
    (native : ComputableInPolyTime ask encNetwork encBool)
    (exactOn : ∀ ts,(∀ t ∈ ts,t.1.length ≤ 2) → (ask ts = true ↔ Sat ts))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ image) (native.comp image_poly)
    (fun f => (exactOn (image f) (image_rank f)).trans (image_exact f)) enc

def verdict (ts : Network) : Option Bool :=
  (Majority.decideMajority ts).orElse (fun _ => LocalWitness.decideLocal 3 ts)

def decideRaw (f : CNF Nat) : Option Bool := verdict (image f)

theorem decideRaw_exact {f : CNF Nat} {b : Bool} (hit : decideRaw f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have sound : b = true ↔ Sat (image f) := by
    cases first : Majority.decideMajority (image f) with
    | none => exact LocalWitness.decideLocal_exact (by simpa [decideRaw,verdict,first] using hit)
    | some x => exact Majority.decideMajority_exact (first.trans (by simpa [decideRaw,verdict,first] using hit))
  exact sound.trans (image_exact f)

set_option maxHeartbeats 900000 in
theorem decideRaw_poly : ComputableInPolyTime decideRaw encCNF (encOption encBool) := by
  have branch := (Majority.decideMajority_poly.optionElimWithInput (body := fun _ b => some b)
    (LocalWitness.decideLocal_poly 3) ((optionSome encBool).comp (snd encNetwork encBool))).of_enc_eq
    (show ∀ ts,(encOption encBool) (verdict ts) = _ from fun ts => by
      unfold verdict
      cases Majority.decideMajority ts <;> rfl)
  exact branch.comp image_poly

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.ClauseSelector
