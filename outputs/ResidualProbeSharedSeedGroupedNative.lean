import ResidualProbeSharedSeedGroupedLower
import ResidualProbeSharedSeedListsNative

/-! Charge explicit group checks and validation against the original binary-encoded formula. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Grouped

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encNames := encList encNat
abbrev encGroups := encList encNames
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ns := encNames
private abbrev G := encGroups

set_option maxHeartbeats 800000

theorem input_poly : ComputableInPolyTime input N L := (binary_mul' (const 4) id').prod (const true)

private theorem gate_poly : ComputableInPolyTime gate N L :=
  (binary_add' (binary_mul' (const 4) id') (const 1)).prod (const true)

private theorem prefix_poly : ComputableInPolyTime chainLit N L :=
  (binary_add' (binary_mul' (const 4) id') (const 2)).prod (const true)

theorem hit_poly : ComputableInPolyTime (fun p : Clause Nat × List Nat => hit p.1 p.2) (encPair R Ns) B :=
  anyWithInput (test := fun (p : Clause Nat × List Nat) x => p.1.contains (input x))
    (snd R Ns) (contains (fst (encPair R Ns) N).fst' (input_poly.comp (snd (encPair R Ns) N)))

theorem check_poly : ComputableInPolyTime (fun q : Groups × Clause Nat => check q.1 q.2) (encPair G R) B := by
  let q := encPair G R
  exact allWithInput (test := fun (p : Groups × Clause Nat) g => hit p.2 g) (fst G R)
    (hit_poly.comp ((fst q Ns).snd'.prod (snd q Ns)))

private theorem implication_poly : ComputableInPolyTime (fun p : Nat × Nat => implication p.1 p.2)
    (encPair U N) R := by
  let g := gate_poly.comp (unary_to_binary.comp (fst U N))
  let x := ListTable.signed_opposite_poly.comp (input_poly.comp (snd U N))
  exact cons' x (cons' g (const []))

set_option maxHeartbeats 3000000 in
attribute [local irreducible] ComputableInPolyTime in
private theorem gate_rows_poly : ComputableInPolyTime (fun p : Nat × List Nat => gateRows p.1 p.2)
    (encPair U Ns) C := by
  change ComputableInPolyTime (fun p : Nat × List Nat => p.2.map (implication p.1)) (encPair U Ns) (encList R)
  let arg := encPair U Ns
  have emit : ComputableInPolyTime (fun p : (Nat × List Nat) × Nat => implication p.1.1 p.2)
      (encPair arg N) R := implication_poly.comp ((fst arg N).fst'.prod (snd arg N))
  exact mapWithInput (f := fun (p : Nat × List Nat) u => implication p.1 u) (snd U Ns) emit

private theorem step_poly : ComputableInPolyTime step U R := by
  let old := prefix_poly.comp unary_to_binary
  let g := gate_poly.comp unary_to_binary
  let new := prefix_poly.comp (unary_to_binary.comp (unary_add' id' (const 1)))
  exact cons' (ListTable.signed_opposite_poly.comp old)
    (cons' (ListTable.signed_opposite_poly.comp g) (cons' new (const [])))

theorem core_poly : ComputableInPolyTime core G C := by
  let q := encPair G U
  let i := snd G U
  have group : ComputableInPolyTime (fun p : Groups × Nat => groupAt p.1 p.2) q Ns :=
    listGetDWithInput (fst G U) i ([] : List Nat)
  let rows := gate_rows_poly.comp (i.prod group)
  let chain := cons' (step_poly.comp i) (const ([] : CNF Nat))
  let emit := listAppend' rows chain
  have indices := unary_range' (length_list Ns)
  exact cons' (const [chainLit 0]) (flatMapWithInput (f := fun (gs : Groups) i => gateRows i (groupAt gs i) ++ [step i]) indices emit)

theorem blocked_poly : ComputableInPolyTime blocked G C := by
  have l := ListTable.signed_opposite_poly.comp (prefix_poly.comp (unary_to_binary.comp (length_list Ns)))
  exact listAppend' core_poly (cons' (cons' l (const [])) (const []))

def externalPins (names : List Nat) : Clause Nat := names.dedup.map input

theorem external_pins_geometry (names : List Nat) : external (externalPins names) := by
  intro l used
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp used
  exact ⟨u,rfl⟩

theorem external_pins_distinct (names : List Nat) : ((externalPins names).map Prod.fst).Nodup := by
  exact external_distinct ((List.nodup_dedup _).map input_injective) (external_pins_geometry names)

theorem external_pins_card (names : List Nat) : (externalPins names).toFinset.card = names.toFinset.card := by
  rw [externalPins,List.toFinset_card_of_nodup ((List.nodup_dedup _).map input_injective),List.length_map,
    ← List.toFinset_card_of_nodup (List.nodup_dedup _),List.toFinset_dedup]

theorem check_external_iff {gs : Groups} {names : List Nat} :
    check gs (externalPins names) = true ↔ ∀ g ∈ gs, ∃ u ∈ g,u ∈ names := by
  rw [check_iff]
  have members (u : Nat) : input u ∈ externalPins names ↔ u ∈ names := by
    simp only [externalPins,List.mem_map,List.mem_dedup,input_injective.eq_iff,exists_eq_right]
  simp only [members]

theorem external_pins_poly : ComputableInPolyTime externalPins Ns R :=
  (map input_poly).comp (AutarkyProfile.dedup_poly N)

abbrev CertifiedInput := CNF Nat × (Groups × List Nat)
abbrev encCertifiedInput := encPair C (encPair G Ns)

def guarded (q : CertifiedInput) : Option Bool :=
  if q.1 == blocked q.2.1 then some (check q.2.1 (externalPins q.2.2)) else none

theorem guarded_exact (q : CertifiedInput) {answer : Bool} (used : guarded q = some answer) :
    Probe.scan 0 (q.1.restrictList (externalPins q.2.2)) = answer := by
  unfold guarded at used
  split at used
  · rename_i pass
    rw [beq_iff_eq.mp pass,scan_exact (external_pins_geometry _) (external_pins_distinct _)]
    exact Option.some.inj used
  · contradiction

theorem guarded_sat (q : CertifiedInput) {answer : Bool} (used : guarded q = some answer) :
    (q.1.restrictList (externalPins q.2.2)).Satisfiable ↔ answer = false := by
  constructor
  · intro yes
    apply Bool.eq_false_iff.mpr
    intro conflict
    exact Probe.scan_sound ((guarded_exact q used).trans conflict) yes
  · rintro rfl
    unfold guarded at used
    split at used
    · rename_i pass
      rw [beq_iff_eq.mp pass]
      apply (CNF.satisfiable_restrictList_iff _ (external_pins_distinct _)).mpr
      exact ⟨model q.2.1 (externalPins q.2.2),model_pins (external_pins_geometry _),model_blocked (Option.some.inj used)⟩
    · contradiction

theorem guarded_poly : ComputableInPolyTime guarded encCertifiedInput (encOption B) := by
  let data := snd C (encPair G Ns)
  let gs := data.fst'
  have recognized := beq (fst C (encPair G Ns)) (blocked_poly.comp gs)
  have answer := check_poly.comp (gs.prod (external_pins_poly.comp data.snd'))
  exact recognized.ite ((optionSome B).comp answer) (const none)

def replayGroups : Groups := disjointGroups 3 2
def replayPick : List Nat := [Nat.pair 0 0,Nat.pair 1 0,Nat.pair 2 0]

theorem replay_pins : guarded (blocked replayGroups,replayGroups,replayPick) = some true ∧
    guarded (blocked replayGroups,replayGroups,replayPick.take 2) = some false ∧
    guarded (core replayGroups,replayGroups,replayPick) = none := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Grouped
