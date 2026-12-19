import ResidualSemanticSupportPrivateWitnessFusionPermutation

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Permutation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Join (Board Satisfiable encBoard encFactor)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBoard
private abbrev L := encList B
private abbrev P := encPair B B
private abbrev D := encPair encUnary B
private abbrev O := encOption B

theorem same_boards_poly :
    ComputableInPolyTime (fun p : Board × Board => sameBoards p.1 p.2) P encBool := by
  let input := listAppend' (fst B B) (snd B B)
  let named := snd P encFactor
  let left := countWithInput (fst P encFactor).fst' named
  let right := countWithInput (fst P encFactor).snd' named
  exact allWithInput input (beq left right)

attribute [local irreducible] sameBoards in
theorem retain_poly :
    ComputableInPolyTime (fun p : Board × List Board => retain p.1 p.2)
      (encPair B L) L := by
  let rest := snd B L
  let fresh := fst B L
  let test := same_boards_poly.comp ((fst (encPair B L) B).fst'.prod (snd (encPair B L) B))
  let present := anyWithInput (test := fun (p : Board × List Board) q => sameBoards p.1 q) rest test
  exact present.ite rest (cons' fresh rest)

attribute [local irreducible] retain in
theorem compact_poly : ComputableInPolyTime compact L L := by
  let state := encPair encBool L
  let move := retain_poly.comp ((snd state B).prod (fst state B).snd')
  have grow : PolyBounded (fun xs => (L xs).length) (fun xs => 2 * (L xs).length + 1) :=
    (PolyBounded.const 2 |>.mul PolyBounded.self).add (PolyBounded.const 1)
  have folded := foldlWith_of_bounded_growth (step := fun (_ : Bool) qs x => retain x qs)
    (const false) (listReverse B) (const []) move grow (by
    intro xs qs x seen
    have bound := length_le_encList_of_mem B (List.mem_reverse.mp seen)
    by_cases h : qs.any (sameBoards x) = true
    · simp [retain, h]
    · rw [retain, ite_eq_right h]
      change (encList B (x :: qs)).length ≤
        (encList B qs).length + (2 * (encList B xs).length + 1)
      simp only [encList_cons, List.length_append, length_frame]
      omega)
  apply folded.of_enc_eq
  intro xs
  simp [compact]

attribute [local irreducible] compact Peak.legal Peak.extend in
theorem prefixes_poly : ComputableInPolyTime prefixes B (encList P) := by
  let candidates := compact_poly.comp Peak.legal_poly
  let input := Peak.extend_poly.comp (snd B B)
  let one := cons' (snd (encPair B B) P) (const [])
  let out := optionElimWithInput (body := fun (_ : Board × Board) p => [p]) input (const []) one
  have entries : ComputableInPolyTime (fun p : Board × Board => (Peak.extend p.2).toList)
      (encPair B B) (encList P) := out.of_enc_eq (fun p => by
    change _ = (encList P) ((Peak.extend p.2).elim [] (fun q => [q]))
    cases Peak.extend p.2 <;> rfl)
  have machine := flatMapWithInput (f := fun (_ : Board) t => (Peak.extend t).toList) candidates entries
  apply machine.of_enc_eq
  intro ts
  change (encList P) ((compact (Peak.legal ts)).filterMap Peak.extend) =
    (encList P) ((compact (Peak.legal ts)).flatMap (fun t => (Peak.extend t).toList))
  congr 1
  induction compact (Peak.legal ts) with
  | nil => rfl
  | cons t rest ih => cases h : Peak.extend t <;> simp [h, ih]

theorem start_poly : ComputableInPolyTime start B (encOption P) :=
  (Peak.least_poly Peak.price_poly).comp prefixes_poly

def enter (cap : Nat) (ts : Board) : Option Board :=
  if Peak.bits ts ≤ cap then
    if (Join.finish ts).isSome then some ts
    else (start ts).bind (fun p => if Peak.price p ≤ cap then some p.2 else none)
  else none

theorem enter_exact {cap : Nat} {ts us : Board} (hit : enter cap ts = some us) :
    (Satisfiable us ↔ Satisfiable ts) ∧ Peak.bits us ≤ cap := by
  by_cases fit : Peak.bits ts ≤ cap
  · by_cases done : (Join.finish ts).isSome = true
    · have same : ts = us := by simpa [enter, fit, done] using hit
      subst us
      exact ⟨Iff.rfl, fit⟩
    · obtain ⟨p, found, allowed⟩ := Option.bind_eq_some_iff.mp (by simpa [enter, fit, done] using hit)
      by_cases small : Peak.price p ≤ cap
      · have same : p.2 = us := by simpa [small] using allowed
        exact same ▸ ⟨start_exact found, (Nat.le_max_right ..).trans small⟩
      · simp [small] at allowed
  · simp [enter, fit] at hit

attribute [local irreducible] Join.finish start Peak.price Peak.bits in
theorem enter_poly : ComputableInPolyTime (fun p : Nat × Board => enter p.1 p.2) D O := by
  let root := snd encUnary B
  let cap := fst encUnary B
  let fits := unary_le' (Peak.bits_poly.comp root) cap
  let done := optionIsSome (Join.finish_poly.comp root)
  let plan := start_poly.comp root
  let choice := snd D P
  let within := unary_le' (Peak.price_poly.comp choice) (fst D P).fst'
  let accept := (optionSome B).comp choice.snd'
  let evaluate := optionElimWithInput (body := fun (p : Nat × Board) q =>
      if decide (Peak.price q ≤ p.1) then some q.2 else none)
    plan (const none) (within.ite accept (const none))
  let machine := fits.ite (done.ite ((optionSome B).comp root) evaluate) (const none)
  apply machine.of_enc_eq
  intro p
  by_cases h : Peak.bits p.2 ≤ p.1
  · by_cases done : (Join.finish p.2).isSome = true
    · simp [enter, h, done, Function.comp_apply]
    · cases picked : start p.2 with
      | none => simp [enter, h, done, picked, Function.comp_apply]
      | some q =>
        by_cases fits : Peak.price q ≤ p.1 <;> simp [enter, h, done, picked, fits, Function.comp_apply]
  · simp [enter, h, Function.comp_apply]

def solveWithin (cap : Nat) (ts : Board) : Option Bool :=
  (enter cap ts).bind fun t => Join.finish (Peak.runWithin cap t)

theorem solve_within_exact {cap : Nat} {ts : Board} {b : Bool} (found : solveWithin cap ts = some b) :
    b = true ↔ Satisfiable ts := by
  obtain ⟨u, entered, done⟩ := Option.bind_eq_some_iff.mp found
  exact (Join.finish_exact done).trans ((Peak.run_exact cap u).trans (enter_exact entered).1)

attribute [local irreducible] enter Join.finish Peak.runWithin in
theorem solve_within_poly :
    ComputableInPolyTime (fun p : Nat × Board => solveWithin p.1 p.2) D (encOption encBool) := by
  let carry := (fst D B).fst'.prod (snd D B)
  let finish := Join.finish_poly.comp (Peak.run_within_poly.comp carry)
  have machine := optionElimWithInput (body := fun (p : Nat × Board) t =>
      Join.finish (Peak.runWithin p.1 t)) enter_poly (const none) finish
  apply machine.of_enc_eq
  intro p
  cases h : enter p.1 p.2 <;> simp [solveWithin, h]

def raw (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then
    let root := Sparse.run (Join.fromCNF f)
    solveWithin (2 * Peak.bits root) root
  else some false

theorem raw_exact {f : CNF Nat} {b : Bool} (hit : raw f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · have width := (width_iff _).mp narrow
    have done : solveWithin (2 * Peak.bits (Sparse.run (Join.fromCNF f)))
        (Sparse.run (Join.fromCNF f)) = some b := by simpa [raw, narrow] using hit
    exact (solve_within_exact done).trans ((Sparse.run_exact _).trans
      ((exists_congr (Join.from_cnf_exact width)).trans (and_iff_right width).symm))
  · rw [raw, ite_eq_right narrow] at hit
    cases Option.some.inj hit
    exact ⟨fun h => Bool.noConfusion h, fun h => (narrow ((width_iff _).mpr h.1)).elim⟩

attribute [local irreducible] solveWithin Sparse.run Join.fromCNF Peak.bits in
theorem raw_poly : ComputableInPolyTime raw encCNF (encOption encBool) := by
  let budget := unary_mul' (const 2) Peak.bits_poly
  let compute := solve_within_poly.comp (budget.prod (id' (encIn := B)))
  unfold raw
  exact width_poly.ite (compute.comp (Sparse.run_poly.comp Join.from_cnf_poly)) (const (some false))

def attempt (s k : Nat) (f : CNF Nat) : Option Bool :=
  (raw f).orElse (fun _ => Peak.attempt s k f)

theorem attempt_exact {s k : Nat} {f : CNF Nat} {b : Bool} (hit : attempt s k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : raw f with
  | none => exact Peak.attempt_exact (by simpa [attempt, h] using hit)
  | some r => exact raw_exact (h.trans (by simpa [attempt, h] using hit))

theorem attempt_preserves {s k : Nat} {f : CNF Nat} {b : Bool} (old : Peak.attempt s k f = some b) :
    attempt s k f = some b := by
  cases fresh : raw f with
  | none => simp [attempt, fresh, old]
  | some r =>
    have same : r = b := Bool.eq_iff_iff.mpr ((raw_exact fresh).trans (Peak.attempt_exact old).symm)
    simp [attempt, fresh, same]

attribute [local irreducible] raw Peak.attempt in
theorem attempt_poly (s k : Nat) : ComputableInPolyTime (attempt s k) encCNF (encOption encBool) := by
  let sure := (optionSome encBool).comp (snd encCNF encBool)
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) v => some v)
    raw_poly (Peak.attempt_poly s k) sure
  apply machine.of_enc_eq
  intro f
  cases h : raw f <;> simp [attempt, h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Permutation
