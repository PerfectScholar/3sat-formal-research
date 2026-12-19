import ResidualPhaseRelativeBorderNeutralCycleDiscover

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev V := encNat
private abbrev G := encPair V (encPair V V)
private abbrev S := encList G
private abbrev P := encPair S G
private abbrev K := encPair P encUnary
private abbrev I := encPair C S
private abbrev Base := List Gate × Gate

set_option maxHeartbeats 1050000

private theorem jump_poly : ComputableInPolyTime (fun p : Base => jump p.1 p.2) P G := by
  let current := (fst P G).snd'
  let candidate := snd P G
  have leftValue := candidate.fst'
  have rightValue := current.snd'.fst'
  have next := findWithInput (test := fun (p : Base) h => left h == right p.2)
    (fst S G) (beq leftValue rightValue)
  apply (optionElimWithInput (body := fun (_ : Base) g => g) next (snd S G) (snd P G)).of_enc_eq
  intro p
  unfold jump
  cases p.1.find? (fun h => left h == right p.2) <;> rfl

private def advance (p : Base) : Base := (p.1,jump p.1 p.2)

private theorem advance_iterate (p : Base) (n : Nat) :
    advance^[n] p=(p.1,(jump p.1)^[n] p.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,advance,Function.iterate_succ_apply']

private theorem iterateJump_poly :
    ComputableInPolyTime (fun p : Base × Nat => (jump p.1.1)^[p.2] p.1.2) K G := by
  let state (p : Base × Nat) (_ : Nat) (s : Base) :=
    s.1=p.1.1 ∧ (G s.2).length≤(K p).length
  have poolSize (p : Base × Nat) : (S p.1.1).length≤(K p).length := by
    rw [length_encPair,length_encPair]
    omega
  have initial (p : Base × Nat) : state p 0 p.1 := by
    refine ⟨rfl,?_⟩
    have outer : (K p).length=2*(P p.1).length+1+(encUnary p.2).length := length_encPair p
    have inner : (P p.1).length=2*(S p.1.1).length+1+(G p.1.2).length := length_encPair p.1
    omega
  have next (p : Base × Nat) (n : Nat) (s : Base) (_ : n<p.2) (h : state p n s) :
      state p (n+1) (advance s) := by
    refine ⟨h.1,?_⟩
    change (G (jump s.1 s.2)).length≤(K p).length
    rcases jump_source s.1 s.2 with equal | used
    · rw [equal]
      exact h.2
    · exact (length_le_encList_of_mem G (h.1 ▸ used)).trans (poolSize p)
  have compiled : ComputableInPolyTime advance P P := (fst S G).prod jump_poly
  have iterate := (iterate_spec (snd P encUnary) (fst P encUnary) compiled state initial next
    (size := fun p => 3*(K p).length+1) (((PolyBounded.const 3).mul PolyBounded.self).add (PolyBounded.const 1))
    (fun p _ s _ h => by
      rw [length_encPair,h.1]
      have endBound := h.2
      have leftBound := poolSize p
      omega)).1
  apply ((snd S G).comp iterate).of_enc_eq
  intro p
  change G ((jump p.1.1)^[p.2] p.1.2)=G (advance^[p.2] p.1).2
  rw [advance_iterate]

theorem trace_poly : ComputableInPolyTime (fun p : Base => trace p.1 p.2) P S :=
  mapWithInput (f := fun (p : Base) k => (jump p.1)^[k] p.2)
    (range.comp ((length_list G).comp (fst S G))) iterateJump_poly

theorem pick_poly : ComputableInPolyTime (fun p : CNF Nat × List Gate => pick p.1 p.2) I (encOption G) := by
  let env := fst I G
  let start := snd I G
  have chosen := trace_poly.comp (env.snd'.prod start)
  exact findWithInput (test := fun (p : CNF Nat × List Gate) g => accepts p.1 (trace p.2 g))
    (snd C S) (accepts_poly.comp (env.fst'.prod chosen))

attribute [local irreducible] pick ordered trace TwoTerminal.outsideRows

theorem reorderPrepare_poly : ComputableInPolyTime reorderPrepare C C := by
  let env := fst I G
  let start := snd I G
  have cycle := trace_poly.comp (env.snd'.prod start)
  have names := (map (fst V (encPair V V))).comp cycle
  have erase := TwoTerminal.outsideRows_poly.comp (env.fst'.prod names)
  have decoder := optionElimWithInput
    (body := fun (p : CNF Nat × List Gate) g => TwoTerminal.outsideRows p.1 (inside (trace p.2 g)))
    pick_poly (fst C S) erase
  unfold reorderPrepare
  exact decoder.comp (id'.prod ordered_poly)

theorem reorderSolve_poly : ComputableInPolyTime reorderSolve C (encOption encBool) :=
  NeutralPivot.solve_poly.comp reorderPrepare_poly

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle
