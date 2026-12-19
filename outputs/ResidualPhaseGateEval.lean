import ResidualPhaseGateNative

/-! Evaluate all recorded definitions once over an encoded assignment. -/
namespace CanonicalResidual.PhaseJoin.Gate

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryTable (Sample assignment)

abbrev encSample := encList encNat
abbrev encFill := encPair encBindings encSample
abbrev encInput := encPair encNetwork encSample

def write (s : Sample) (v : Nat) (bit : Bool) : Sample :=
  if bit then v :: s else s.filter (· != v)

private theorem assignment_write (s : Sample) (v : Nat) (bit : Bool) :
    assignment (write s v bit) = Function.update (assignment s) v bit := by
  funext w
  by_cases h : w = v
  · subst w
    cases bit <;> simp [write,assignment,List.mem_filter]
  · cases bit <;> simp [write,assignment,List.mem_filter,h]

def applySample (s : Sample) (g : Binding) : Sample := write s g.1 (value g (assignment s))

def fillSample (p : List Binding × Sample) : Sample := p.1.foldl applySample p.2

theorem fillSample_exact (gs : List Binding) (s : Sample) : assignment (fillSample (gs,s)) = fill gs (assignment s) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g rest ih =>
    change assignment (fillSample (rest,applySample s g)) = fill rest (applyBinding (assignment s) g)
    rw [ih,applySample,assignment_write,applyBinding]

private theorem read_poly : ComputableInPolyTime (fun p : Table × (Bool × Bool) => read p.1 p.2.1 p.2.2)
    (encPair encTable encBoolPair) encBool := by
  let table := fst encTable encBoolPair
  let args := snd encTable encBoolPair
  let low := args.snd'.ite table.fst'.snd' table.fst'.fst'
  let high := args.snd'.ite table.snd'.snd' table.snd'.fst'
  exact args.fst'.ite high low

set_option maxHeartbeats 900000 in
private theorem applySample_poly : ComputableInPolyTime (fun p : Sample × Binding => applySample p.1 p.2)
    (encPair encSample encBinding) encSample := by
  let ctx := encPair encSample encBinding
  let s := fst encSample encBinding
  let g := snd encSample encBinding
  let x := contains s g.snd'.fst'.fst'
  let y := contains s g.snd'.fst'.snd'
  have bit := read_poly.comp' (g.snd'.snd'.prod (x.prod y))
  have yes := cons' g.fst' s
  have no : ComputableInPolyTime (fun p : Sample × Binding => p.1.filter (· != p.2.1)) ctx encSample :=
    filterWithInput (test := fun (p : Sample × Binding) v => v != p.2.1) s
      (bool_not.comp (beq (snd ctx encNat) (fst ctx encNat).snd'.fst'))
  exact bit.ite yes no

private theorem write_growth (s : Sample) (g : Binding) :
    (encSample (applySample s g)).length ≤ (encSample s).length + (encBindings [g]).length := by
  unfold applySample write
  split
  · have key : (encNat g.1).length ≤ (encBinding g).length :=
      length_le_encPair_left encNat (encPair encPorts encTable) g
    simp only [encSample,encBindings,encList_cons,encList_nil,List.length_append,List.length_nil,length_frame]
    omega
  · exact (length_encList_sublist encNat List.filter_sublist).trans (Nat.le_add_right ..)

theorem fillSample_native : ComputableInPolyTime fillSample encFill encSample ∧
    ∀ p, (encSample (fillSample p)).length ≤ (encSample p.2).length + (encBindings p.1).length := by
  let list := fst encBindings encSample
  let init := snd encBindings encSample
  let inv (p : List Binding × Sample) (done : List Binding) (s : Sample) :=
    (encSample s).length ≤ (encSample p.2).length + (encBindings done).length
  obtain ⟨poly,final⟩ := foldl_spec (step := applySample) list init applySample_poly inv
    (fun _ => by simp [inv,encBindings]) (fun p done s g _ known => by
      have after := (write_growth s g).trans (Nat.add_le_add_right known _)
      simpa only [inv,encBindings,encList_append,List.length_append,Nat.add_assoc] using after)
    (size := fun p => (encFill p).length) PolyBounded.self (by
      intro p done s isPrefix known
      change done <+: p.1 at isPrefix
      have consumed : (encBindings done).length ≤ (encBindings p.1).length :=
        length_encList_sublist encBinding isPrefix.sublist
      change (encSample s).length ≤ (encSample p.2).length + (encBindings done).length at known
      rw [encFill,length_encPair]
      omega)
  exact ⟨poly,final⟩

def compiledSample (p : Network × Sample) : Bool := eval p.1 (assignment (fillSample (discover p.1,p.2)))

theorem compiledSample_exact (p : Network × Sample) : compiledSample p = true ↔
    ∃ b : Nat → Bool, (∀ v, v ∉ writes (discover p.1) → b v = assignment p.2 v) ∧ eval p.1 b = true := by
  rw [compiledSample,fillSample_exact]
  exact compiled_exact p.1 (assignment p.2)

theorem compiledSample_poly : ComputableInPolyTime compiledSample encInput encBool := by
  let net := fst encNetwork encSample
  let s := snd encNetwork encSample
  exact eval_poly.comp' (net.prod (fillSample_native.1.comp' ((discover_poly.comp net).prod s)))

end CanonicalResidual.PhaseJoin.Gate

#print axioms CanonicalResidual.PhaseJoin.Gate.fillSample_exact
#print axioms CanonicalResidual.PhaseJoin.Gate.fillSample_native
#print axioms CanonicalResidual.PhaseJoin.Gate.compiledSample_exact
#print axioms CanonicalResidual.PhaseJoin.Gate.compiledSample_poly
