import ResidualOpenTerminalParity
import ResidualAffineSharedEliminationCNF
import ResidualPhaseAffineProjectionNative

/-! Project the recognizable affine core onto the supplied boundary names in bit-polynomial time. -/
namespace CanonicalResidual.OpenTerminalParity

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset BitString
open AffineExpanderChain (Name)
open AffineExpanderChain.SharedTerminal (terminal)

private def hidden (f : XORSAT.System) (keep : List Nat) : List Nat :=
  (XORSAT.labels f).filter fun v => !keep.contains v

private theorem outside_hidden {f : XORSAT.System} {keep : List Nat} {v : Nat} (h : v ∈ keep) :
    v ∉ hidden f keep := by simp [hidden,h]

private theorem hidden_or_kept {f : XORSAT.System} {keep : List Nat} {v : Nat}
    (live : v ∈ XORSAT.labels f) (outside : v ∉ hidden f keep) : v ∈ keep := by
  by_contra absent
  exact outside (List.mem_filter.mpr ⟨live,by simp [absent]⟩)

def summary (p : CNF Nat × List Nat) : XORSAT.System :=
  let extracted := AffineCertificate.extract p.1
  PhaseJoin.AffineRows.project extracted (hidden extracted p.2)

theorem summary_scope {p : CNF Nat × List Nat} {e : AffineEquation Nat} (row : e ∈ summary p) :
    e.vars ⊆ p.2 := by
  intro v hv
  let es := AffineCertificate.extract p.1
  have live := (PhaseJoin.AffineRows.project_board es (hidden es p.2) e row).subset hv
  exact hidden_or_kept live (fun drop => (PhaseJoin.AffineRows.project_omits es _ drop e row) hv)

theorem summary_exact_gates (gs : List AffineCertificate.Gate) (keep : List Nat) (a : Nat → Bool) :
    (summary (gs.flatMap AffineCertificate.rows,keep)).Holds a ↔
      ∃ b, CNF.eval b (gs.flatMap AffineCertificate.rows) = true ∧ ∀ v ∈ keep, b v = a v := by
  let es := AffineCertificate.extract (gs.flatMap AffineCertificate.rows)
  change (PhaseJoin.AffineRows.project es (hidden es keep)).Holds a ↔ _
  rw [PhaseJoin.AffineRows.project_exact]
  constructor
  · rintro ⟨b,agrees,model⟩
    exact ⟨b,(AffineSharedElimination.extract_gate_union gs b).mp model,
      fun v hv => agrees v (outside_hidden hv)⟩
  · rintro ⟨b,model,boundary⟩
    let lift (v : Nat) := if v ∈ hidden es keep then b v else a v
    refine ⟨lift,fun v hv => ite_eq_right hv,?_⟩
    have equations := (AffineSharedElimination.extract_gate_union gs b).mpr model
    intro e he
    have same : e.vars.map lift = e.vars.map b := by
      apply List.map_congr_left
      intro v hv
      by_cases forgotten : v ∈ hidden es keep
      · simp [lift,forgotten]
      · have wanted := hidden_or_kept (XORSAT.mem_labels.mpr ⟨e,he,hv⟩) forgotten
        exact (ite_eq_right forgotten).trans (boundary v wanted).symm
    change (e.vars.map lift).sum = e.rhs
    rw [same]
    exact equations e he

private abbrev G := XORSAT.encoding
private abbrev N := encList encNat
private abbrev P := encPair G N

private theorem hidden_poly : ComputableInPolyTime (fun p : XORSAT.System × List Nat => hidden p.1 p.2) P N := by
  have membership : ComputableInPolyTime (fun q : (XORSAT.System × List Nat) × Nat => q.1.2.contains q.2)
      (encPair P encNat) encBool :=
    ComputableInPolyTime.contains (encA := encNat) (fst P encNat).snd' (snd P encNat)
  have discard : ComputableInPolyTime (fun q : (XORSAT.System × List Nat) × Nat => !(q.1.2.contains q.2))
      (encPair P encNat) encBool := bool_not.comp membership
  have labels : ComputableInPolyTime (fun p : XORSAT.System × List Nat => XORSAT.labels p.1) P N :=
    PhaseJoin.AffineRows.labels_poly.comp (fst G N)
  exact filterWithInput (test := fun (p : XORSAT.System × List Nat) v => !(p.2.contains v)) labels discard

private theorem projectWithNames_poly : ComputableInPolyTime (fun p : XORSAT.System × List Nat =>
    PhaseJoin.AffineRows.project p.1 (hidden p.1 p.2)) P G :=
  PhaseJoin.AffineRows.project_poly.comp ((fst G N).prod hidden_poly)

theorem summary_poly : ComputableInPolyTime summary (encPair encCNF N) G := by
  have packed : ComputableInPolyTime (fun p : CNF Nat × List Nat => (AffineCertificate.extract p.1,p.2))
      (encPair encCNF N) P := (AffineCertificate.extract_poly.comp (fst encCNF N)).prod (snd encCNF N)
  exact (projectWithNames_poly.comp packed).of_enc_eq (fun _ => rfl)

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def boundaryEquation (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V) (closed : V → Bool) : AffineEquation Nat :=
  ⟨boundaryNames enc ends ports,parityOn portsᶜ closed⟩

omit [DecidableEq E] in
theorem boundaryEquation_exact (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V) (closed : V → Bool)
    (a : Nat → Bool) : (boundaryEquation enc ends ports closed).Holds a ↔
      parityOn ports (a ∘ terminal enc ends) = parityOn portsᶜ closed := by
  simp only [boundaryEquation,AffineEquation.Holds,boundaryNames,List.map_map,parityOn_eq_sum,sum_map_toList]

theorem summary_open_terminals (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (ports : Finset V) (closed : V → Bool)
    (connected : (Multigraph.toSimpleGraph ends).Connected) (a : Nat → Bool) :
    (summary (body enc ends ports closed,boundaryNames enc ends ports)).Holds a ↔
      (boundaryEquation enc ends ports closed).Holds a := by
  rw [boundaryEquation_exact,← OpenTerminalParity.project_exact (enc := enc) connected]
  change (summary ((gates enc ends ports closed).flatMap AffineCertificate.rows,boundaryNames enc ends ports)).Holds a ↔ _
  rw [summary_exact_gates]
  simp only [boundaryNames,List.mem_map,mem_toList,Function.comp_apply]
  exact exists_congr (fun b => and_congr_right fun _ => ⟨
    fun h v hv => h _ ⟨v,hv,rfl⟩,
    fun h x ⟨v,hv,eq⟩ => eq ▸ h v hv⟩)

end

end CanonicalResidual.OpenTerminalParity
