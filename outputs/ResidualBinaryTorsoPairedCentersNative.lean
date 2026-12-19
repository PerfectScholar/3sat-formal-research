import ResidualBinaryTorsoPairedCenters

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.PairedCenters

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev L := encPair N B
private abbrev R := encList L

theorem flip_poly : ComputableInPolyTime Symmetric.flipped R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

theorem reinforce_poly : ComputableInPolyTime reinforce Q Q := by
  have appendPair : ComputableInPolyTime (fun p : CNF Nat => p ++ p.map Symmetric.flipped) C C :=
    listAppend' id' (map flip_poly)
  have body := listAppend' (fst C E) (appendPair.comp TwinCenters.wires_poly)
  exact (body.prod (snd C E)).of_enc_eq (fun q => congrArg Q (Prod.ext (List.append_assoc ..) rfl))

attribute [local irreducible] reinforce TwinCenters.center ComputableInPolyTime encPair encList in
theorem center_query_poly : ComputableInPolyTime centerQuery Q Q := by
  have next : ComputableInPolyTime (fun h : Nat => (h,h+1)) N E :=
    (id' (encIn := N)).prod (binary_add' id' (const 1))
  have pins : ComputableInPolyTime (fun q => (TwinCenters.center q,TwinCenters.center q+1)) Q E :=
    next.comp TwinCenters.center_poly
  exact reinforce_poly.fst'.prod pins

end CanonicalResidual.BinaryTorsoPath.TwoCut.PairedCenters

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedSharing (Form)
open CanonicalResidual.BinaryTorsoPath

private theorem signed_closed (f : Form) : TwoCut.Symmetric.closed (cnf f) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨t,ht,used⟩ := List.mem_flatMap.mp hr
  apply List.contains_iff_mem.mpr
  apply List.mem_flatMap.mpr
  refine ⟨t,ht,?_⟩
  simp only [signedRows,List.mem_cons,List.not_mem_nil,or_false] at used ⊢
  rcases used with rfl | rfl
  · exact .inr rfl
  · exact .inl rfl

def pairedGuardQuery (p : Located) : TwoCut.Query := TwoCut.PairedCenters.centerQuery (TwoCut.Guards.attach (asQuery p) true)

theorem paired_guard_query_poly :
    ComputableInPolyTime pairedGuardQuery encoding (encPair encCNF (encPair encNat encNat)) :=
  TwoCut.PairedCenters.center_query_poly.comp
    (TwoCut.Guards.attach_poly.comp (asQuery_poly.prod (const true (encOut := encBool))))

theorem source_guard_closed (p : Located) : TwoCut.Symmetric.closed (guarded p true) = true :=
  TwoCut.PairedCenters.closed_append (signed_closed _) (TwoCut.Guards.screen_closed _ true)

theorem paired_guard_closed (p : Located) : TwoCut.Symmetric.closed (pairedGuardQuery p).1 = true :=
  TwoCut.PairedCenters.closed_reinforce _ (source_guard_closed p)

theorem opposite_paired_center_profile (p : Located) (b : TwoCut.Bits) :
    TwoCut.admits (pairedGuardQuery p) b ↔ b.1 ≠ b.2 ∧ Pinned (regionQuery p) := by
  rw [pairedGuardQuery,TwoCut.PairedCenters.center_profile]
  change (if b.1 = b.2 then (guarded p true).eval (fun _ => !b.1) = true else (guarded p true).Satisfiable) ↔ _
  have noConstant (v : Bool) : (guarded p true).eval (fun _ => v) ≠ true := by
    intro yes
    have both : ((asQuery p).1.eval (fun _ => v) &&
        (TwoCut.Guards.screen (asQuery p).2 true).eval (fun _ => v)) = true := by
      simpa only [guarded,TwoCut.Guards.attach,CNF.eval_append] using yes
    have no : (v ^^ v) = true := (TwoCut.Guards.screen_exact ..).mp (Bool.and_eq_true_iff.mp both).2
    cases v <;> cases no
  by_cases same : b.1 = b.2 <;> simp [same,noConstant,different_guard_sat]

def onceProfile (p : Located) : TwoCut.Profile :=
  let reply := Articulation.Contraction.Sweep.solve (guarded p true)
  ((some false,reply),(reply,some false))

theorem once_profile_exact (p : Located) (b : TwoCut.Bits) {a : Bool}
    (hit : TwoCut.valueAt b (onceProfile p) = some a) : a = true ↔ TwoCut.admits (pairedGuardQuery p) b := by
  rw [opposite_paired_center_profile]
  obtain ⟨x,y⟩ := b
  cases x <;> cases y
  · have zero : false = a := Option.some.inj hit
    simp [← zero]
  · exact (Articulation.Contraction.Sweep.solve_exact hit).trans (by simp [different_guard_sat])
  · exact (Articulation.Contraction.Sweep.solve_exact hit).trans (by simp [different_guard_sat])
  · have zero : false = a := Option.some.inj hit
    simp [← zero]

theorem once_profile_poly :
    ComputableInPolyTime onceProfile encoding
      (encPair (encPair (encOption encBool) (encOption encBool)) (encPair (encOption encBool) (encOption encBool))) := by
  let O := encOption encBool
  let no := const (some false) (encIn := O) (encOut := O)
  let pack := (no.prod (id' (encIn := O))).prod ((id' (encIn := O)).prod no)
  exact pack.comp (Articulation.Contraction.Sweep.solve_poly.comp (guarded_poly true))

theorem P_eq_NP_of_one_paired_center_cell_solver (answer : TwoCut.Query → Bool)
    (cost : ComputableInPolyTime answer (encPair encCNF (encPair encNat encNat)) encBool)
    (correct : ∀ p, Admissible p →
      (answer (pairedGuardQuery p) = true ↔ TwoCut.admits (pairedGuardQuery p) (false,true)))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (0+2)
  have decides : NAEEUThreeSAT ∈ P encCNF := by
    refine ⟨fun f => answer (pairedGuardQuery (image g f)),
      cost.comp (paired_guard_query_poly.comp (image_poly g)),?_⟩
    intro f
    have pin : TwoCut.admits (pairedGuardQuery (image g f)) (false,true) ↔ Pinned (regionQuery (image g f)) := by
      simpa using opposite_paired_center_profile (image g f) (false,true)
    exact ((correct _ (image_promise g f)).trans (pin.trans (image_exact g f))).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P decides enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
