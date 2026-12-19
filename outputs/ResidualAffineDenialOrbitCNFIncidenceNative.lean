import ResidualAffineDenialOrbitCNFIncidence
import ResidualAffineDenialOrbitNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.CNFIncidence

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Denials Query)
open AffineCoverSlackHull.Closure.Padding (query query_poly query_sat)
open AffineClauseVolume (opposite)
open AffineClauseLearning (pin)

set_option maxRecDepth 16500
set_option maxHeartbeats 2800000
attribute [local irreducible] ComputableInPolyTime

def touches (v : Nat) (d : Equations) : Bool := d.any fun r => r.vars.contains v

def incident (v : Nat) (ds : Denials) : Denials := (ds.filter (touches v)).dedup

theorem touches_normalized (c : Clause Nat) (v : Nat) :
    touches v (normalized c) = true ↔ ∃ l ∈ c,l.1 = v := by
  simp only [touches,List.any_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨e,he,has⟩
    obtain ⟨l,hl,rfl⟩ := normalized_mem.mp he
    exact ⟨l,hl,by simpa [pin,opposite,eq_comm] using has⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨pin (opposite l),normalized_mem.mpr ⟨l,hl,rfl⟩,by simp [pin,opposite]⟩

theorem active_axis (c : Clause Nat) (v : Nat) :
    Active (axis v) (normalized c) ↔ touches v (normalized c) = true := by
  rw [active_normalized,touches_normalized]
  simp [axis]

theorem resists_iff_degrees (f : CNF Nat) (k : Nat) :
    Resists k (start (query f)).2 ↔ ∀ v ∈ f.vars,k < (incident v (f.map normalized)).length := by
  constructor
  · intro stable v hv
    rw [start_query] at stable
    let removed := incident v (f.map normalized)
    by_contra tooFew
    have short : removed.length ≤ k := by exact Nat.le_of_not_gt tooFew
    have quiet : (zeroRows (unremoved (f.map normalized) removed).flatten).Holds (axis v) := by
      apply (zeroRows_exact ..).mpr
      intro e he
      obtain ⟨d,hd,row⟩ := List.mem_flatten.mp he
      have keeps := List.mem_filter.mp hd
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp keeps.1
      apply Bool.eq_false_iff.mpr
      intro on
      have touched := (active_axis c v).mp ⟨e,row,on⟩
      have gone : normalized c ∈ removed :=
        List.mem_dedup.mpr (List.mem_filter.mpr ⟨keeps.1,touched⟩)
      have hcontains := List.contains_iff_mem.mpr gone
      rw [hcontains] at keeps
      exact Bool.false_ne_true keeps.2
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hv
    have touchesV := (touches_normalized c v).mpr ⟨(v,b),hl,rfl⟩
    exact stable removed short _ quiet ⟨_,List.mem_map_of_mem hc,(active_axis c v).mpr touchesV⟩
  · intro degrees
    apply resists_of_incidence
    intro v hv
    let ds := incident v (f.map normalized)
    refine ⟨ds.toFinset,?_,?_⟩
    · have unique : ds.Nodup := List.nodup_dedup _
      rw [List.toFinset_card_of_nodup unique]
      exact degrees v hv
    · intro d hd
      obtain ⟨mem,on⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hd))
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
      exact ⟨c,hc,rfl,(touches_normalized c v).mp on⟩

def check (p : Nat × CNF Nat) : Bool :=
  let ds := p.2.map normalized
  p.2.distinctVars.all fun v => decide (p.1 < (incident v ds).length)

theorem check_exact (k : Nat) (f : CNF Nat) :
    check (k,f) = true ↔ Resists k (start (query f)).2 := by
  rw [resists_iff_degrees]
  simp [check,List.all_eq_true,CNF.mem_distinctVars]

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev K := encPair N C
private abbrev I := encPair N D
private abbrev O := encOption B

private theorem denials_poly : ComputableInPolyTime (fun f : CNF Nat => f.map normalized) C D :=
  map ((AutarkyProfile.dedup_poly E).comp AffineClauseVolume.deny_poly)

private theorem touches_poly : ComputableInPolyTime (fun p : Nat × Equations => touches p.1 p.2)
    (encPair N G) B := by
  let p := fst (encPair N G) E
  let r := snd (encPair N G) E
  exact anyWithInput (test := fun (p : Nat × Equations) r => r.vars.contains p.1) (snd N G)
    (contains (encAffineEquation_vars_polyTime N r) p.fst')

private theorem incident_poly : ComputableInPolyTime (fun p : Nat × Denials => incident p.1 p.2) I D := by
  let p := fst I G
  let d := snd I G
  let take := filterWithInput (test := fun (p : Nat × Denials) d => touches p.1 d) (snd N D)
    (touches_poly.comp (p.fst'.prod d))
  exact (AutarkyProfile.dedup_poly G).comp take

theorem check_poly : ComputableInPolyTime check K B := by
  let p := fst K N
  let v := snd K N
  let ds := denials_poly.comp p.snd'
  let de := incident_poly.comp (v.prod ds)
  let count := unary_to_binary.comp ((length_list G).comp de)
  exact allWithInput (test := fun (p : Nat × CNF Nat) v =>
      decide (p.1 < (incident v (p.2.map normalized)).length))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd N C))
    (binary_lt' p.fst' count)

private def checkReduced (q : Query) : Option Bool :=
  (AffineCoverMultiplicity.run q).orElse fun _ => AffineCoverPhaseBudget.run q

private theorem checkReduced_poly : ComputableInPolyTime checkReduced Q O := by
  let fast := optionElimWithInput (body := fun (_ : Query) b => some b)
    AffineCoverMultiplicity.run_poly AffineCoverPhaseBudget.run_poly ((optionSome B).comp (snd Q B))
  exact fast.of_enc_eq fun q => by
    unfold checkReduced
    cases AffineCoverMultiplicity.run q <;> rfl

/-- Keep the answer of the orbit route, and skip its Gaussian scan when all degrees exceed two. -/
def runCNF (f : CNF Nat) : Option Bool :=
  if check (2,f) then checkReduced ([],f.map normalized) else run (query f)

theorem runCNF_eq (f : CNF Nat) : runCNF f = run (query f) := by
  unfold runCNF
  split
  · rename_i checkPass
    have stable := (check_exact 2 f).mp checkPass
    simp only [run, reduced_fixed (Nat.le_refl 2) stable,checkReduced]
  · rfl

theorem runCNF_exact {f : CNF Nat} {b : Bool} (hit : runCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  rw [runCNF_eq] at hit
  exact (run_exact hit).trans (query_sat f)

attribute [local irreducible] check checkReduced run in
theorem runCNF_poly : ComputableInPolyTime runCNF C O := by
  let test := check_poly.comp ((const 2).prod (id' (encIn := C)))
  let yes := checkReduced_poly.comp ((const (encOut := G) []).prod denials_poly)
  exact test.ite yes (run_poly.comp query_poly)

#print axioms resists_iff_degrees
#print axioms check_exact
#print axioms check_poly
#print axioms runCNF_eq
#print axioms runCNF_exact
#print axioms runCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.CNFIncidence
