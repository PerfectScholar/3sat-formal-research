import ResidualCyclicWindowRelativeBinarySeparatorRankTripleRepeat
import ResidualCyclicWindowRelativeBinarySeparatorRankTripleEvidenceNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleRepeat

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TernaryMixedRelation (points encTable)
open TripleBatch (Group Request Ports erased)
open TripleLift (Prepared assembly chooseNames_data)
open TernaryMixedRelation.Lift (Naming encNaming)
open BinaryTorsoPath.Mixed (orElse_poly orElse_sound)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open AffineFrameConsequences (hull hull_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxRecDepth 14500
set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev O := encOption B
private abbrev OS := encOption S
private abbrev Ns := encList N
private abbrev D := encPair Ns (encPair encTable encTable)
private abbrev Ds := encList D
private abbrev P := encPair N (encPair N N)
private abbrev Q := encPair S P
private abbrev U := encPair Ds (encPair encUnary S)
private abbrev J := encOption U
private abbrev A := encPair Ds S
private abbrev H := encPair S S
private abbrev T := encPair B S
private abbrev X := encPair S T
private abbrev R := BatchBinary.encRow

attribute [local irreducible] TripleBatch.reports TripleEvidence.live TripleEvidence.assemble in
private theorem prepare_poly (cap : Nat) : ComputableInPolyTime (TripleEvidence.prepare cap) Q J := by
  let p := fst Q Ds
  let gs := snd Q Ds
  let arg := p.snd'.prod (gs.prod (TripleEvidence.live_poly.comp gs))
  exact (TripleEvidence.assemble_poly.comp arg).comp (id'.prod (TripleBatch.reports_poly cap))

attribute [local irreducible] TripleEvidence.prepare TripleBatch.replace in
theorem around_poly (cap : Nat) : ComputableInPolyTime (around cap) Q OS := by
  let ctx := fst Q U
  let pick := snd Q U
  have a : ComputableInPolyTime (fun p : Request × Prepared => assembly p.2) (encPair Q U) A :=
    pick.fst'.prod pick.snd'.snd'
  exact optionMapWithInput (f := fun (q : Request) out => TripleBatch.replace q.1 (assembly out))
    (prepare_poly cap) (TripleBatch.replace_poly.comp (ctx.fst'.prod a))

attribute [local irreducible] around candidates in
theorem pick_poly (cap : Nat) : ComputableInPolyTime (pick cap) S OS :=
  findSome_poly (offer := fun (s : State) p => around cap (s,p))
    (TripleBatch.Geometry.candidates_poly.comp candidates_poly) (around_poly cap)

attribute [local irreducible] JointSaturation.next pick in
private theorem next_poly (cap : Nat) :
    ComputableInPolyTime (fun q : State × State => next cap q.1 q.2) H OS := by
  let method := optionElimWithInput (body := fun (_ : State × State) t => some t)
    (JointSaturation.next_poly cap) ((pick_poly cap).comp (snd S S)) ((optionSome S).comp (snd H S))
  exact method.of_enc_eq (fun q => by
    unfold next
    cases JointSaturation.next cap q.1 q.2 <;> simp)

attribute [local irreducible] next in
private theorem tick_poly (cap : Nat) :
    ComputableInPolyTime (fun q : State × Saturation.Snapshot => tick cap q.1 q.2) X T := by
  let status := snd S T
  let candidate := (next_poly cap).comp ((fst S T).prod status.snd')
  let stopped := (const true (encOut := B)).prod status.snd'
  let updated := (const false (encOut := B)).prod (snd X S)
  let apply_ := optionElimWithInput (body := fun (_ : State × Saturation.Snapshot) t => (false,t))
    candidate stopped updated
  exact status.fst'.ite status apply_

private def labelBits (s : State) : Nat := (Ns (candidates s)).length

private theorem labelBits_poly : PolyBounded (fun s : State => (S s).length) labelBits :=
  candidates_poly.polyBounded_length

private theorem label_le {s : State} {n : Nat} (used : n ∈ candidates s) : (N n).length ≤ labelBits s :=
  SizedListEncoding.length_elem_le (encA := N) (encL := Ns) _ _ used

private def messageInputBound (s : State) : Nat := 26 * labelBits s + 13 + (encTable points).length

private theorem messageInputBound_poly : PolyBounded (fun s : State => (S s).length) messageInputBound :=
  ((PolyBounded.const 26).mul labelBits_poly).add (PolyBounded.const 13) |>.add (PolyBounded.const _)

private theorem message_input {s : State} {w : Naming} {gs : List Group}
    (h₀ : w.1.1 ∈ candidates s) (h₁ : w.1.2.1 ∈ candidates s) (h₂ : w.1.2.2 ∈ candidates s)
    (left : w.2.1 ∈ candidates s) (right : w.2.2 ∈ candidates s) :
    (encPair encNaming encTable (w,TripleEvidence.live gs)).length ≤ messageInputBound s := by
  have sub : (TripleEvidence.live gs).Sublist points := by
    unfold TripleEvidence.live
    exact (List.filter_sublist.map Prod.fst).trans (by simp [TripleBatch.joined,List.map_map,Function.comp_def])
  have table := length_encList_sublist TernaryMixedRelation.encPoint sub
  have a : (encNat w.1.1).length ≤ labelBits s := label_le h₀
  have b : (encNat w.1.2.1).length ≤ labelBits s := label_le h₁
  have c : (encNat w.1.2.2).length ≤ labelBits s := label_le h₂
  have d : (encNat w.2.1).length ≤ labelBits s := label_le left
  have e : (encNat w.2.2).length ≤ labelBits s := label_le right
  change (encTable (TripleEvidence.live gs)).length ≤ (encTable points).length at table
  simp only [encNaming,length_encPair]
  change _ ≤ 26 * labelBits s + 13 + (encTable points).length
  omega

private theorem replace_size (s : State) (out : Prepared) :
    (S (TripleBatch.replace s (assembly out))).length ≤ (S s).length + (S out.2.2).length := by
  have aff : (G (restAffine s (erased out.1))).length ≤ (G s.1).length :=
    length_encList_sublist AffineRows.encEqn List.filter_sublist
  have body : (F (TwoTerminal.outsideRows s.2 (erased out.1))).length ≤ (F s.2).length :=
    length_encList_sublist R List.filter_sublist
  have a (l r : XORSAT.System) : (G (l ++ r)).length = (G l).length + (G r).length := by
    change (encList AffineRows.encEqn (l ++ r)).length = _
    rw [encList_append,List.length_append]
    rfl
  have f (l r : CNF Nat) : (F (l ++ r)).length = (F l).length + (F r).length := by
    change (encList R (l ++ r)).length = _
    rw [encList_append,List.length_append]
    rfl
  simp only [TripleBatch.replace,assembly,S,length_encPair,a,f]
  omega

private theorem pick_growth {cap : Nat} {start cur t : State} {c d : Nat}
    (compiler : ∀ q : Naming × TernaryMixedRelation.Table,
      (encPair encUnary S (TernaryMixedRelation.Lift.compile q.1 q.2)).length ≤
        c * ((encPair encNaming encTable q).length + 1) ^ d)
    (oldNames : candidates cur ⊆ candidates start) (hit : pick cap cur = some t) :
    (S t).length ≤ (S cur).length + c * (messageInputBound start + 1) ^ d := by
  obtain ⟨p,used,atCut⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨out,ready,rfl⟩ := Option.map_eq_some_iff.mp atCut
  let gs := TripleBatch.reports cap (cur,p)
  have issued : TripleEvidence.assemble p gs (TripleEvidence.live gs) = some out := ready
  obtain ⟨chosen,w,picked,summary⟩ := TripleEvidence.assemble_data issued
  obtain ⟨eq,_,left,right,_⟩ := chooseNames_data (List.nodup_dedup _) picked
  have keep : AffineScopedShortening.labels p ⊆ candidates cur := ports_active used
  have valid : TripleBatch.Valid (cur,p) out.1 := by
    rw [chosen]
    exact fun g hg => TripleBatch.reports_valid cap (cur,p) g ((TripleEvidence.selected_sublist gs).subset hg)
  have onPort (v : Nat) (hv : v ∈ AffineScopedShortening.labels w.1) : v ∈ candidates start := oldNames (keep (eq ▸ hv))
  have onAux (v : Nat) (hv : v ∈ erased out.1) : v ∈ candidates start :=
    oldNames (erased_active valid hv)
  have size := message_input (gs := gs) (onPort _ (by simp [AffineScopedShortening.labels]))
    (onPort _ (by simp [AffineScopedShortening.labels])) (onPort _ (by simp [AffineScopedShortening.labels]))
    (onAux _ (List.mem_dedup.mp left)) (onAux _ (List.mem_dedup.mp right))
  have data : (S out.2.2).length ≤ c * (messageInputBound start + 1) ^ d := by
    rw [summary]
    have cost := compiler (w,TripleEvidence.live gs)
    change (encPair encUnary S (TernaryMixedRelation.Lift.compile w (TripleEvidence.live gs))).length ≤ _ at cost
    have small := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) d)
    rw [length_encPair] at cost
    omega
  exact (replace_size cur out).trans (Nat.add_le_add_left data _)

private theorem tick_bound {cap : Nat} {start : State} {status : Saturation.Snapshot} {c d : Nat}
    (compiler : ∀ q : Naming × TernaryMixedRelation.Table,
      (encPair encUnary S (TernaryMixedRelation.Lift.compile q.1 q.2)).length ≤
        c * ((encPair encNaming encTable q).length + 1) ^ d)
    (oldNames : candidates status.2 ⊆ candidates start) :
    candidates (tick cap start status).2 ⊆ candidates start ∧
      (S (tick cap start status).2).length ≤ (S status.2).length +
        (JointSaturation.growth start + c * (messageInputBound start + 1) ^ d) := by
  rcases status with ⟨done,cur⟩
  cases done with
  | true => exact ⟨oldNames,Nat.le_add_right _ _⟩
  | false =>
    cases h : next cap start cur with
    | none => simpa [tick,h] using And.intro oldNames (Nat.le_add_right (S cur).length
        (JointSaturation.growth start + c * (messageInputBound start + 1) ^ d))
    | some t =>
      have remain : candidates t ⊆ candidates start := fun _ used => oldNames ((next_progress h).names used)
      have size : (S t).length ≤ (S cur).length +
          (JointSaturation.growth start + c * (messageInputBound start + 1) ^ d) := by
        cases j : JointSaturation.next cap start cur with
        | some u =>
          have eq : u = t := by simpa [next,j] using h
          subst t
          exact (JointSaturation.next_growth j).trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
        | none =>
          have picked : pick cap cur = some t := by simpa [next,j] using h
          exact (pick_growth compiler oldNames picked).trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)
      simpa [tick,h] using And.intro remain size

attribute [local irreducible] tick candidates in
theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) S S := by
  obtain ⟨c,d,compiler⟩ := TernaryMixedRelation.Lift.compile_poly.polyBounded_length.exists_le
  let budget := fun s : State => JointSaturation.growth s + c * (messageInputBound s + 1) ^ d
  have bnd : PolyBounded (fun s : State => (S s).length) budget :=
    JointSaturation.growth_bound.add ((PolyBounded.const c).mul ((messageInputBound_poly.add (PolyBounded.const 1)).pow d))
  let size := fun s : State => 3 + (S s).length + labelBits s * budget s
  have sizePoly : PolyBounded (fun s : State => (S s).length) size :=
    ((PolyBounded.const 3).add PolyBounded.self).add (labelBits_poly.mul bnd)
  let invariant (s : State) (consumed : List Nat) (status : Saturation.Snapshot) :=
    candidates status.2 ⊆ candidates s ∧ (S status.2).length ≤ (S s).length + consumed.length * budget s
  let init := (const false (encOut := B)).prod (id' (encIn := S))
  have loop := foldlWith_spec (step := fun s status (_ : Nat) => tick cap s status)
    (id' (encIn := S)) candidates_poly init ((tick_poly cap).comp (fst X N))
    invariant (by intro s; exact ⟨fun _ h => h,by simp⟩)
    (by
      intro s consumed status value _ old
      obtain ⟨incl,h⟩ := tick_bound (cap := cap) compiler old.1
      refine ⟨incl,?_⟩
      have bound := h.trans (Nat.add_le_add_right old.2 (budget s))
      simpa only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using bound)
    sizePoly (by
      intro s consumed status prefixOK good
      have l := prefixOK.length_le.trans (SizedListEncoding.length_le (encA := N) (encL := Ns) (candidates s))
      have bound := good.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (budget s) l) _)
      change (S status.2).length ≤ (S s).length + labelBits s * budget s at bound
      simp only [S,length_encPair] at bound
      simp only [size,S,length_encPair,encBool_apply,List.length_singleton]
      omega)
  exact loop.1.snd'

def finish (cap : Nat) (s : State) : Option Bool :=
  let t := run cap s
  ComponentRank.solveParts cap t (hull t.2)

theorem finish_exact {cap : Nat} {s : State} {b : Bool} (width : Small s.2)
    (hit : finish cap s = some b) : b = true ↔ Satisfiable s := by
  let t := run cap s
  change ComponentRank.solveParts cap t (hull t.2) = some b at hit
  have facts := run_sat_width cap s
  exact (ComponentRank.solveParts_exact (fun _ => AffineFrameConsequences.hull_holds (facts.2 width)) hit).trans facts.1

attribute [local irreducible] run hull ComponentRank.solveParts in
theorem finish_poly (cap : Nat) : ComputableInPolyTime (finish cap) S O :=
  ((ComponentRank.solveParts_poly cap).comp (id'.prod (hull_poly.comp (snd G F)))).comp (run_poly cap)

def fallback (cap : Nat) (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then finish cap (FrameClosure.closedState s) else none

theorem fallback_exact {cap : Nat} {s : State} {b : Bool} (hit : fallback cap s = some b) :
    b = true ↔ Satisfiable s := by
  unfold fallback at hit
  split at hit
  · rename_i checked
    have narrow : Small s.2 := fun r used => of_decide_eq_true (List.all_eq_true.mp checked r used)
    exact (finish_exact (FrameClosure.closedState_width narrow) hit).trans (FrameClosure.closedState_sat narrow)
  · contradiction

attribute [local irreducible] finish FrameClosure.closedState in
theorem fallback_poly (cap : Nat) : ComputableInPolyTime (fallback cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    ((finish_poly cap).comp FrameClosure.closedState_poly) (const none)

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (TripleEvidence.solveMixed cap s).orElse (fun _ => fallback cap s)

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  orElse_sound (fun _ => TripleEvidence.solveMixed_exact) (fun _ => fallback_exact) hit

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool}
    (prior : TripleEvidence.solveMixed cap s = some b) : solveMixed cap s = some b := by
  simp [solveMixed,prior]

attribute [local irreducible] TripleEvidence.solveMixed fallback in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  orElse_poly (TripleEvidence.solveMixed_poly cap) (fallback_poly cap)

#print axioms pick_poly
#print axioms run_poly
#print axioms finish_exact
#print axioms solveMixed_exact
#print axioms solveMixed_retains
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleRepeat
