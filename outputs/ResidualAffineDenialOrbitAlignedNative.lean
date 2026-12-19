import ResidualAffineDenialOrbitAligned
import ResidualAffineDenialOrbitNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Aligned

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query Denials SAT)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 17000
set_option maxHeartbeats 3700000
attribute [local irreducible] ComputableInPolyTime

abbrev Tag := Eqn × Denials
abbrev Cache := Equations × List Tag

def tag (base : Equations) (root : Denials) (e : Eqn) : Tag :=
  (e,root.filter (entails base e))

def prepare (q : Query) : Cache := (q.1,q.2.flatten.map (tag q.1 q.2))

def cachedOffer (base : Equations) (ds : Denials) (t : Tag) : Option Denials :=
  let kept := ds.filter fun d => !t.2.contains d
  if kept.length < ds.length ∧ direction (base ++ kept.flatten) t.1 = true then some kept else none

theorem cachedOffer_eq {q : Query} {ds : Denials} (inside : ds ⊆ q.2) (e : Eqn) :
    cachedOffer q.1 ds (tag q.1 q.2 e) = offer q.1 ds e := by
  have keep : (ds.filter fun d => !(tag q.1 q.2 e).2.contains d) = retained q.1 e ds := by
    apply List.filter_congr
    intro d hd
    have evaluated : (tag q.1 q.2 e).2.contains d = entails q.1 e d := by
      apply Bool.eq_iff_iff.mpr
      simp [tag,inside hd]
    exact congrArg Bool.not evaluated
  unfold cachedOffer offer
  dsimp only
  rw [keep]
  rfl

def cachedPick (c : Cache) (ds : Denials) : Option Denials :=
  c.2.findSome? (cachedOffer c.1 ds)

theorem cachedPick_eq {q : Query} {ds : Denials} (inside : ds ⊆ q.2) :
    cachedPick (prepare q) ds = pick (setup q) ds := by
  have on (xs : List Eqn) :
      (xs.map (tag q.1 q.2)).findSome? (cachedOffer q.1 ds) = xs.findSome? (offer q.1 ds) := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons,List.findSome?_cons,cachedOffer_eq inside e,ih]
  exact on _

def cachedTick (c : Cache) (s : State) : State :=
  if s.1 then s else
  match cachedPick c s.2 with
  | none => (true,s.2)
  | some next => (false,next)

theorem cachedTick_eq {q : Query} {s : State} (inside : s.2 ⊆ q.2) :
    cachedTick (prepare q) s = tick (setup q) s := by
  simp only [cachedTick,tick,cachedPick_eq inside]
  cases s.1 <;> cases pick (setup q) s.2 <;> rfl

def cachedSweep (q : Query) : State := (cachedTick (prepare q))^[q.2.length+1] (false,q.2)

theorem cachedSweep_eq (q : Query) : cachedSweep q = sweep (setup q) q.2 := by
  have all (n : Nat) : ((cachedTick (prepare q))^[n] (false,q.2)) =
      ((tick (setup q))^[n] (false,q.2)) ∧ ((tick (setup q))^[n] (false,q.2)).2.Sublist q.2 := by
    induction n with
    | zero => exact ⟨rfl,List.Sublist.refl _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.1,cachedTick_eq ih.2.subset]
      exact ⟨rfl,(tick_sublist _ _).trans ih.2⟩
  exact (all _).1

def reducedFast (q : Query) : Query := (q.1,(cachedSweep q).2)

theorem reducedFast_eq (q : Query) : reducedFast q = reduced q := by
  simp only [reducedFast,reduced,cachedSweep_eq]

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev D := encList G
private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev Q := encPair G D
private abbrev W := encPair B D
private abbrev T := encPair E D
private abbrev K := encPair G (encList T)
private abbrev O := encOption D
private abbrev Outcome := encOption B

private theorem entails_poly : ComputableInPolyTime
    (fun p : Query × Eqn × Equations => entails p.1.1 p.2.1 p.2.2)
    (encPair Q (encPair E G)) B := by
  let p := id' (encIn := encPair Q (encPair E G))
  exact AffineWidthTwo.implies_poly.comp
    ((listAppend' p.fst'.fst' p.snd'.snd').prod p.snd'.fst')

private theorem tag_poly : ComputableInPolyTime (fun p : Query × Eqn => tag p.1.1 p.1.2 p.2)
    (encPair Q E) T := by
  let cfg := fst (encPair Q E) G
  let d := snd (encPair Q E) G
  let marked := entails_poly.comp (cfg.fst'.prod (cfg.snd'.prod d))
  let filter := filterWithInput (test := fun (p : Query × Eqn) d => entails p.1.1 p.2 d)
    (fst Q E).snd' marked
  exact (snd Q E).prod filter

theorem prepare_poly : ComputableInPolyTime prepare Q K :=
  (fst G D).prod (mapWithInput (f := fun (q : Query) e => tag q.1 q.2 e)
    ((flatten E).comp (snd G D)) tag_poly)

private theorem direction_poly : ComputableInPolyTime
    (fun p : Equations × Eqn => direction p.1 p.2) (encPair G E) B := by
  let make := fun {A : Type} {code : A ↪ List Bool} {f : A → Eqn} (r : ComputableInPolyTime f code E)
      (b : Bool) => encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N r) (const b)
  let yes := make (snd G E) true
  let zeroes := (map (make (id' (encIn := E)) false)).comp (fst G E)
  exact XORSAT.computableInPolyTime_solve.comp (cons' yes zeroes)

private theorem cachedOffer_poly : ComputableInPolyTime
    (fun p : Query × Tag => cachedOffer p.1.1 p.1.2 p.2) (encPair Q T) O := by
  let p := id' (encIn := encPair Q T)
  let ctx := fst (encPair Q T) G
  let d := snd (encPair Q T) G
  have reject := bool_not.comp (contains ctx.snd'.snd' d)
  let kept := filterWithInput (test := fun (p : Query × Tag) d => !p.2.2.contains d) p.fst'.snd' reject
  let short := unary_lt' ((length_list G).comp kept) ((length_list G).comp p.fst'.snd')
  let moved := direction_poly.comp
    ((listAppend' p.fst'.fst' ((flatten E).comp kept)).prod p.snd'.fst')
  have both := bool_and' short moved
  exact (both.ite ((optionSome D).comp kept) (const none)).of_enc_eq
    (fun p => by simp only [cachedOffer,Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq])

private theorem cachedPick_poly : ComputableInPolyTime (fun p : Cache × Denials => cachedPick p.1 p.2)
    (encPair K D) O := by
  let ctx := fst (encPair K D) T
  let t := snd (encPair K D) T
  have act := cachedOffer_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod t)
  exact findSome_poly (offer := fun (p : Cache × Denials) t => cachedOffer p.1.1 p.2 t)
    (fst K D).snd' act

private theorem cachedTick_poly : ComputableInPolyTime (fun p : Cache × State => cachedTick p.1 p.2)
    (encPair K W) W := by
  let p := id' (encIn := encPair K W)
  let look := cachedPick_poly.comp (p.fst'.prod p.snd'.snd')
  let stopped := (const (encOut := B) true).prod p.snd'.snd'
  let next := (const (encOut := B) false).prod (snd (encPair K W) D)
  let body := optionElimWithInput (body := fun (_ : Cache × State) ds => (false,ds)) look stopped next
  exact (p.snd'.fst'.ite p.snd' body).of_enc_eq (fun p => by
    dsimp only [Function.comp_apply,cachedTick]
    cases p.2.1 <;> cases cachedPick p.1 p.2.2 <;> rfl)

theorem cachedSweep_poly : ComputableInPolyTime cachedSweep Q W := by
  let fuel := unary_add' ((length_list G).comp (snd G D)) (const 1)
  let begin := (const (encOut := B) false).prod (snd G D)
  refine (iterateWith_spec prepare_poly fuel begin cachedTick_poly (fun q _ s => s.2.Sublist q.2)
    (fun q => List.Sublist.refl q.2) ?_ begin.polyBounded_length ?_).1
  · intro q _ s _ small
    rw [cachedTick_eq small.subset]
    exact (tick_sublist _ _).trans small
  · intro q _ s _ sub
    have count := length_encList_sublist G sub
    change (D s.2).length ≤ (D q.2).length at count
    change (encPair B D s).length ≤ (encPair B D (false,q.2)).length
    simp only [length_encPair,encBool_apply,List.length_singleton]
    omega

theorem reducedFast_poly : ComputableInPolyTime reducedFast Q Q :=
  (fst G D).prod cachedSweep_poly.snd'

/-- Try the smaller query first when the batch changes it, preserving prior decisions. -/
def run (q : Query) : Option Bool :=
  let compact := reducedFast q
  if compact.2.length < q.2.length then
    (AffineDenialOrbit.run compact).orElse fun _ => AffineDenialOrbit.run q
  else AffineDenialOrbit.run q

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) :
    b = true ↔ SAT q := by
  unfold run at hit
  dsimp only at hit
  split at hit
  · cases early : AffineDenialOrbit.run (reducedFast q) with
    | none => exact AffineDenialOrbit.run_exact (by simpa only [early,Option.orElse_none] using hit)
    | some v =>
      have picked : AffineDenialOrbit.run (reducedFast q) = some b := early.trans
        (by simpa only [early,Option.orElse_some] using hit)
      exact (AffineDenialOrbit.run_exact picked).trans
        (by simpa only [reducedFast_eq] using reduced_exact q)
  · exact AffineDenialOrbit.run_exact hit

theorem run_retains {q : Query} {b : Bool} (hit : AffineDenialOrbit.run q = some b) : run q = some b := by
  unfold run
  dsimp only
  split
  · cases early : AffineDenialOrbit.run (reducedFast q) with
    | none => simpa only [early,Option.orElse_none] using hit
    | some v =>
      have compact := (AffineDenialOrbit.run_exact early).trans
        (by simpa only [reducedFast_eq] using reduced_exact q)
      have agree : v = b := Bool.eq_iff_iff.mpr (compact.trans (AffineDenialOrbit.run_exact hit).symm)
      simp only [Option.orElse_some,agree]
  · exact hit

attribute [local irreducible] reducedFast AffineDenialOrbit.run in
theorem run_poly : ComputableInPolyTime run Q Outcome := by
  let original := fst Q Q
  let compact := snd Q Q
  let prime := AffineDenialOrbit.run_poly.comp compact
  let raw := AffineDenialOrbit.run_poly.comp original
  let count := (length_list G).comp (snd G D)
  let short := unary_lt' (count.comp compact) (count.comp original)
  let alternative := optionElimWithInput (body := fun (_ : Query × Query) v => some v)
    prime raw ((optionSome B).comp (snd (encPair Q Q) B))
  refine ((short.ite alternative raw).comp (id'.prod reducedFast_poly)).of_enc_eq ?_
  intro q
  by_cases small : (reducedFast q).2.length < q.2.length
  · simp only [run,Function.comp_apply,decide_eq_true_eq,small,ite_true]
    cases AffineDenialOrbit.run (reducedFast q) <;> rfl
  · simp only [run,Function.comp_apply,decide_eq_true_eq,small,ite_false]

#print axioms cachedOffer_eq
#print axioms cachedSweep_eq
#print axioms prepare_poly
#print axioms cachedSweep_poly
#print axioms reducedFast_poly
#print axioms run_exact
#print axioms run_retains
#print axioms run_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Aligned
