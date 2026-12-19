import ResidualTernarySharedControlsNative

/-! Automatically identify rows with the same ordered pair of signed literals. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffinePropagationBarrier (pickLiteral pick_exact pickLiteral_poly)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact legalize_valid legalize_poly)

theorem specialize_lifts (f : Input) (a control : Nat → Bool) :
    (specialize f control).eval a = true ↔
      ∃ privateBits : Row → Bool, ∀ r ∈ f,
        let p := value a r.1
        Gadget p.1 p.2.1 p.2.2 (control r.2.1 ^^ r.2.2) (privateBits r) := by
  rw [specialize_exact]
  constructor
  · classical
    intro all
    have admits (r) (hr : r ∈ f) := (allowed_exact ..).mp (all r hr)
    refine ⟨fun r => if hr : r ∈ f then Classical.choose (admits r hr) else false,?_⟩
    intro r hr
    simpa only [dite_eq_left hr] using Classical.choose_spec (admits r hr)
  · rintro ⟨privateBits,all⟩ r hr
    exact (allowed_exact ..).mpr ⟨privateBits r,all r hr⟩

abbrev Prefix := Literal Nat × Literal Nat

def headPair (t : Triple) : Prefix := (t.1,t.2.1)

def tripleOf (c : Clause Nat) : Triple := (pickLiteral c 0,pickLiteral c 1,pickLiteral c 2)

def keys (ts : List Triple) : List Prefix := (ts.map headPair).dedup

def mark (ks : List Prefix) (t : Triple) : Row := (t,(ks.idxOf (headPair t),false))

def attach (f : CNF Nat) : Input :=
  let ts := f.map tripleOf
  ts.map (mark (keys ts))

private theorem key_mem {ts : List Triple} {t : Triple} (ht : t ∈ ts) : headPair t ∈ keys ts :=
  List.mem_dedup.mpr (List.mem_map_of_mem ht)

private theorem same_key {ts : List Triple} {t u : Triple} (ht : t ∈ ts) (hu : u ∈ ts)
    (same : (mark (keys ts) t).2.1 = (mark (keys ts) u).2.1) : headPair t = headPair u := by
  have first := List.getElem?_idxOf (key_mem ht)
  have second := List.getElem?_idxOf (key_mem hu)
  change (keys ts).idxOf (headPair t) = (keys ts).idxOf (headPair u) at same
  rw [same,second] at first
  exact (Option.some.inj first).symm

theorem attach_safe (f : CNF Nat) : safe (attach f) = true := by
  apply (safe_iff _).mpr
  intro a r hr s hs same left right
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
  have key := same_key ht hu same
  let ks := keys (f.map tripleOf)
  have first : t.1 = u.1 := congrArg (fun p : Prefix => p.1) key
  have second : t.2.1 = u.2.1 := congrArg (fun p : Prefix => p.2) key
  have quiet := same_prefix (mark ks t) (mark ks u) first second rfl
  have clash := (pairRisk_iff (mark ks t) (mark ks u)).mpr ⟨a,left,right⟩
  rw [quiet] at clash
  contradiction

theorem attach_within (f : CNF Nat) {k : Nat} (bound : (keys (f.map tripleOf)).length ≤ k) :
    within k (attach f) = true := by
  apply (within_iff ..).mpr
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact (List.idxOf_lt_length_of_mem (key_mem ht)).trans_le bound

private theorem source_attached (f : CNF Nat) : source (attach f) = f.map (literals ∘ tripleOf) := by
  change ((f.map tripleOf).map (mark (keys (f.map tripleOf)))).map (fun r => literals r.1) = _
  rw [List.map_map,List.map_map]
  rfl

theorem attach_eval (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) (a : Nat → Bool) :
    (source (attach f)).eval a = f.eval a := by
  rw [source_attached]
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,List.forall_mem_map,Function.comp_apply]
  have same (c) (hc : c ∈ f) : (literals (tripleOf c)).eval a = c.eval a := by
    rw [source_eval,pick_exact a (valid c hc).1 (valid c hc).2]
    rfl
  exact ⟨fun h c hc => (same c hc) ▸ h c hc,fun h c hc => (same c hc).symm ▸ h c hc⟩

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool := decideGrouped k (attach (legalize f))

theorem decideCNF_exact (k : Nat) (f : CNF Nat) {b : Bool} (answer : decideCNF k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have local' := decideGrouped_exact k _ answer
  have proj : (source (attach (legalize f))).Satisfiable ↔ (legalize f).Satisfiable :=
    exists_congr fun a => by rw [attach_eval _ (legalize_valid f)]
  exact local'.trans (proj.trans (legalize_exact f))

theorem decideCNF_covers (k : Nat) (f : CNF Nat) (bound : (keys ((legalize f).map tripleOf)).length ≤ k) :
    (decideCNF k f).isSome = true := by
  simp [decideCNF,decideGrouped,attach_safe,attach_within _ bound]

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := BatchBinary.encRow
private abbrev P := encPair L L
private abbrev T := encPair L (encPair L L)
private abbrev TS := encList T
private abbrev KS := encList P

private theorem headPair_poly : ComputableInPolyTime headPair T P :=
  (fst L (encPair L L)).prod (snd L (encPair L L)).fst'

private theorem tripleOf_poly : ComputableInPolyTime tripleOf C T :=
  (pickLiteral_poly 0).prod ((pickLiteral_poly 1).prod (pickLiteral_poly 2))

private theorem keys_poly : ComputableInPolyTime keys TS KS :=
  (AutarkyProfile.dedup_poly P).comp (map headPair_poly)

theorem attach_poly : ComputableInPolyTime attach encCNF encInput := by
  let t := snd KS T
  let index := unary_to_binary.comp (idxOfWithInput (fst KS T) (headPair_poly.comp t))
  have row := t.prod (index.prod (const (encOut := B) false))
  let base := fst (encPair TS KS) T
  let each := row.comp (base.snd'.prod (snd (encPair TS KS) T))
  exact ((mapWithInput (f := fun (p : List Triple × List Prefix) t => mark p.2 t) (fst TS KS) each).comp
    (id'.prod keys_poly)).comp (map tripleOf_poly)

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) encCNF (encOption B) :=
  (decideGrouped_poly k).comp (attach_poly.comp legalize_poly)

namespace Examples

def commonPrefix : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(4,true)]]

def commonName : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(3,true),(4,true)]]

theorem matched : decideCNF 1 commonPrefix = some true ∧
    decideCNF 1 commonName = none ∧ decideCNF 2 commonName = some true := by
  decide +kernel

theorem rejects_units : decideCNF 2 [[(0,true)],[(0,false)]] = some false := by
  decide +kernel

def contextual : Input :=
  [(((0,true),(1,true),(2,true)),(0,false)),
   (((0,true),(3,true),(4,true)),(0,false)),
   (((0,true),(0,true),(0,true)),(0,false))]

theorem context_can_enable_sharing : safe contextual = false ∧
    ∀ a, (source contextual).eval a = true → ∃ control, (specialize contextual control).eval a = true := by
  constructor
  · decide +kernel
  · intro a sat
    have hub : a 0 = true := by
      have unit := (CNF.eval_eq_true_iff ..).mp sat [(0,true),(0,true),(0,true)] (by decide)
      simpa [Clause.eval_cons,Literal.eval] using unit
    refine ⟨fun _ => true,(specialize_exact ..).mpr ?_⟩
    intro r hr
    simp only [contextual,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [allowed,value,Literal.eval,hub]

end Examples

open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords) in
theorem word_count (k : Nat) : (bitWords k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [bitWords,ih,pow_succ]
    omega

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared
