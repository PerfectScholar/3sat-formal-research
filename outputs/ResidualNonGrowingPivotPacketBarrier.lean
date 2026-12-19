import ResidualNonGrowingPivotWideModeGlue
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier

open Cslib.Logic.PL Cslib.Complexity
open TwoShared (arm)

set_option maxHeartbeats 1600000

abbrev Indexed := Clause Nat × Nat

def visible (size : Nat) (l : Lit) : Lit := (size+l.1,l.2)

def triple (r : Clause Nat) : Anchor := ordered (anchor r)

def attach (size : Nat) (p : Indexed) : Edge :=
  let t := triple p.1
  (((p.2,true),visible size t.1),(visible size t.2.1,visible size t.2.2))

def plant (f : CNF Nat) : Bank := f.zipIdx.map (attach f.length)

def raw (f : CNF Nat) : CNF Nat := encode (plant f)

def weightThree (a : Nat → Bool) (t : Anchor) : Nat :=
  weight (t.1.eval a) + weight (t.2.1.eval a) + weight (t.2.2.eval a)

private theorem weight_ordered (a : Nat → Bool) (t : Anchor) :
    weightThree a (ordered t) = weightThree a t := by
  unfold ordered orderPair
  dsimp only
  split <;> dsimp only <;> split <;> dsimp only <;> split <;> simp only [weightThree] <;> omega

private theorem ascending (t : Anchor) (h1 : t.1.1 ≠ t.2.1.1) (h2 : t.1.1 ≠ t.2.2.1)
    (h3 : t.2.1.1 ≠ t.2.2.1) :
    (ordered t).1.1 < (ordered t).2.1.1 ∧ (ordered t).2.1.1 < (ordered t).2.2.1 := by
  unfold ordered orderPair
  dsimp only
  split <;> dsimp only <;> split <;> dsimp only <;> (try split) <;> (try simp only [Prod.fst,Prod.snd] at *) <;> omega

theorem ordered_triple {r : Clause Nat} (h : r.IsExactThreeDistinct) :
    (triple r).1.1 < (triple r).2.1.1 ∧ (triple r).2.1.1 < (triple r).2.2.1 := by
  obtain ⟨p,q,u,rfl,h1,h2,h3⟩ := Clause.isExactThreeDistinct_iff.mp h
  exact ascending (p,q,u) h1 h2 h3

private theorem triple_NAE (a : Nat → Bool) (p q r : Lit) :
    Clause.eval a [p,q,r] = true ∧ Clause.eval (fun v => !a v) [p,q,r] = true ↔
      1 ≤ weightThree a (p,q,r) ∧ weightThree a (p,q,r) ≤ 2 := by
  have flip (l : Lit) : l.eval (fun v => !a v) = !l.eval a := by
    obtain ⟨v,b⟩ := l
    cases b <;> cases h : a v <;> simp [Literal.eval,h]
  cases hp : p.eval a <;> cases hq : q.eval a <;> cases hr : r.eval a <;>
    simp [Clause.eval_cons,flip,weightThree,weight,hp,hq,hr]

private theorem weight_exact {r : Clause Nat} (length : r.length = 3) (a : Nat → Bool) :
    (r.eval a = true ∧ r.eval (fun v => !a v) = true) ↔
      1 ≤ weightThree a (triple r) ∧ weightThree a (triple r) ≤ 2 := by
  obtain ⟨p,q,u,rfl⟩ := List.length_eq_three.mp length
  rw [triple,weight_ordered]
  exact triple_NAE a p q u

private theorem source_eval (f : CNF Nat) (a : Nat → Bool) :
    f.evalNAE a = true ↔ ∀ r ∈ f,r.eval a = true ∧ r.eval (fun v => !a v) = true := by
  simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff]
  exact ⟨fun h r hr => ⟨h.1 r hr,h.2 r hr⟩,fun h => ⟨fun r hr => (h r hr).1,fun r hr => (h r hr).2⟩⟩

private theorem find_index {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) :
    ∃ i : Nat, (r,i) ∈ f.zipIdx := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  exact ⟨i,List.mk_mem_zipIdx_iff_getElem?.mpr hi⟩

private theorem indexed_row {f : CNF Nat} {r : Clause Nat} {i : Nat}
    (h : (r,i) ∈ f.zipIdx) : f[i]?.getD [] = r := by
  rw [List.mk_mem_zipIdx_iff_getElem?.mp h]
  rfl

private theorem visible_eval (m : Nat) (b : Nat → Bool) (l : Lit) :
    (visible m l).eval b = l.eval (fun v => b (m+v)) := rfl

theorem plant_exact (f : CNF Nat) (shape : f.IsExactThreeDistinct) (a : Nat → Bool) :
    (∃ b : Nat → Bool,(∀ v,b (f.length+v) = a v) ∧ (raw f).eval b = true) ↔
      f.evalNAE a = true := by
  rw [source_eval]
  constructor
  · rintro ⟨b,agree,model⟩ r hr
    obtain ⟨i,hi⟩ := find_index hr
    have packetIn : attach f.length (r,i) ∈ plant f := List.mem_map_of_mem hi
    have sat := (encode_exact ..).mp model _ packetIn
    have count := (packet_count ..).mp sat
    have equality : (fun v => b (f.length+v)) = a := funext agree
    have final : weight (Literal.eval b (i,true)) + weightThree a (triple r) = 2 := by
      simp only [attach,visible_eval,equality,weightThree] at count ⊢
      omega
    have limit : weight (Literal.eval b (i,true)) ≤ 1 := by
      cases Literal.eval b (i,true) <;> decide
    exact (weight_exact (shape r hr).1 a).mpr (by omega)
  · intro yes
    let b (v : Nat) := if v < f.length then decide (weightThree a (triple (f[v]?.getD [])) = 1)
      else a (v - f.length)
    have agree (v : Nat) : b (f.length+v) = a v := by simp [b]
    have equality : (fun v => b (f.length+v)) = a := funext agree
    refine ⟨b,agree,(encode_exact ..).mpr ?_⟩
    intro e he
    obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp he
    have live : i < f.length := by simpa using List.snd_lt_of_mem_zipIdx hi
    have inF : r ∈ f := List.fst_mem_of_mem_zipIdx hi
    have within := (weight_exact (shape r inF).1 a).mp (yes r inF)
    have slack : Literal.eval b (i,true) = decide (weightThree a (triple r) = 1) := by
      have value : b i = decide (weightThree a (triple r) = 1) := by
        unfold b
        rw [ite_eq_left live,indexed_row hi]
      simp [Literal.eval,value]
    apply (packet_count ..).mpr
    simp only [attach,slack,visible_eval,equality]
    have total : weight (decide (weightThree a (triple r) = 1)) + weightThree a (triple r) = 2 := by
      by_cases one : weightThree a (triple r) = 1
      · simp [one,weight]
      · have two : weightThree a (triple r) = 2 := by omega
        simp [two,weight]
    change weight (decide (weightThree a (triple r) = 1)) +
      (weight ((triple r).1.eval a) + weight ((triple r).2.1.eval a) +
        weight ((triple r).2.2.eval a)) = 2 at total
    simpa only [Nat.add_assoc] using total

theorem raw_sat (f : CNF Nat) (shape : f.IsExactThreeDistinct) :
    (raw f).Satisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨b,yes⟩
    exact ⟨fun v => b (f.length+v),(plant_exact f shape _).mp ⟨b,fun _ => rfl,yes⟩⟩
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,mod⟩ := (plant_exact f shape a).mpr yes
    exact ⟨b,mod⟩

theorem parity_forgets_source (f : CNF Nat) (a : Nat → Bool) :
    ∃ b : Nat → Bool,(∀ v,b (f.length+v) = a v) ∧ (relaxed (plant f)).Holds b := by
  let aux (t : Anchor) := t.1.eval a + (t.2.1.eval a + t.2.2.eval a)
  let b (v : Nat) := if v < f.length then aux (triple (f[v]?.getD [])) else a (v-f.length)
  have agree (v : Nat) : b (f.length+v) = a v := by simp [b]
  have equality : (fun v => b (f.length+v)) = a := funext agree
  refine ⟨b,agree,(relaxed_exact ..).mpr ?_⟩
  intro e used
  obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp used
  have live : i < f.length := by simpa using List.snd_lt_of_mem_zipIdx hi
  have slack : Literal.eval b (i,true) = aux (triple r) := by
    have value : b i = aux (triple r) := by
      unfold b
      rw [ite_eq_left live,indexed_row hi]
    simp [Literal.eval,value]
  simp only [mode,attach,slack,visible_eval,equality,aux]
  calc
    (triple r).1.eval a + ((triple r).2.1.eval a + (triple r).2.2.eval a) + (triple r).1.eval a =
        ((triple r).1.eval a + (triple r).1.eval a) +
          ((triple r).2.1.eval a + (triple r).2.2.eval a) := by ac_rfl
    _ = _ := by rw [BooleanRing.add_self,zero_add]

private theorem same_self (r : Clause Nat) : sameLiterals r r = true := by
  simp [sameLiterals,List.all_eq_true]

private theorem cover_of_subset {f g : CNF Nat} (h : g ⊆ f) : covered f g = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact List.any_eq_true.mpr ⟨r,h hr,same_self r⟩

private theorem admit {f : CNF Nat} {u x y z : Lit}
    (hu : u.2 = true) (ux : u.1 < x.1) (xy : x.1 < y.1) (yz : y.1 < z.1)
    (contains : packet (u,x,y) z ⊆ f) : ((u,x),(y,z)) ∈ extract f := by
  let r : Clause Nat := [u,x,y]
  let t : Anchor := (u,x,y)
  have rr : r ∈ f := contains (by simp [r,packet,common,mirrored])
  have read : framed (f,r) = (f,t) := by
    simp [framed,r,t,anchor,ordered,orderPair,Nat.le_of_lt ux,Nat.le_of_lt xy]
  have commonIn : covered f (common t) = true :=
    cover_of_subset (fun _ h => contains (List.mem_append_left _ h))
  have armsIn : covered f (other t z) = true :=
    cover_of_subset (fun _ h => contains (List.mem_append_right _ h))
  have basePass : base (f,t) = true := by
    simp [base,t,hu,ux,xy,commonIn]
  have zLive : z ∈ f.flatten := List.mem_flatten.mpr
    ⟨[u,x,z],contains (by simp [packet,common,other,mirrored]),by simp⟩
  have apart : fresh t z = true := by
    have h0 : z.1 ≠ u.1 := (ux.trans (xy.trans yz)).ne'
    have h1 : z.1 ≠ x.1 := (xy.trans yz).ne'
    have h2 : z.1 ≠ y.1 := yz.ne'
    simp [fresh,t,h0,h1,h2]
  have hit : z ∈ tails (f,t) := List.mem_filter.mpr
    ⟨List.mem_dedup.mpr zLive,Bool.and_eq_true_iff.mpr ⟨apart,armsIn⟩⟩
  have found : ((u,x),(y,z)) ∈ discovered (f,t) := List.mem_map.mpr
    ⟨z,List.mem_filter.mpr ⟨hit,decide_eq_true yz⟩,rfl⟩
  have offer : ((u,x),(y,z)) ∈ fromRow (f,r) := by
    unfold fromRow
    rw [read]
    simpa [r,basePass] using found
  exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,rr,offer⟩)

theorem plant_recognized (f : CNF Nat) (shape : f.IsExactThreeDistinct) : plant f ⊆ extract (raw f) := by
  intro e he
  obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp he
  have live : i < f.length := by simpa using List.snd_lt_of_mem_zipIdx hi
  have sorted := ordered_triple (shape r (List.fst_mem_of_mem_zipIdx hi))
  have allRows : arm (attach f.length (r,i)).1 (attach f.length (r,i)).2 ⊆ raw f := by
    intro row hr
    exact List.mem_flatMap.mpr ⟨attach f.length (r,i),List.mem_map_of_mem hi,hr⟩
  apply admit (f := raw f) (show ((i,true) : Lit).2 = true from rfl) _ _ _ allRows
  · change i < f.length + (triple r).1.1
    omega
  · exact Nat.add_lt_add_left sorted.1 _
  · exact Nat.add_lt_add_left sorted.2 _

private theorem arm_shape (u x y z : Lit) (ux : u.1 < x.1) (xy : x.1 < y.1) (yz : y.1 < z.1) :
    (packet (u,x,y) z).IsExactThreeDistinct := by
  intro r hr
  simp only [packet,common,other,mirrored,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Clause.IsExactThreeDistinct,PropagationRepair.opposite,ux.ne,xy.ne,yz.ne,
      (ux.trans xy).ne,(xy.trans yz).ne,(ux.trans (xy.trans yz)).ne]

theorem raw_shape (f : CNF Nat) (shape : f.IsExactThreeDistinct) : (raw f).IsExactThreeDistinct := by
  intro c hc
  obtain ⟨e,he,inside⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨r,i⟩,attached,rfl⟩ := List.mem_map.mp he
  have live : i < f.length := by simpa using List.snd_lt_of_mem_zipIdx attached
  have ordered := ordered_triple (shape r (List.fst_mem_of_mem_zipIdx attached))
  exact arm_shape (i,true) (visible f.length (triple r).1) (visible f.length (triple r).2.1)
    (visible f.length (triple r).2.2) (by simp [visible]; omega)
    (Nat.add_lt_add_left ordered.1 _) (Nat.add_lt_add_left ordered.2 _) c inside

def recognized (f : CNF Nat) : Bool := covered (encode (extract f)) f

theorem raw_recognized (f : CNF Nat) (shape : f.IsExactThreeDistinct) : recognized (raw f) = true := by
  apply cover_of_subset
  intro r hr
  obtain ⟨e,he,inside⟩ := List.mem_flatMap.mp hr
  exact List.mem_flatMap.mpr ⟨e,plant_recognized f shape he,inside⟩

theorem raw_length (f : CNF Nat) : (raw f).length = f.length * 8 := by
  have fixed (e : Edge) : (arm e.1 e.2).length = 8 := rfl
  simp [raw,encode,plant,List.length_flatMap,fixed,Function.comp_def,List.map_const',List.sum_replicate]

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier
