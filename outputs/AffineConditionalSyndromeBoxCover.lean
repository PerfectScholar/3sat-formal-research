import AffineConditionalSyndromeSupportPeelNative

/-! Reachable unions of forbidden boxes for at most three reserved variables. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.BoxCover

open Cslib Cslib.BitString
open Occurrence (patterns)

def bit (w : Bits) (j : Nat) : Bool := w[j]?.getD false

def hit (p b x : Bits) : Bool :=
  p.any id && (List.range 3).all (fun j => !(bit p j) || (bit b j == bit x j))

def box (p b : Bits) : Bits := patterns.map (hit p b)

def blank : Bits := List.replicate 8 false

def full : Bits := List.replicate 8 true

def masks : List Bits := enumList 8

def merge (u v : Bits) : Bits := (List.range 8).map fun j => bit u j || bit v j

def additions (p : Bits) : List Bits := patterns.map (box p)

def advance (old : List Bits) (p : Bits) : List Bits :=
  let placed := additions p
  (old.flatMap fun u => placed.map (merge u)).dedup

def states (ps : List Bits) : List Bits := ps.reverse.foldl advance [blank]

def covers (ps : List Bits) : Bool := (states ps).contains full

private theorem masks_exact (w : Bits) : w ∈ masks ↔ w.length = 8 :=
  mem_enumList

private theorem point_length : patterns.length = 8 := rfl

private def pointAt (i : Fin 8) : Bits := patterns[i.val]'(by rw [point_length]; exact i.isLt)

theorem bit_box (p b : Bits) (i : Fin 8) :
    bit (box p b) i = hit p b (pointAt i) := by
  have hp : i.val < patterns.length := by rw [point_length]; exact i.isLt
  simp only [box,bit,pointAt,List.getElem?_map,List.getElem?_eq_getElem hp,Option.map_some,Option.getD_some]

theorem bit_merge (u v : Bits) (i : Fin 8) :
    bit (merge u v) i = (bit u i || bit v i) := by
  simp [merge,bit,i.isLt]

private theorem merge_length (u v : Bits) : (merge u v).length = 8 := by simp [merge]

private theorem bit_blank (i : Fin 8) : bit blank i = false := by fin_cases i <;> rfl

private theorem bit_full (i : Fin 8) : bit full i = true := by fin_cases i <;> rfl

private theorem bits_ext {u v : Bits} (hu : u.length = 8) (hv : v.length = 8)
    (bits : ∀ i : Fin 8, bit u i = bit v i) : u = v := by
  apply List.ext_getElem
  · omega
  · intro j hj hk
    have eq := bits ⟨j,by omega⟩
    simpa [bit,hj,hk] using eq

theorem mem_advance {old : List Bits} {p w : Bits} :
    w ∈ advance old p ↔ ∃ u ∈ old, ∃ b ∈ patterns, merge u (box p b) = w := by
  simp only [advance,additions,List.mem_dedup,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨u,hu,_,⟨b,hb,rfl⟩,eq⟩
    exact ⟨u,hu,b,hb,eq⟩
  · rintro ⟨u,hu,b,hb,eq⟩
    exact ⟨u,hu,box p b,⟨b,hb,rfl⟩,eq⟩

theorem advance_word {old : List Bits} {p w : Bits} (present : w ∈ advance old p) : w.length = 8 := by
  obtain ⟨u,_,b,_,rfl⟩ := mem_advance.mp present
  exact merge_length u (box p b)

theorem advance_capacity (old : List Bits) (p : Bits) : (advance old p).length ≤ 256 := by
  have distinct : (advance old p).Nodup := List.nodup_dedup _
  have inside : (advance old p).toFinset ⊆ masks.toFinset := fun w hw =>
    List.mem_toFinset.mpr ((masks_exact w).mpr (advance_word (List.mem_toFinset.mp hw)))
  calc
    _ = (advance old p).toFinset.card := (List.toFinset_card_of_nodup distinct).symm
    _ ≤ masks.toFinset.card := Finset.card_le_card inside
    _ ≤ masks.length := List.toFinset_card_le _
    _ = 256 := by simp [masks]

theorem states_cons (p : Bits) (ps : List Bits) : states (p::ps) = advance (states ps) p := by
  simp [states,List.foldl_append]

theorem states_capacity (ps : List Bits) : (states ps).length ≤ 256 := by
  cases ps with
  | nil => decide
  | cons p ps =>
    rw [states_cons]
    exact advance_capacity _ _

def hits (ps bs : List Bits) (x : Bits) : Bool :=
  (ps.zip bs).any fun q => hit q.1 q.2 x

theorem states_exact (ps : List Bits) (w : Bits) :
    w ∈ states ps ↔ w.length = 8 ∧
      ∃ bs : List Bits, bs.length = ps.length ∧ (∀ b ∈ bs, b ∈ patterns) ∧
        ∀ i : Fin 8, bit w i = hits ps bs (pointAt i) := by
  induction ps generalizing w with
  | nil =>
    constructor
    · intro hw
      have eq : w = blank := by simpa [states] using hw
      subst w
      exact ⟨by simp [blank],[],rfl,by simp,bit_blank⟩
    · rintro ⟨len,bs,_,_,bits⟩
      have eq : w = blank := bits_ext len (by simp [blank]) fun i => (bits i).trans (bit_blank i).symm
      exact eq ▸ List.mem_cons_self
  | cons p ps ih =>
    rw [states_cons,mem_advance]
    constructor
    · rintro ⟨u,hu,b,hb,rfl⟩
      obtain ⟨_,bs,bl,bp,exactBits⟩ := (ih u).mp hu
      refine ⟨merge_length _ _,b::bs,by simp [bl],?_,fun i => ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | inside
        · exact hb
        · exact bp c inside
      · rw [bit_merge,bit_box,exactBits]
        simp [hits,Bool.or_comm]
    · rintro ⟨width,bs,bl,bp,exactBits⟩
      obtain _ | ⟨b,bs⟩ := bs
      · simp at bl
      have len : bs.length = ps.length := by simpa using bl
      let u := patterns.map (hits ps bs)
      have ul : u.length = 8 := by simp [u,point_length]
      have reads (i : Fin 8) : bit u i = hits ps bs (pointAt i) := by
        have hp : i.val < patterns.length := by rw [point_length]; exact i.isLt
        simp only [u,bit,pointAt,List.getElem?_map,List.getElem?_eq_getElem hp,Option.map_some,Option.getD_some]
      have hu := (ih u).mpr ⟨ul,bs,len,fun b hb => bp b (List.mem_cons_of_mem _ hb),reads⟩
      refine ⟨u,hu,b,bp b List.mem_cons_self,bits_ext (merge_length _ _) width (fun i => ?_)⟩
      rw [bit_merge,bit_box,reads,exactBits]
      simp [hits,Bool.or_comm]

theorem covers_exact (ps : List Bits) :
    covers ps = true ↔ ∃ bs : List Bits, bs.length = ps.length ∧ (∀ b ∈ bs, b ∈ patterns) ∧
      ∀ x ∈ patterns, hits ps bs x = true := by
  rw [covers,List.contains_iff_mem,states_exact]
  constructor
  · rintro ⟨_,bs,bl,bp,bits⟩
    refine ⟨bs,bl,bp,fun x hx => ?_⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    have short : j < 8 := by simpa only [point_length] using hj
    exact (bits ⟨j,short⟩).symm.trans (bit_full _)
  · rintro ⟨bs,bl,bp,used⟩
    refine ⟨by simp [full],bs,bl,bp,fun i => ?_⟩
    exact (bit_full i).trans (used _ (show pointAt i ∈ patterns from List.getElem_mem _)).symm

end BooleanWitnessAlgebra.Conditional.Syndrome.BoxCover
