import ResidualPrivateLinkRepack

namespace CanonicalResidual.PrivateLinkComponents.Projection.BatchPacking

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 1250000
set_option maxRecDepth 20000

def need (r : Clause Nat) : Nat := r.length - 3

def demand (f : CNF Nat) : Nat := (f.flatMap fun r => r.drop 3).length

theorem demand_cons (r : Clause Nat) (rs : CNF Nat) : demand (r::rs) = need r + demand rs := by
  simp [demand,need]

theorem demand_append (f g : CNF Nat) : demand (f ++ g) = demand f + demand g := by
  simp [demand]

theorem demand_perm {f g : CNF Nat} (order : f.Perm g) : demand f = demand g :=
  (order.flatMap_right (fun r : Clause Nat => r.drop 3)).length_eq

abbrev Input := List Nat × CNF Nat

def pack : List Nat → CNF Nat → CNF Nat
  | _, [] => []
  | ns, r::rs => RelayChain.split (ns.take (need r)) r ++ pack (ns.drop (need r)) rs

def slice (p : Input) (i : Nat) : CNF Nat :=
  let r := p.2.getD i []
  let used := demand (p.2.take i)
  RelayChain.split ((p.1.drop used).take (need r)) r

theorem slice_eq_pack (ns : List Nat) (f : CNF Nat) :
    (List.range f.length).flatMap (slice (ns,f)) = pack ns f := by
  induction f generalizing ns with
  | nil => rfl
  | cons r rs ih =>
    change (List.range (rs.length+1)).flatMap (slice (ns,r::rs)) = _
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,pack]
    congr 1
    rw [← ih]
    apply List.flatMap_congr
    intro i _
    simp only [slice,List.getD_cons_succ,List.take_succ_cons,demand_cons,List.drop_drop]

private theorem split_literal_source {ns : List Nat} {r c : Clause Nat} {l : Literal Nat}
    (row : c ∈ RelayChain.split ns r) (used : l ∈ c) : l ∈ r ∨ l.1 ∈ ns := by
  have inside := (RelayChain.split_literals ns r).subset (List.mem_flatten.mpr ⟨c,row,used⟩)
  rcases List.mem_append.mp inside with left | right
  · exact .inl left
  · obtain ⟨v,hv,hl⟩ := List.mem_flatMap.mp right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;> exact .inr hv

theorem pack_sound (ns : List Nat) (f : CNF Nat) (a : Nat → Bool)
    (good : (pack ns f).eval a = true) : f.eval a = true := by
  induction f generalizing ns with
  | nil => rfl
  | cons r rs ih =>
    simp only [pack,CNF.eval_append,Bool.and_eq_true] at good
    exact Bool.and_eq_true_iff.mpr ⟨RelayChain.split_sound _ _ a good.1,ih _ good.2⟩

theorem pack_lift (ns : List Nat) (f : CNF Nat) (a : Nat → Bool)
    (unique : ns.Nodup) (fresh : ∀ r ∈ f, ∀ l ∈ r, l.1 ∉ ns) (model : f.eval a = true) :
    ∃ b : Nat → Bool, (pack ns f).eval b = true ∧ ∀ n, n ∉ ns → b n = a n := by
  induction f generalizing ns a with
  | nil => exact ⟨a,rfl,fun _ _ => rfl⟩
  | cons r rs ih =>
    let front := ns.take (need r)
    let back := ns.drop (need r)
    have first := (Bool.and_eq_true_iff.mp model).1
    have later := (Bool.and_eq_true_iff.mp model).2
    have frontSub : front.Sublist ns := List.take_sublist ..
    have backSub : back.Sublist ns := List.drop_sublist ..
    have together : front ++ back = ns := List.take_append_drop ..
    have separate : front.Disjoint back := (List.nodup_append'.mp (together.symm ▸ unique)).2.2
    obtain ⟨b,bFirst,kept⟩ := RelayChain.split_lift front r a (unique.sublist frontSub)
      (fun l h => fun away => fresh r List.mem_cons_self l h (frontSub.subset away)) first
    have tailSame : CNF.eval b rs = CNF.eval a rs := CNF.eval_congr (fun v used => by
      obtain ⟨s,hs,sg,hl⟩ := CNF.mem_vars.mp used
      exact kept v (fun seen => fresh s (List.mem_cons_of_mem _ hs) (v,sg) hl (frontSub.subset seen)))
    obtain ⟨c,cLater,cKept⟩ := ih back b (unique.sublist backSub)
      (fun s hs l hl seen => fresh s (List.mem_cons_of_mem _ hs) l hl (backSub.subset seen)) (tailSame.trans later)
    have firstSame : (RelayChain.split front r).eval c = (RelayChain.split front r).eval b :=
      CNF.eval_congr (fun v used => by
        obtain ⟨s,hs,sg,hl⟩ := CNF.mem_vars.mp used
        apply cKept v
        intro inBack
        rcases split_literal_source hs hl with old | allocated
        · exact fresh r List.mem_cons_self (v,sg) old (backSub.subset inBack)
        · exact separate allocated inBack)
    have packed : (pack ns (r::rs)).eval c = true := by
      rw [pack,CNF.eval_append,Bool.and_eq_true]
      exact ⟨firstSame.trans bFirst,cLater⟩
    exact ⟨c,packed,
      fun n off => (cKept n (fun h => off (backSub.subset h))).trans
        (kept n (fun h => off (frontSub.subset h)))⟩

theorem pack_sat (ns : List Nat) (f : CNF Nat) (unique : ns.Nodup)
    (fresh : ∀ r ∈ f, ∀ l ∈ r, l.1 ∉ ns) : (pack ns f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a,pack_sound ns f a model⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,yes,_⟩ := pack_lift ns f a unique fresh model
    exact ⟨b,yes⟩

theorem pack_width_count (ns : List Nat) (f : CNF Nat) (enough : demand f ≤ ns.length) :
    (∀ r ∈ pack ns f, r.length ≤ 3) ∧ (pack ns f).length = f.length + demand f := by
  induction f generalizing ns with
  | nil => exact ⟨by simp [pack],rfl⟩
  | cons r rs ih =>
    have total := demand_cons r rs
    have first : need r ≤ ns.length := by omega
    have tail : demand rs ≤ (ns.drop (need r)).length := by rw [List.length_drop]; omega
    have supply : r.length ≤ (ns.take (need r)).length + 3 := by
      rw [List.length_take,Nat.min_eq_left first]
      simp only [need]
      omega
    obtain ⟨frontW,frontN⟩ := RelayChain.split_width_count _ r supply
    obtain ⟨backW,backN⟩ := ih _ tail
    rw [pack]
    constructor
    · intro s hs
      exact (List.mem_append.mp hs).elim (frontW s) (backW s)
    · rw [List.length_append,frontN,backN,total,List.length_cons]
      simp only [need]
      omega

private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev P := encPair Ns C
private abbrev Q := encPair P U

attribute [local irreducible] ComputableInPolyTime

theorem need_poly : ComputableInPolyTime need R U := unary_sub' (length_list L) (const 3)

theorem demand_poly : ComputableInPolyTime demand C U := by
  let drop3 := listDropWithInput (id' (encIn := R)) (const 3)
  exact (length_list L).comp (flatMapWithInput (f := fun (_ : CNF Nat) r => r.drop 3)
    id' (drop3.comp (snd C R)))

private theorem slice_poly : ComputableInPolyTime (fun p : Input × Nat => slice p.1 p.2) Q C := by
  let ctx := fst P U
  let i := snd P U
  let data := ctx.snd'
  let earlier := listTakeWithInput data i
  let next := listGetDWithInput data i ([] : Clause Nat)
  let remaining := listDropWithInput ctx.fst' (demand_poly.comp earlier)
  let localNames := listTakeWithInput remaining (need_poly.comp next)
  exact RelayChain.split_poly.comp (localNames.prod next)

theorem pack_poly : ComputableInPolyTime (fun p : Input => pack p.1 p.2) P C := by
  let range := (unary_range' (length_list R)).comp (snd Ns C)
  exact (flatMapWithInput (f := slice) range slice_poly).of_enc_eq (fun p =>
    congrArg C (slice_eq_pack p.1 p.2).symm)

#print axioms pack_sound
#print axioms pack_sat
#print axioms pack_width_count
#print axioms pack_poly

end CanonicalResidual.PrivateLinkComponents.Projection.BatchPacking
