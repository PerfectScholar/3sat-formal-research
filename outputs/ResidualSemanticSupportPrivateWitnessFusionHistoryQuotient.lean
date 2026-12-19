import ResidualSemanticSupportPrivateWitnessFusionHistory

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History

open Join (Factor Holds encFactor encNames)
open TwoTerminal (Names)
open Turing.MultiTapeTM

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

structure Matches (a b : Entry) : Prop where
  leader : key a = key b
  source : ∀ c, c ∈ a.1 ↔ c ∈ b.1

def SamePartition (es fs : Layout) : Prop :=
  (∀ a ∈ es, ∃ b ∈ fs, Matches a b) ∧ (∀ b ∈ fs, ∃ a ∈ es, Matches b a)

theorem matches_symm {a b : Entry} (h : Matches a b) : Matches b a :=
  ⟨h.leader.symm,fun x => (h.source x).symm⟩

theorem partition_symm {es fs : Layout} (h : SamePartition es fs) : SamePartition fs es :=
  ⟨h.2,h.1⟩

theorem matched_occurs {a b : Entry} (h : Matches a b) (v : Nat) :
    occurs a.1 v ↔ occurs b.1 v :=
  ⟨fun ⟨c,hc,on⟩ => ⟨c,(h.source c).mp hc,on⟩,fun ⟨c,hc,on⟩ => ⟨c,(h.source c).mpr hc,on⟩⟩

private theorem matched_single {a b : Entry} (h : Matches a b) : Single a.1 ↔ Single b.1 :=
  ⟨fun single x hx y hy => single x ((h.source x).mpr hx) y ((h.source y).mpr hy),
    fun single x hx y hy => single x ((h.source x).mp hx) y ((h.source y).mp hy)⟩

private theorem outside_transfer {es fs : Layout} {a b : Entry} (same : SamePartition es fs)
    (h : Matches a b) {v : Nat} (outsideA : outside es (key a) v) : outside fs (key b) v := by
  obtain ⟨x,hx,off,on⟩ := outsideA
  obtain ⟨y,hy,found⟩ := same.1 x hx
  exact ⟨y,hy,fun eq => off (found.leader.trans (eq.trans h.leader.symm)),(matched_occurs found v).mp on⟩

theorem matched_scope {es fs : Layout} {a b : Entry} (ev : Valid es) (fv : Valid fs)
    (same : SamePartition es fs) (ha : a ∈ es) (hb : b ∈ fs) (h : Matches a b) (v : Nat) :
    v ∈ scope a ↔ v ∈ scope b := by
  rw [(ev.2 a ha).scope_exact,(fv.2 b hb).scope_exact,matched_occurs h,matched_single h]
  have exterior : outside es (key a) v ↔ outside fs (key b) v :=
    ⟨outside_transfer same h,outside_transfer (partition_symm same) (matches_symm h)⟩
  rw [exterior]

theorem matched_table {es fs : Layout} {a b : Entry} (ev : Valid es) (fv : Valid fs)
    (same : SamePartition es fs) (ha : a ∈ es) (hb : b ∈ fs) (h : Matches a b) (m : Nat → Bool) :
    Holds m a.2.1 ↔ Holds m b.2.1 := by
  rw [(ev.2 a ha).table_exact,(fv.2 b hb).table_exact]
  have names := matched_scope ev fv same ha hb h
  constructor
  · rintro ⟨w,port,holds⟩
    exact ⟨w,fun v hv => port v ((names v).mpr hv),fun c hc => holds c ((h.source c).mpr hc)⟩
  · rintro ⟨w,port,holds⟩
    exact ⟨w,fun v hv => port v ((names v).mp hv),fun c hc => holds c ((h.source c).mp hc)⟩

theorem reconstruct {xs row : Names} (sub : row.Sublist xs) (nodup : xs.Nodup) :
    xs.filter row.contains = row := by
  induction sub with
  | slnil => rfl
  | @cons small big a sub ih =>
    obtain ⟨out,unique⟩ := List.nodup_cons.mp nodup
    have off : a ∉ small := fun h => out (sub.subset h)
    simp [off,ih unique]
  | @cons_cons small big a sub ih =>
    obtain ⟨out,unique⟩ := List.nodup_cons.mp nodup
    have tail : big.filter (a :: small).contains = big.filter small.contains := by
      apply List.filter_congr
      intro y hy
      have off : y ≠ a := fun eq => out (eq ▸ hy)
      simp [off]
    simp only [List.filter_cons,List.contains_iff_mem.mpr List.mem_cons_self,ite_true,tail,ih unique]

private theorem encoded_perm {α : Type} (enc : α ↪ List Bool) {xs ys : List α} (h : xs.Perm ys) :
    (encList enc xs).length = (encList enc ys).length := by
  rw [length_encList,length_encList]
  exact (h.map _).sum_eq

private theorem align_member {f g : Factor} (gc : Clean g) (agree : ∀ m, Holds m f ↔ Holds m g)
    {w : Names} (live : w ∈ f.2) : g.1.filter w.contains ∈ g.2 := by
  obtain ⟨row,hit,reads⟩ := (agree w.contains).mp ⟨w,live,fun _ _ => rfl⟩
  have equal : g.1.filter w.contains = g.1.filter row.contains := List.filter_congr reads
  rw [equal,reconstruct (gc.2.2 row hit) gc.1]
  exact hit

private theorem align_roundtrip {f g : Factor} (fc : Clean f) (same : ∀ v, v ∈ f.1 ↔ v ∈ g.1)
    {w : Names} (live : w ∈ f.2) : f.1.filter (g.1.filter w.contains).contains = w := by
  calc
    f.1.filter (g.1.filter w.contains).contains = f.1.filter w.contains := by
      apply List.filter_congr
      intro v hv
      apply Bool.eq_iff_iff.mpr
      simp [(same v).mp hv]
    _ = w := reconstruct (fc.2.2 w live) fc.1

private theorem align_perm {f g : Factor} (fc : Clean f) (gc : Clean g)
    (same : ∀ v, v ∈ f.1 ↔ v ∈ g.1) (agree : ∀ m, Holds m f ↔ Holds m g) :
    (f.2.map (fun row => g.1.filter row.contains)).Perm g.2 := by
  have injective (w : Names) (hw : w ∈ f.2) (v : Names) (hv : v ∈ f.2)
      (eq : g.1.filter w.contains = g.1.filter v.contains) : w = v := by
    have both := congrArg (fun y : Names => f.1.filter y.contains) eq
    rwa [align_roundtrip fc same hw,align_roundtrip fc same hv] at both
  apply (List.perm_ext_iff_of_nodup (fc.2.1.map_on injective) gc.2.1).mpr
  intro w
  constructor
  · intro found
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp found
    exact align_member gc agree hu
  · intro found
    have original := align_member fc (fun m => (agree m).symm) found
    exact List.mem_map.mpr ⟨f.1.filter w.contains,original,align_roundtrip gc (fun v => (same v).symm) found⟩

theorem equal_factor_size {f g : Factor} (fc : Clean f) (gc : Clean g)
    (same : ∀ v, v ∈ f.1 ↔ v ∈ g.1) (agree : ∀ m, Holds m f ↔ Holds m g) :
    (encFactor f).length = (encFactor g).length := by
  have scopes := (List.perm_ext_iff_of_nodup fc.1 gc.1).mpr same
  have mass : (encNames f.1).length = (encNames g.1).length := encoded_perm encNat scopes
  have rows := encoded_perm encNames (align_perm fc gc same agree)
  have keep (w : Names) (hw : w ∈ f.2) : (encNames (g.1.filter w.contains)).length = (encNames w).length := by
    apply encoded_perm encNat
    apply (List.perm_ext_iff_of_nodup (gc.1.filter _) ((fc.2.2 w hw).nodup fc.1)).mpr
    intro n
    have inside : n ∈ w → n ∈ g.1 := fun h => (same n).mp ((fc.2.2 w hw).subset h)
    exact ⟨fun h => List.contains_iff_mem.mp (List.mem_filter.mp h).2,
      fun h => List.mem_filter.mpr ⟨inside h,List.contains_iff_mem.mpr h⟩⟩
  have calcRows : (encList encNames (f.2.map fun w => g.1.filter w.contains)).length =
      (encList encNames f.2).length := by
    rw [length_encList,length_encList,List.map_map]
    congr 1
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply,keep w hw]
  change (encPair encNames (encList encNames) f).length = (encPair encNames (encList encNames) g).length
  rw [length_encPair,length_encPair,mass,← calcRows,rows]

theorem matched_weight {es fs : Layout} {a b : Entry} (ev : Valid es) (fv : Valid fs)
    (same : SamePartition es fs) (ha : a ∈ es) (hb : b ∈ fs) (h : Matches a b) :
    weight a.2 = weight b.2 := by
  have frameA := ev.2 a ha
  have frameB := fv.2 b hb
  by_cases single : Single a.1
  · obtain ⟨c,hc,_⟩ := frameA.leader.1
    have aa := frameA.single_payload single c hc
    have bb := frameB.single_payload ((matched_single h).mp single) c ((h.source c).mp hc)
    rw [aa,bb]
  · have notSingle : ¬ Single b.1 := fun one => single ((matched_single h).mpr one)
    have cost := equal_factor_size (frameA.merged_clean single) (frameB.merged_clean notSingle)
      (matched_scope ev fv same ha hb h) (matched_table ev fv same ha hb h)
    simp only [weight,length_encPair,cost]
    rw [show a.2.2 = b.2.2 from h.leader]

private def prices (es : Layout) : List (Nat × Nat) := es.map fun e => (key e,weight e.2)

private theorem unique_prices {es : Layout} (valid : Valid es) : (prices es).Nodup := by
  apply List.Nodup.of_map Prod.fst
  have original := valid.1
  simp only [Keyed,state,List.map_map,Function.comp_def] at original
  simpa only [prices,List.map_map,Function.comp_def,key] using original

private theorem bits_prices (es : Layout) :
    bits (state es) = ((prices es).map Prod.snd).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change bits (e.2 :: state es) = weight e.2 + ((prices es).map Prod.snd).sum
    rw [bits_cons,ih,Nat.add_comm]

theorem partition_bits {es fs : Layout} (ev : Valid es) (fv : Valid fs) (same : SamePartition es fs) :
    bits (state es) = bits (state fs) := by
  have transfer {as bs : Layout} (av : Valid as) (bv : Valid bs) (eq : SamePartition as bs)
      {p : Nat × Nat} (hp : p ∈ prices as) : p ∈ prices bs := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,paired⟩ := eq.1 a ha
    exact List.mem_map.mpr ⟨b,hb,Prod.ext paired.leader.symm (matched_weight av bv eq ha hb paired).symm⟩
  have equal := (List.perm_ext_iff_of_nodup (unique_prices ev) (unique_prices fv)).mpr
    (fun _ => ⟨transfer ev fv same,transfer fv ev (partition_symm same)⟩)
  rw [bits_prices,bits_prices]
  exact (equal.map Prod.snd).sum_eq

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History
