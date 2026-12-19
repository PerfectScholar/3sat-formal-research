
import ResidualBinarySaturationSharedAssembly
import ResidualSemanticSupportForcedFloodComplete

namespace CanonicalResidual.LocalBinary.SharedAssembly

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original Indexed)
open Encoding (Site sites site_mem core copy reads)
open Encoding.SharedPads (assemble sharedLink sharedPort baseLink Proper)
open Padding (Gadget pad freshName)
open RelationalPorts (Lit moved move_mem pull_mem atCopy atOriginal copy_injective_on
  copy_ne_pad original_ne_copy original_ne_pad)
open TwoTerminal (Names localRows mem_local)
open SemanticSupport
open CutScopes (Connected)

set_option maxHeartbeats 2050000
set_option maxRecDepth 16500

def Separated (f : CNF Nat) (paint : Site → Nat) : Prop :=
  ∀ p ∈ f.zipIdx, paint (p,0) ≠ paint (p,1)

theorem separated_of_proper {f : CNF Nat} {paint : Site → Nat} (proper : Proper f paint) :
    Separated f paint := by
  intro p hp equal
  have h0 : (p,0) ∈ sites f := (site_mem (s := (p,0))).mpr ⟨hp,by change 0 < 3; decide⟩
  have h1 : (p,1) ∈ sites f := (site_mem (s := (p,1))).mpr ⟨hp,by change 1 < 3; decide⟩
  have different : (p,0) ≠ (p,1) := fun eq => (by decide : (0 : Nat) ≠ 1) (congrArg Prod.snd eq)
  exact (proper _ h0 _ h1 different equal).1 rfl

private theorem disjoint_pad_names {g : Gadget} {name : Nat → Nat} (inj : Function.Injective name)
    {a b v : Nat} (left : v ∈ padNames g name a) (right : v ∈ padNames g name b) : a = b := by
  obtain ⟨x,hx,first⟩ := List.mem_map.mp left
  obtain ⟨y,hy,second⟩ := List.mem_map.mp right
  exact (Padding.freshName_eq (g.range x (CNF.mem_distinctVars.mp hx))
    (g.range y (CNF.mem_distinctVars.mp hy)) (inj (first.trans second.symm))).1

private theorem copy_off_pads {g : Gadget} {name : Nat → Nat} (inj : Function.Injective name)
    (s : Site) (c : Nat) : atCopy name s ∉ padNames g name c := by
  intro touched
  obtain ⟨x,_,eq⟩ := List.mem_map.mp touched
  exact copy_ne_pad g s c x (inj eq.symm)

private theorem orig_off_pads {g : Gadget} {name : Nat → Nat} (inj : Function.Injective name)
    (v c : Nat) : atOriginal name v ∉ padNames g name c := by
  intro touched
  obtain ⟨x,_,eq⟩ := List.mem_map.mp touched
  exact original_ne_pad g v c x (inj eq.symm)

theorem through {f : CNF Nat} {ns : Names} {border : Nat} {name : Nat → Nat}
    (closed : TwoTerminal.Closed f (border,border) ns) {q r : Clause Nat}
    (hq : q ∈ f) (perm : q.Perm (r.relabel name)) {a b : Lit}
    (ha : a ∈ r) (hb : b ∈ r) (start : name a.1 ∈ ns) (off : name b.1 ≠ border) :
    name b.1 ∈ ns := by
  have used := mem_local.mpr ⟨hq,moved name a,move_mem perm ha,start⟩
  exact (closed q used (moved name b) (move_mem perm hb)).resolve_right (fun eq => eq.elim off off)

theorem pad_inside {g : Gadget} {name : Nat → Nat} {c : Nat} {raw : CNF Nat} {ns : Names} {border : Nat}
    (conn : Connected g) (closed : TwoTerminal.Closed raw (border,border) ns)
    (off : border ∉ padNames g name c) (start : atPort g name c ∈ ns)
    (rows : ∀ q ∈ pad g c, ∃ r ∈ raw, r.Perm (q.relabel name)) : padNames g name c ⊆ ns := by
  let pull := g.formula.distinctVars.filter (fun v => ns.contains (atPad g name c v))
  have start' : g.port.1 ∈ pull :=
    List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr conn.active,List.contains_iff_mem.mpr start⟩
  have closure : CutScopes.Closed g.formula pull := by
    intro q hq l hl inPull t ht
    let lift (l : Lit) := (freshName g c l.1,l.2)
    obtain ⟨r,hr,perm⟩ := rows _ (List.mem_map_of_mem hq)
    have active : t.1 ∈ g.formula.distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,t.2,by cases t; exact ht⟩)
    have away : name (lift t).1 ≠ border :=
      fun eq => off (eq ▸ List.mem_map_of_mem active)
    have seen := through closed hr perm (List.mem_map_of_mem (f := lift) hl)
      (List.mem_map_of_mem (f := lift) ht) (List.contains_iff_mem.mp (List.mem_filter.mp inPull).2) away
    exact List.mem_filter.mpr ⟨active,List.contains_iff_mem.mpr seen⟩
  intro v hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
  exact List.contains_iff_mem.mp (List.mem_filter.mp
    (conn.reaches pull start' closure (CNF.mem_distinctVars.mp ht))).2

private theorem add_name_over_cap {g : Gadget} {name : Nat → Nat} {c v : Nat} {ns : Names}
    (inj : Function.Injective name) (extra : v ∈ ns) (off : v ∉ padNames g name c)
    (full : padNames g name c ⊆ ns) (cap : ns.length ≤ g.formula.numVars) : False := by
  have unique : (v :: padNames g name c).Nodup :=
    List.nodup_cons.mpr ⟨off,(CNF.nodup_distinctVars g.formula).map
      (inj.comp (Padding.freshName_injective g c))⟩
  have inside : (v :: padNames g name c).toFinset ⊆ ns.toFinset := by
    intro x hx
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hit
    · exact List.mem_toFinset.mpr extra
    · exact List.mem_toFinset.mpr (full hit)
  have count := (Finset.card_le_card inside).trans (List.toFinset_card_le ns)
  rw [List.toFinset_card_of_nodup unique,List.length_cons,List.length_map,CNF.length_distinctVars] at count
  omega

private theorem corner_survives {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (good : Separated f paint) {p : Indexed} (hp : p ∈ f.zipIdx)
    (border : Nat) :
    ∃ j < 3, atCopy name (p,j) ≠ border ∧ border ∉ padNames g name (paint (p,j)) := by
  let a : Site := (p,0)
  let b : Site := (p,1)
  have ha : a ∈ sites f := (site_mem (s := a)).mpr ⟨hp,by change 0 < 3; decide⟩
  have hb : b ∈ sites f := (site_mem (s := b)).mpr ⟨hp,by change 1 < 3; decide⟩
  have unequal : atCopy name a ≠ atCopy name b := by
    intro eq
    have ends := copy_injective_on ha hb (inj eq)
    exact (by decide : (0 : Nat) ≠ 1) (congrArg Prod.snd ends)
  by_cases aCopy : atCopy name a = border
  · refine ⟨1,by decide,fun eq => unequal (aCopy.trans eq.symm),?_⟩
    exact fun h => copy_off_pads inj a _ (aCopy.symm ▸ h)
  by_cases aPad : border ∈ padNames g name (paint a)
  · refine ⟨1,by decide,fun eq => copy_off_pads inj b _ (eq.symm ▸ aPad),?_⟩
    exact fun h => good p hp (disjoint_pad_names inj aPad h)
  · exact ⟨0,by decide,aCopy,aPad⟩

theorem copy_outside_pocket {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g) (good : Separated f paint)
    (view : Presented g paint f raw cs name) (cover : ∀ s ∈ sites f, paint s ∈ cs)
    {k border : Nat} {ns : Names} (cap : k ≤ g.formula.numVars)
    (fit : NeutralFlood.Fits k raw border ns) {s : Site} (hs : s ∈ sites f) : atCopy name s ∉ ns := by
  intro start
  obtain ⟨p,i⟩ := s
  obtain ⟨hp,hi⟩ := site_mem.mp hs
  obtain ⟨j,hj,away,off⟩ := corner_survives (g := g) inj good hp border
  have ht : (p,j) ∈ sites f := (site_mem (s := (p,j))).mpr ⟨hp,hj⟩
  obtain ⟨q,hq,hub⟩ := raw_row view (core_mem hp)
  have inCore (j : Nat) (hj : j < 3) : (copy (p,j),true) ∈ core p := by
    interval_cases j <;> simp [core]
  have go := through fit.2.2.2 hq hub (inCore i hi) (inCore j hj) start away
  obtain ⟨r,hr,wire⟩ := raw_row view (wire_mem ht)
  have portOff : atPort g name (paint (p,j)) ≠ border := fun eq => off
    (eq ▸ List.mem_map_of_mem (CNF.mem_distinctVars.mpr conn.active))
  have port := through fit.2.2.2 hr wire (a := (copy (p,j),false))
    (b := sharedPort g (paint (p,j))) (by simp [sharedLink,baseLink]) (by simp [sharedLink,baseLink]) go portOff
  have all := pad_inside conn fit.2.2.2 off port
    (fun q hq => raw_row view (pad_mem (cover _ ht) hq))
  exact add_name_over_cap inj go (copy_off_pads inj _ _) all (fit.2.2.1.trans cap)

theorem original_outside_pocket {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g) (good : Separated f paint)
    (view : Presented g paint f raw cs name) (cover : ∀ s ∈ sites f, paint s ∈ cs)
    {k border : Nat} {ns : Names} (cap : k ≤ g.formula.numVars)
    (fit : NeutralFlood.Fits k raw border ns) (active : ns ⊆ raw.distinctVars) (v : Nat) :
    atOriginal name v ∉ ns := by
  intro start
  obtain ⟨q,hq,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (active start))
  obtain ⟨r,hr,perm⟩ := image_row view hq
  have used : (original v,b) ∈ r := pull_mem inj perm hl
  cases origin hr with
  | @hub p hp =>
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with e | e | e <;> exact original_ne_copy _ _ (congrArg Prod.fst e)
  | @wire s hs =>
    by_cases off : atCopy name s = border
    · have portSafe : border ∉ padNames g name (paint s) := by rw [← off]; exact copy_off_pads inj _ _
      have portOff : atPort g name (paint s) ≠ border := fun eq => portSafe
        (eq ▸ List.mem_map_of_mem (CNF.mem_distinctVars.mpr conn.active))
      have port := through fit.2.2.2 hq perm used (b := sharedPort g (paint s))
        (by simp [sharedLink,baseLink]) start portOff
      have all := pad_inside conn fit.2.2.2 portSafe port
        (fun q hq => raw_row view (pad_mem (cover _ hs) hq))
      exact add_name_over_cap inj start (orig_off_pads inj _ _) all (fit.2.2.1.trans cap)
    · exact copy_outside_pocket inj conn good view cover cap fit hs
        (through fit.2.2.2 hq perm used (b := (copy s,false)) (by simp [sharedLink,baseLink]) start off)
  | @pocket c p hc hp => exact original_not_pad hp v b used

theorem local_rows_from_pad {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g) (good : Separated f paint)
    (view : Presented g paint f raw cs name) (cover : ∀ s ∈ sites f, paint s ∈ cs)
    {k border : Nat} {ns : Names} (cap : k ≤ g.formula.numVars)
    (fit : NeutralFlood.Fits k raw border ns) (active : ns ⊆ raw.distinctVars)
    {q : Clause Nat} (hq : q ∈ localRows raw ns) :
    ∃ c ∈ cs, ∃ r ∈ pad g c, q.Perm (r.relabel name) := by
  obtain ⟨originalRow,l,hl,hit⟩ := mem_local.mp hq
  obtain ⟨r,hr,perm⟩ := image_row view originalRow
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
  have ids : name x.1 = l.1 := congrArg Prod.fst eq
  have inside : name x.1 ∈ ns := ids.symm ▸ hit
  cases origin hr with
  | @hub p hp =>
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hx
    have denied (j : Nat) (hj : j < 3) : atCopy name (p,j) ∉ ns :=
      copy_outside_pocket inj conn good view cover cap fit ((site_mem (s := (p,j))).mpr ⟨hp,hj⟩)
    rcases hx with rfl | rfl | rfl
    · exact (denied 0 (by decide) inside).elim
    · exact (denied 1 (by decide) inside).elim
    · exact (denied 2 (by decide) inside).elim
  | @wire s hs =>
    by_cases off : atCopy name s = border
    · have origOff : atOriginal name (reads s).1 ≠ border :=
        fun eq => original_ne_copy _ _ (inj (eq.trans off.symm))
      exact (original_outside_pocket inj conn good view cover cap fit active _
        (through fit.2.2.2 originalRow perm hx (b := (original (reads s).1,(reads s).2))
          (by simp [sharedLink,baseLink]) inside origOff)).elim
    · exact (copy_outside_pocket inj conn good view cover cap fit hs
        (through fit.2.2.2 originalRow perm hx (b := (copy s,false))
          (by simp [sharedLink,baseLink]) inside off)).elim
  | @pocket c p hc hp => exact ⟨c,hc,r,hp,perm⟩

#print axioms copy_outside_pocket
#print axioms original_outside_pocket
#print axioms local_rows_from_pad

end CanonicalResidual.LocalBinary.SharedAssembly
