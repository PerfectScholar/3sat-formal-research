import ResidualColourPairQuotient
import ResidualColourApexFoldControls

namespace CanonicalResidual.ColourApexFold.PairQuotient.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 18000000
set_option maxRecDepth 6144

theorem step_from_head {g : Graph} {e : Edge} {out : Option Graph} (live : dead g = false)
    (first : (candidates g).head? = some e) (hit : probe g e = some out) : step g = out := by
  cases keys : candidates g with
  | nil => simp [keys] at first
  | cons p ps =>
    have same : p = e := Option.some.inj (by simpa only [keys,List.head?_cons] using first)
    subst p
    simp [step,live,keys,hit]

def source : Graph := (List.range 9,
  [(0,2),(0,4),(0,6),(1,3),(1,5),(1,6),(2,5),(2,6),(2,7),
   (3,5),(3,6),(3,8),(4,5),(4,7),(4,8),(5,8),(6,7),(7,8)])

def enriched : Graph := addEdge source (0,1)
def raw : CNF Nat := ColourApexFold.Controls.graphRaw source

theorem enriched_normal : normalize (addEdge source (0,1)) = enriched := by
  apply beq_iff_eq.mp
  decide +kernel

private def sourceCertificate : List (List Nat) :=
  [[6,33,51,56,58,60,69,74,76,78],
   [14,15,24,42,48,50,51,57,59,60,77,78],
   [14,15,24,42,54,59,60,61,72,77,78,79],
   [5,6,8,32,33,41,46,50,51,53,55,59,60,62,68,69,71],
   [14,17,26,35,44,54,59,61,62,72,77,79,80],
   [8,10,11,12,13,17,46,53,55,56,58,62,71,73,74,75,76,80],
   [9,10,11,12,16,18,19,20,21,25,37,38,39,43,46,55,56,73,74,75],
   [6,8,33,51,53,56,58,60,62,69,71,74,76,78,80],
   [12,13,16,21,22,25,30,31,32,34,39,40,41,43,58,75,76]]

private def enrichedCertificate : List (List Nat) :=
  [6,33,46,51,55,56,58,60,69,73,74,76,78] :: [14,15,24,42,45,48,50,51,54,57,59,60,72,77,78] :: sourceCertificate.drop 2

private def certificateColour (table : List (List Nat)) (apex x : Nat) : Bool :=
  (table.getD apex []).contains x

private def sourceLinks : List (List Nat) :=
  [[2,4,6],
   [3,5,6],
   [0,5,6,7],
   [1,5,6,8],
   [0,5,7,8],
   [1,2,3,4,8],
   [0,1,2,3,7],
   [2,4,6,8],
   [3,4,5,7]]

private def enrichedLinks : List (List Nat) :=
  [1,2,4,6] :: [0,3,5,6] :: sourceLinks.drop 2

private def listed (links : List (List Nat)) (x y : Nat) : Bool := (links.getD x []).contains y

private def checkedLinks (g : Graph) (links : List (List Nat)) : Bool :=
  g.1.all fun x => g.1.all fun y => adjacent g x y == listed links x y

private def checkedCertificate (g : Graph) (links table : List (List Nat)) : Bool :=
  let n := ApexLift.bound g
  g.1.all fun a => !listed links a a && g.2.all fun e =>
    (links.getD a []).all fun t => (links.getD a []).all fun s =>
      (!(listed links t e.2 && listed links s e.1)) ||
        (certificateColour table a (ApexLift.label n e.1 t) != certificateColour table a (ApexLift.label n e.2 s))

private theorem dead_false_of_certificate {g : Graph} {links table : List (List Nat)}
    (shape : checkedLinks g links = true) (checked : checkedCertificate g links table = true) : dead g = false := by
  have exactLink (u v : Nat) (hu : u ∈ g.1) (hv : v ∈ g.1) :
      adjacent g u v = listed links u v :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp shape u hu) v hv)
  apply Bool.eq_false_iff.mpr
  intro hit
  rcases Bool.or_eq_true_iff.mp hit with loop | other
  · obtain ⟨u,used,edge⟩ := List.any_eq_true.mp loop
    have tested := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked u used)).1
    have near : listed links u u = true := (exactLink u u used used).symm.trans edge
    simp [near] at tested
  · obtain ⟨a,used,bad⟩ := List.any_eq_true.mp other
    have tested := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked a used)).2
    let colour (x : Nat) : Fin 2 := if certificateColour table a x then 1 else 0
    have differs (k : Edge) (inside : k ∈ (ApexLift.lift g a).2) : colour k.1 ≠ colour k.2 := by
      obtain ⟨u,v,t,s,orig,⟨hu,hv,ht,hs,left,right⟩,rfl⟩ := ApexLift.lift_edge_data inside
      obtain ⟨tOld,tNear⟩ := mem_shadows.mp ht
      obtain ⟨sOld,sNear⟩ := mem_shadows.mp hs
      have tIn := List.contains_iff_mem.mp ((exactLink a t used tOld).symm.trans tNear)
      have sIn := List.contains_iff_mem.mp ((exactLink a s used sOld).symm.trans sNear)
      have ok := List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp tested (u,v) orig) t tIn) s sIn
      have paired := Bool.and_eq_true_iff.mpr ⟨(exactLink t v tOld hv).symm.trans left,
        (exactLink s u sOld hu).symm.trans right⟩
      rw [paired] at ok
      let x := ApexLift.label (ApexLift.bound g) u t
      let y := ApexLift.label (ApexLift.bound g) v s
      have different : certificateColour table a x ≠ certificateColour table a y := by
        simpa only [Bool.not_true,Bool.false_or,bne_iff_ne] using ok
      change colour x ≠ colour y
      cases hx : certificateColour table a x <;> cases hy : certificateColour table a y <;> simp_all [colour]
    apply (ApexLift.rejects_at_iff.mp bad)
    refine ⟨colour,fun u _ v _ edge => ?_⟩
    rcases adjacent_iff.mp edge with forward | backward
    · exact differs (u,v) forward
    · exact (differs (v,u) backward).symm

private def liftLink (g : Graph) (a : Nat) (e : Edge × Edge) : Bool :=
  g.1.contains e.1.1 && g.1.contains e.2.1 && (shadows g a).contains e.1.2 &&
    (shadows g a).contains e.2.2 && adjacent g e.1.2 e.2.1 && adjacent g e.2.2 e.1.1 && adjacent g e.1.1 e.2.1

private def liftedValue (g : Graph) (c : Nat → Fin 2) (e : Edge) : Fin 2 :=
  c (ApexLift.label (ApexLift.bound g) e.1 e.2)

private theorem link_ne {g : Graph} {a : Nat} {c : Nat → Fin 2} {e : Edge × Edge}
    (proper : Proper (ApexLift.lift g a) c) (on : liftLink g a e = true) : liftedValue g c e.1 ≠ liftedValue g c e.2 := by
  have ready : ApexLift.Supports g a e.1.1 e.2.1 e.1.2 e.2.2 ∧ adjacent g e.1.1 e.2.1 = true := by
    simp only [liftLink,Bool.and_eq_true_iff,List.contains_iff_mem] at on
    unfold ApexLift.Supports
    tauto
  exact proper _ (ApexLift.state_mem ready.1.1 ready.1.2.2.1) _
    (ApexLift.state_mem ready.1.2.1 ready.1.2.2.2.1) (ApexLift.lift_has_link ready.2 ready.1)

private theorem equal_after_two (a b c : Fin 2) : a ≠ b → b ≠ c → a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem lift_is_dead {g : Graph} {a : Nat} (inGraph : a ∈ g.1)
    (no : ¬ Colourable (ApexLift.lift g a) 2) : dead g = true :=
  Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨a,inGraph,ApexLift.rejects_at_iff.mpr no⟩))

theorem dead_from_three {g : Graph} {a : Nat} (x y z : Edge) (inGraph : a ∈ g.1)
    (links : [(x,y),(y,z),(z,x)].all (liftLink g a) = true) : dead g = true := by
  apply lift_is_dead inGraph
  rintro ⟨c,paint⟩
  have edge (p : Edge × Edge) (used : p ∈ [(x,y),(y,z),(z,x)]) := link_ne paint (List.all_eq_true.mp links p used)
  have same := equal_after_two (liftedValue g c x) (liftedValue g c y) (liftedValue g c z)
    (edge (x,y) (by simp)) (edge (y,z) (by simp))
  exact edge (z,x) (by simp) same.symm

theorem dead_from_five {g : Graph} {a : Nat} (x y z t s : Edge) (inGraph : a ∈ g.1)
    (links : [(x,y),(y,z),(z,t),(t,s),(s,x)].all (liftLink g a) = true) : dead g = true := by
  apply lift_is_dead inGraph
  rintro ⟨c,paint⟩
  have edge (p : Edge × Edge) (used : p ∈ [(x,y),(y,z),(z,t),(t,s),(s,x)]) := link_ne paint (List.all_eq_true.mp links p used)
  have left := equal_after_two (liftedValue g c x) (liftedValue g c y) (liftedValue g c z)
    (edge (x,y) (by simp)) (edge (y,z) (by simp))
  have right := equal_after_two (liftedValue g c z) (liftedValue g c t) (liftedValue g c s)
    (edge (z,t) (by simp)) (edge (t,s) (by simp))
  exact edge (s,x) (by simp) (left.trans right).symm

theorem source_passes_lift : dead source = false :=
  dead_false_of_certificate (g := source) (links := sourceLinks) (table := sourceCertificate)
    (by decide +kernel) (by decide +kernel)

theorem enriched_passes_lift : dead enriched = false :=
  dead_false_of_certificate (g := enriched) (links := enrichedLinks) (table := enrichedCertificate)
    (by decide +kernel) (by decide +kernel)

end CanonicalResidual.ColourApexFold.PairQuotient.Controls
