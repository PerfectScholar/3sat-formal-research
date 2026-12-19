import ResidualFanoPairIndex

namespace CanonicalResidual.NAE.FanoIndex

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open NAE.PairedPivot (Paired fanoWire rows_paired)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
  (shared_names_force_same_support)

set_option maxHeartbeats 1000000

private theorem support_map {r : Clause Nat} {e : Finset Nat} {b : Bool} (perm : r.Perm (row e b)) :
    (r.map Prod.fst).Nodup ∧ (r.map Prod.fst).toFinset = e := by
  have names : (r.map Prod.fst).Perm e.toList := by
    simpa [row,List.map_map,Function.comp_def] using perm.map Prod.fst
  exact ⟨names.nodup_iff.mpr (Finset.nodup_toList _),Finset.ext fun v => by simpa using names.mem_iff (a := v)⟩

theorem recovered_support {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    {r : List Nat} (used : r ∈ GlobalCut.recover f) : r.Nodup ∧ r.toFinset ∈ es := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  obtain ⟨e,he,_,perm⟩ := paired.sound q (List.mem_filter.mp hq).1
  obtain ⟨unique,same⟩ := support_map perm
  exact ⟨unique,same.symm ▸ he⟩

theorem support_is_recovered {f : CNF Nat} {es : Hypergraph} (paired : Paired f es) (size : ThreeUniform es)
    {e : Finset Nat} (used : e ∈ es) :
    ∃ rs ∈ GlobalCut.recover f,rs.Nodup ∧ rs.toFinset = e := by
  obtain ⟨pos,hasPos,permPos⟩ := paired.complete e used true
  obtain ⟨neg,hasNeg,permNeg⟩ := paired.complete e used false
  have cap : pos.length = 3 := by rw [permPos.length_eq,row,List.length_map,Finset.length_toList,size e used]
  have positive : pos.all Prod.snd = true := List.all_eq_true.mpr (fun l hl => (mem_row.mp (permPos.mem_iff.mp hl)).2)
  have covers : AffineCertificate.covers f (GlobalCut.opposite pos) = true := by
    apply List.any_eq_true.mpr
    refine ⟨neg,hasNeg,List.all_eq_true.mpr ?_⟩
    rintro ⟨v,b⟩ inside
    obtain ⟨atV,rfl⟩ := mem_row.mp (permNeg.mem_iff.mp inside)
    have seen : (v,true) ∈ pos := permPos.mem_iff.mpr (mem_row.mpr ⟨atV,rfl⟩)
    exact List.contains_iff_mem.mpr (List.mem_map_of_mem (f := ProjectionWidth.Unate.flip) seen)
  refine ⟨pos.map Prod.fst, List.mem_map_of_mem (List.mem_filter.mpr ⟨hasPos,?_⟩),support_map permPos⟩
  simp [GlobalCut.usable,cap,positive,covers]

private theorem three_distinct {es : Hypergraph} (size : ThreeUniform es)
    {a b c : Nat} (used : [a,b,c].toFinset ∈ es) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have n : ([a,b,c] : List Nat).Nodup := by
    apply Twin.BinaryConsequences.nodup_of_full_card
    exact size _ used
  simpa [and_assoc] using n

theorem linear_index_functional {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (size : ThreeUniform es) (linear : LargeUnions es 2) : Functional (index (GlobalCut.recover f)) := by
  intro a b x y first second
  obtain ⟨r,hr,eqR⟩ := entry_names first
  obtain ⟨s,hs,eqS⟩ := entry_names second
  have hx : [a,b,x].toFinset ∈ es := eqR.symm ▸ (recovered_support paired hr).2
  have hy : [a,b,y].toFinset ∈ es := eqS.symm ▸ (recovered_support paired hs).2
  obtain ⟨ab,ax,bx⟩ := three_distinct size hx
  have support := shared_names_force_same_support size linear hx hy ab (by simp) (by simp) (by simp) (by simp)
  have other : x ∈ ([a,b,y] : List Nat).toFinset := support ▸ (by simp)
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at other
  exact (other.resolve_left ax.symm).resolve_left bx.symm

abbrev Analysis := Index × List Site

def analyze (f : CNF Nat) : Analysis :=
  let rows := GlobalCut.recover f
  let table := index rows
  (table,sites (table,GlobalCut.vertexNames rows))

private def supportOf (e : Entry) : Finset Nat := [e.1.1,e.1.2,e.2].toFinset

private theorem required_supports (s : Site) :
    (requirements s).map supportOf = (rowsAt s).map List.toFinset := by
  obtain ⟨⟨a,b,c⟩,d,u,v,w⟩ := s
  simp [requirements,supportOf,rowsAt,NAE.PairedPivot.fanoWire,fanoTriples,nameAt,Finset.insert_comm]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ext z <;> simp [or_comm]

theorem supported_site_found {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (size : ThreeUniform es) (linear : LargeUnions es 2) {s : Site} (present : edgesOf (rowsAt s) ⊆ es) :
    s ∈ (analyze f).2 := by
  let rows := GlobalCut.recover f
  have tags : ∀ t ∈ requirements s,t ∈ index rows := by
    rintro ⟨⟨a,b⟩,c⟩ used
    have inside : supportOf ((a,b),c) ∈ (rowsAt s).map List.toFinset := by
      rw [← required_supports]
      exact List.mem_map_of_mem used
    have live : [a,b,c].toFinset ∈ es := present (List.mem_toFinset.mpr inside)
    obtain ⟨r,hr,nodup,hits⟩ := support_is_recovered paired size live
    obtain ⟨ab,ac,bc⟩ := three_distinct size live
    exact entry_of_support ab ac bc hr nodup (by simpa using hits)
  have validSite : valid (index rows,s) = true :=
    List.all_eq_true.mpr (fun t used => List.contains_iff_mem.mpr (tags t used))
  have name {a b c : Nat} (used : ((a,b),c) ∈ index rows) (x : Nat) (inEntry : x ∈ [a,b,c]) :
      x ∈ GlobalCut.vertexNames rows := by
    obtain ⟨r,hr,same⟩ := entry_names used
    exact List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,hr,List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr inEntry)⟩)
  have first := tags ((s.1.1,s.1.2.1),s.2.2.1) (by simp [requirements])
  have next := tags ((s.1.1,s.1.2.2),s.2.2.2.1) (by simp [requirements])
  exact valid_site_found (linear_index_functional paired size linear) validSite
    (name first _ (by simp)) (name first _ (by simp)) (name next _ (by simp))

private theorem analyzed_site {f : CNF Nat} {s : Site} (seen : s ∈ (analyze f).2) :
    valid ((analyze f).1,s) = true :=
  (List.mem_filter.mp seen).2

def instructions (s : Site) : List ParityReach.Edge :=
  [(s.2.2.1,s.2.2.2.1,false),(s.2.2.1,s.2.2.2.2,false)]

def aliases (ss : List Site) : List ParityReach.Edge := (ss.flatMap instructions).dedup

def wireSite (w : Wire) : Site :=
  ((placedName fanoWire w 4,placedName fanoWire w 5,placedName fanoWire w 6),
    placedName fanoWire w 7,placedName fanoWire w 1,placedName fanoWire w 2,placedName fanoWire w 3)

theorem wireSite_rows (w : Wire) : rowsAt (wireSite w) = wireRows fanoWire w := rfl

theorem learns_wired_ports (f : CNF Nat) {w : Wire} (used : w ∈ wires f) :
    (rootName w.2,slotName w.1,false) ∈ aliases (analyze (encodeRows (wiredRows fanoWire f))).2 := by
  let rows := wiredRows fanoWire f
  have shape (r : List Nat) (listed : r ∈ rows) : r.length = 3 ∧ r.Nodup :=
    wiredRows_shape fanoWire f listed
  have source : edgesOf (rowsAt (wireSite w)) ⊆ edgesOf rows := by
    rw [wireSite_rows]
    intro e he
    obtain ⟨r,hr,rfl⟩ := mem_edgesOf.mp he
    exact mem_edgesOf.mpr ⟨r,List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,used,hr⟩),rfl⟩
  have found := supported_site_found (rows_paired (fun r hr => (shape r hr).2))
    (uniform_of_rows shape) (wired_expands fanoWire f) source
  have root : placedName fanoWire w 1 = rootName w.2 := placed_A fanoWire w
  have slot : placedName fanoWire w 2 = slotName w.1 := placed_B fanoWire w
  apply List.mem_dedup.mpr
  exact List.mem_flatMap.mpr ⟨wireSite w,found,by simp [instructions,wireSite,root,slot]⟩

theorem learned_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    {e : ParityReach.Edge} (seen : e ∈ aliases (analyze f).2) :
    (a e.1 ^^ a e.2.1) = e.2.2 := by
  obtain ⟨s,hs,used⟩ := List.mem_flatMap.mp (List.mem_dedup.mp seen)
  have same := equal_ports (GlobalCut.recover_mixed model) (analyzed_site hs)
  simp only [instructions,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · change (a s.2.2.1 ^^ a s.2.2.2.1) = false
    rw [same.1]
    exact Bool.xor_self _
  · change (a s.2.2.1 ^^ a s.2.2.2.2) = false
    rw [same.2]
    exact Bool.xor_self _

def closed (q : Analysis) : Bool :=
  q.2.any (fun s => q.1.contains ((s.2.2.1,s.2.2.2.1),s.2.2.2.2))

theorem closed_unsat {f : CNF Nat} (found : closed (analyze f) = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨s,hs,finished⟩ := List.any_eq_true.mp found
  have mixed := GlobalCut.recover_mixed model
  have pair := equal_ports mixed (analyzed_site hs)
  obtain ⟨r,hr,support⟩ := entry_names (List.contains_iff_mem.mp finished)
  obtain ⟨⟨x,hx,yes⟩,y,hy,no⟩ := mixed r hr
  have common (z : Nat) (hz : z ∈ r) : a z = a s.2.2.1 := by
    have used : z ∈ ([s.2.2.1,s.2.2.2.1,s.2.2.2.2] : List Nat) :=
      List.mem_toFinset.mp (support.symm ▸ List.mem_toFinset.mpr hz)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with first | second | third
    · exact congrArg a first
    · exact (congrArg a second).trans pair.1.symm
    · exact (congrArg a third).trans pair.2.symm
  exact Bool.false_ne_true (yes.symm.trans ((common x hx).trans ((common y hy).symm.trans no))).symm

def prepare (f : CNF Nat) : CNF Nat := BinaryQuotient.contract f (aliases (analyze f).2)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  exact (PairComponents.Barrier.dedup_sat _).trans
    ((exists_congr (fun a => by rw [HornPair.clean_eval])).trans
      (HornPair.quotientWith_sat (fun _ model _ used => learned_sound model used)))

def classify (p : CNF Nat × Analysis) : Option Bool :=
  if closed p.2 then some false else BinaryCoverProfile.solve (BinaryQuotient.contract p.1 (aliases p.2.2))

def solve (f : CNF Nat) : Option Bool := classify (f,analyze f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases found : closed (analyze f) = true
  · have equals : false = b := by simpa [solve,classify,found] using hit
    rw [← equals]
    simp [closed_unsat found]
  · have out : BinaryCoverProfile.solve (prepare f) = some b := by simpa [solve,classify,found,prepare] using hit
    exact (BinaryCoverProfile.solve_exact out).trans (prepare_sat f)

end CanonicalResidual.NAE.FanoIndex
