import ResidualPairedNAEProjectionHardness
import ResidualNAEGlobalCutNative
import ResidualSemanticSupportBinaryQuotientNative

/-! A three-vertex seed determines the rest of a Fano configuration in a linear row bank. -/
namespace CanonicalResidual.NAE.FanoIndex

open Cslib.Logic.PL
open NAE.PairedPivot (fanoWire)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
  (shared_names_force_same_support)

abbrev Pair := Nat × Nat
abbrev Entry := Pair × Nat
abbrev Index := List Entry
abbrev Triple := Nat × Nat × Nat
abbrev Site := Triple × (Nat × Triple)

def emit : List Nat → Index
  | [a,b,c] => [((a,b),c),((b,a),c),((a,c),b),((c,a),b),((b,c),a),((c,b),a)]
  | _ => []

def index (rows : Rows) : Index := rows.flatMap emit

def read (p : Index × Pair) : Nat :=
  ((p.1.find? (fun e => e.1 == p.2)).map Prod.snd).getD 0

def fill (q : Index × Triple) : Site :=
  let a := q.2.1
  let b := q.2.2.1
  let c := q.2.2.2
  let u := read (q.1,(a,b))
  let v := read (q.1,(a,c))
  let w := read (q.1,(b,c))
  (q.2,read (q.1,(u,c)),(u,v,w))

def requirements (s : Site) : Index :=
  let a := s.1.1
  let b := s.1.2.1
  let c := s.1.2.2
  let d := s.2.1
  let u := s.2.2.1
  let v := s.2.2.2.1
  let w := s.2.2.2.2
  [((a,b),u),((u,c),d),((a,c),v),((b,d),v),((a,d),w),((b,c),w)]

def valid (q : Index × Site) : Bool := (requirements q.2).all q.1.contains

def nameAt (s : Site) : Nat → Nat
  | 1 => s.2.2.1
  | 2 => s.2.2.2.1
  | 3 => s.2.2.2.2
  | 4 => s.1.1
  | 5 => s.1.2.1
  | 6 => s.1.2.2
  | 7 => s.2.1
  | _ => 0

def rowsAt (s : Site) : Rows := fanoWire.rows.map (List.map (nameAt s))

def seeds (names : List Nat) : List Triple :=
  names.flatMap fun a => names.flatMap fun b => names.map fun c => (a,b,c)

def sites (p : Index × List Nat) : List Site :=
  ((seeds p.2).map (fun seed => fill (p.1,seed))).filter (fun t => valid (p.1,t))

private theorem emit_names {r : List Nat} {a b c : Nat} (used : ((a,b),c) ∈ emit r) :
    ∀ v : Nat,v ∈ [a,b,c] ↔ v ∈ r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> simp [emit] at used
  rcases used with h | h | h | h | h | h <;> rcases h with ⟨⟨rfl,rfl⟩,rfl⟩ <;>
    simp [or_comm,or_left_comm]

theorem entry_names {rs : Rows} {a b c : Nat} (used : ((a,b),c) ∈ index rs) :
    ∃ r ∈ rs, [a,b,c].toFinset = r.toFinset := by
  obtain ⟨r,hr,tag⟩ := List.mem_flatMap.mp used
  exact ⟨r,hr,Finset.ext fun v => by simpa using emit_names tag v⟩

private theorem emit_from_perm {r : List Nat} {a b c : Nat} (shape : [a,b,c].Perm r)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ((a,b),c) ∈ emit r := by
  obtain ⟨u,v,w,rfl⟩ := List.length_eq_three.mp shape.length_eq.symm
  have ha : a ∈ [u,v,w] := shape.mem_iff.mp (by simp)
  have hb : b ∈ [u,v,w] := shape.mem_iff.mp (by simp)
  have hc : c ∈ [u,v,w] := shape.mem_iff.mp (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> simp_all [emit]

theorem entry_of_support {rs : Rows} {a b c : Nat} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {r : List Nat} (hr : r ∈ rs) (unique : r.Nodup) (support : r.toFinset = {a,b,c}) :
    ((a,b),c) ∈ index rs := by
  have seen : [a,b,c].Perm r := (List.perm_ext_iff_of_nodup (by simp [ab,ac,bc]) unique).mpr (by
    intro x
    have same : x ∈ ([a,b,c] : List Nat).toFinset ↔ x ∈ r.toFinset := by
      rw [support]
      simp
    simpa using same)
  exact List.mem_flatMap.mpr ⟨r,hr,emit_from_perm seen ab ac bc⟩

def Functional (table : Index) : Prop :=
  ∀ a b c d : Nat,((a,b),c) ∈ table → ((a,b),d) ∈ table → c = d

theorem read_correct {table : Index} (functional : Functional table)
    {a b c : Nat} (used : ((a,b),c) ∈ table) : read (table,(a,b)) = c := by
  unfold read
  cases first : table.find? (fun x => x.1 == (a,b)) with
  | none =>
    have no := List.find?_eq_none.mp first _ used
    simp at no
  | some e =>
    obtain ⟨⟨x,y⟩,z⟩ := e
    have pair : (x,y) = (a,b) := beq_iff_eq.mp (List.find?_some (p := fun e : Entry => e.1 == (a,b)) first)
    cases pair
    have same := functional _ _ _ _ (List.mem_of_find?_eq_some first) used
    simpa [first] using same

theorem fills_valid_site {table : Index} {s : Site} (functional : Functional table)
    (present : valid (table,s) = true) : fill (table,s.1) = s := by
  obtain ⟨⟨a,b,c⟩,d,u,v,w⟩ := s
  have every := List.all_eq_true.mp present
  have pair (x y z : Nat) (used : ((x,y),z) ∈ requirements ((a,b,c),d,u,v,w)) :
      read (table,(x,y)) = z :=
    read_correct functional (List.contains_iff_mem.mp (every _ used))
  have first := pair a b u (by simp [requirements])
  have second := pair a c v (by simp [requirements])
  have third := pair b c w (by simp [requirements])
  have last := pair u c d (by simp [requirements])
  simp only [fill,first,second,third,last]

theorem valid_site_found {table : Index} {names : List Nat} {s : Site} (functional : Functional table)
    (present : valid (table,s) = true) (a : s.1.1 ∈ names) (b : s.1.2.1 ∈ names) (c : s.1.2.2 ∈ names) :
    s ∈ sites (table,names) := by
  have seed : s.1 ∈ seeds names := List.mem_flatMap.mpr ⟨_,a,List.mem_flatMap.mpr ⟨_,b,
    List.mem_map.mpr ⟨_,c,Prod.eta _⟩⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,seed,fills_valid_site functional present⟩,present⟩

theorem seed_count (ns : List Nat) : (seeds ns).length = ns.length^3 := by
  have flat {A B : Type} (xs : List A) (g : A → List B) (k : Nat) (size : ∀ i, (g i).length = k) :
      (xs.flatMap g).length = xs.length*k := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [size,ih,Nat.add_mul,Nat.add_comm]
  unfold seeds
  rw [flat _ _ (ns.length*ns.length) (fun _ => flat _ _ _ (fun _ => List.length_map _))]
  ring

theorem index_count {rs : Rows} (width : ∀ r ∈ rs,r.length = 3) : (index rs).length = 6*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (width r List.mem_cons_self)
    have rest := ih fun q hq => width q (List.mem_cons_of_mem _ hq)
    change (emit [a,b,c] ++ index rs).length = _
    rw [List.length_append,rest]
    simp [emit,Nat.mul_succ,Nat.add_comm]

theorem all_mixed_at_site {rs : Rows} {a : Nat → Bool} (model : GlobalCut.AllMixed rs a)
    {s : Site} (fits : valid (index rs,s) = true) : GlobalCut.AllMixed (rowsAt s) a := by
  obtain ⟨⟨i,j,k⟩,t,u,v,w⟩ := s
  have every := List.all_eq_true.mp fits
  have mixed (x y z : Nat) (tag : ((x,y),z) ∈ requirements ((i,j,k),t,u,v,w)) :
      (∃ v ∈ [x,y,z], a v = true) ∧ (∃ v ∈ [x,y,z], a v = false) := by
    obtain ⟨r,hr,eq⟩ := entry_names (List.contains_iff_mem.mp (every _ tag))
    have same (q : Nat) : q ∈ r ↔ q ∈ [x,y,z] := by
      rw [← List.mem_toFinset,← eq,List.mem_toFinset]
    obtain ⟨⟨h,hh,val⟩,l,hl,no⟩ := model r hr
    exact ⟨⟨h,(same h).mp hh,val⟩,l,(same l).mp hl,no⟩
  intro r hr
  simp only [rowsAt,fanoWire,fanoTriples,List.tail_cons,List.map_cons,List.map_nil,nameAt,
    List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [List.mem_cons,List.not_mem_nil,or_false,or_comm,or_left_comm] using
      mixed i j u (by simp [requirements])
  · simpa only [List.mem_cons,List.not_mem_nil,or_false,or_comm,or_left_comm] using
      mixed u k t (by simp [requirements])
  · simpa only [List.mem_cons,List.not_mem_nil,or_false,or_comm,or_left_comm] using
      mixed i k v (by simp [requirements])
  · simpa only [List.mem_cons,List.not_mem_nil,or_false,or_comm,or_left_comm] using
      mixed j t v (by simp [requirements])
  · simpa only [List.mem_cons,List.not_mem_nil,or_false,or_comm,or_left_comm] using
      mixed i t w (by simp [requirements])
  · simpa only [List.mem_cons,List.not_mem_nil,or_false,or_comm,or_left_comm] using
      mixed j k w (by simp [requirements])

theorem local_ports {s : Site} {a : Nat → Bool} (rendered : (encodeRows (rowsAt s)).eval a = true) :
    a s.2.2.1 = a s.2.2.2.1 ∧ a s.2.2.1 = a s.2.2.2.2 := by
  have col := (encodeRows_coloring _ _).mp rendered
  rw [rowsAt,edgesOf_rename,fanoWire.represents,renamed_coloring] at col
  have equal (x y : Nat) (hx : x ∈ fanoWire.deleted) (hy : y ∈ fanoWire.deleted) :
      (a ∘ nameAt s) x = (a ∘ nameAt s) y :=
    (removed_ports_models fanoWire.uncolorable fanoWire.colorable hx hy _ _).mp ⟨_,col,rfl,rfl⟩
  exact ⟨equal 1 2 (by decide +kernel) (by decide +kernel),equal 1 3 (by decide +kernel) (by decide +kernel)⟩

theorem equal_ports {rs : Rows} {s : Site} {a : Nat → Bool} (model : GlobalCut.AllMixed rs a)
    (fits : valid (index rs,s) = true) :
    a s.2.2.1 = a s.2.2.2.1 ∧ a s.2.2.1 = a s.2.2.2.2 :=
  local_ports ((GlobalCut.encodedRows_exact _ _).mpr (all_mixed_at_site model fits))

end CanonicalResidual.NAE.FanoIndex
