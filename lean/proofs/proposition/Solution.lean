import Mathlib
import Target

open PowerSeries Finset
open scoped PowerSeries

open CaldwellSecondDiagonal

theorem CaldwellSecondDiagonal.catalan_choose_difference (n : ℕ) :
    catalan (n + 1) = Nat.choose (2 * n + 2) (n + 1) - Nat.choose (2 * n + 2) n := by
  have c := succ_mul_catalan_eq_centralBinom (n + 1)
  change (n + 1 + 1) * catalan (n + 1) = Nat.choose (2 * (n + 1)) (n + 1) at c
  rw [show 2 * (n + 1) = 2 * n + 2 by omega] at c
  have q := Nat.choose_succ_right_eq (2 * n + 2) n
  rw [show 2 * n + 2 - n = n + 2 by omega] at q
  have aux : (n + 2) * Nat.choose (2 * n + 2) n =
      (n + 1) * Nat.choose (2 * n + 2) (n + 1) := by
    simpa only [Nat.mul_comm] using q.symm
  have lin : (n + 2) * (Nat.choose (2 * n + 2) n + catalan (n + 1)) =
      (n + 2) * Nat.choose (2 * n + 2) (n + 1) := by
    rw [Nat.mul_add, aux, c]
    ring
  have cancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 2) lin
  omega

theorem CaldwellSecondDiagonal.birth_eq_catalan_sub (n : ℕ) :
    birthCount n = catalan (n + 2) - catalan (n + 1) := by
  cases n with
  | zero => norm_num [birthCount, catalan_two]
  | succ n =>
    let a := 2 * n + 4
    have small : catalan (n + 2) = a.choose (n + 2) - a.choose (n + 1) := by
      convert catalan_choose_difference (n + 1) using 1
    have big : catalan (n + 3) = (a + 1 + 1).choose (n + 3) -
        (a + 1 + 1).choose (n + 2) := by
      convert catalan_choose_difference (n + 2) using 1
    have left : (a + 1 + 1).choose (n + 3) =
        a.choose (n + 1) + 2 * a.choose (n + 2) + a.choose (n + 3) := by
      rw [Nat.choose_succ_succ' (a + 1) (n + 2), Nat.choose_succ_succ' a (n + 1),
        Nat.choose_succ_succ' a (n + 2)]
      rw [show n + 1 + 1 = n + 2 by omega, show n + 2 + 1 = n + 3 by omega]
      omega
    have right : (a + 1 + 1).choose (n + 2) =
        a.choose n + 2 * a.choose (n + 1) + a.choose (n + 2) := by
      rw [Nat.choose_succ_succ' (a + 1) (n + 1), Nat.choose_succ_succ' a n,
        Nat.choose_succ_succ' a (n + 1)]
      rw [show n + 1 + 1 = n + 2 by omega]
      omega
    have symm : a.choose (n + 3) = a.choose (n + 1) :=
      Nat.choose_symm_of_eq_add (by dsimp [a]; omega)
    have mid : a.choose (n + 1) ≤ a.choose (n + 2) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [a]; omega)
    have monotone : a.choose n ≤ a.choose (n + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [a]; omega)
    change birthCount (n + 1) = catalan (n + 3) - catalan (n + 2)
    rw [big, small, left, right, symm]
    have hb : birthCount (n + 1) = a.choose (n + 1) - a.choose n := by
      simp [birthCount, a, Nat.mul_add]
    omega

noncomputable def CaldwellSecondDiagonal.CS : ℤ⟦X⟧ := PowerSeries.mk fun n => (catalan n : ℤ)

theorem CaldwellSecondDiagonal.cs_coeff (n : ℕ) : coeff n CS = catalan n := by simp [CS]

theorem CaldwellSecondDiagonal.catalanSeries : CS = 1 + X * (CS * CS) := by
  ext n
  cases n with
  | zero => simp [cs_coeff]
  | succ n =>
    simp only [map_add, cs_coeff, coeff_one, Nat.succ_ne_zero, ite_false, zero_add]
    rw [show (X : ℤ⟦X⟧) * (CS * CS) = (CS * CS) * X ^ 1 by simp [mul_comm]]
    rw [coeff_mul_X_pow, coeff_mul, catalan_succ']
    simp [cs_coeff]

theorem CaldwellSecondDiagonal.coeff_cs_sq (n : ℕ) : coeff n (CS * CS) = catalan (n + 1) := by
  rw [coeff_mul, catalan_succ']
  simp [cs_coeff]

theorem CaldwellSecondDiagonal.coeff_cs_cube (n : ℕ) : coeff n (CS ^ 3) =
    (catalan (n + 2) : ℤ) - catalan (n + 1) := by
  have rel : (CS * CS) - CS = (CS ^ 3) * X := by
    linear_combination CS * catalanSeries
  have h := congrArg (coeff (n + 1)) rel
  rw [map_sub, coeff_cs_sq, cs_coeff, coeff_succ_mul_X] at h
  exact h.symm

open PowerSeries Finset
open scoped PowerSeries

open CaldwellSecondDiagonal

def CaldwellSecondDiagonal.lettersAt : ℕ → ℕ
  | 0 => 3
  | n + 1 => catalan (n + 1) - catalan n

theorem CaldwellSecondDiagonal.catalan_le_next (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [catalan_succ]
  have h := Finset.single_le_sum
    (f := fun i : Fin (n + 1) => catalan i * catalan (n - i))
    (fun i _ => Nat.zero_le _) (mem_univ (0 : Fin (n + 1)))
  simpa using h

theorem CaldwellSecondDiagonal.coeff_birth (n : ℕ) : coeff n (CS ^ 3) = (birthCount n : ℤ) := by
  rw [coeff_cs_cube, birth_eq_catalan_sub, Nat.cast_sub (catalan_le_next (n + 1))]

private noncomputable def CaldwellSecondDiagonal.B : ℤ⟦X⟧ :=
  X * (2 + CS) - X * (X * CS)

private theorem CaldwellSecondDiagonal.coeff_B_zero : coeff 0 B = 0 := by simp [B]

private theorem CaldwellSecondDiagonal.coeff_B_succ (n : ℕ) : coeff (n + 1) B = lettersAt n := by
  unfold B
  rw [map_sub, coeff_succ_X_mul, coeff_succ_X_mul, map_add, cs_coeff]
  rw [← map_ofNat (PowerSeries.C : ℤ →+* ℤ⟦X⟧) 2, coeff_C]
  cases n with
  | zero => norm_num [lettersAt]
  | succ n =>
    rw [coeff_succ_X_mul, cs_coeff]
    simp [lettersAt, Nat.cast_sub (catalan_le_next n)]

private theorem CaldwellSecondDiagonal.bs_identity : (1 - B) * CS ^ 3 = 1 := by
  have h : 1 - B = (1 - X * CS) ^ 3 := by
    unfold B
    linear_combination (2 * X - X ^ 2 * CS) * catalanSeries
  have inv : (1 - X * CS) * CS = 1 := by
    linear_combination catalanSeries
  rw [h, ← mul_pow, inv, one_pow]

theorem CaldwellSecondDiagonal.birth_recurrence (n : ℕ) :
    birthCount (n + 1) = ∑ i ∈ range (n + 1), lettersAt i * birthCount (n - i) := by
  have rewrite : CS ^ 3 = 1 + B * CS ^ 3 := by
    linear_combination bs_identity
  have h := congrArg (coeff (n + 1)) rewrite
  rw [coeff_birth, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
    coeff_mul] at h
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i B * coeff j (CS ^ 3)), sum_range_succ'] at h
  simp only [coeff_B_zero, zero_mul, add_zero] at h
  suffices (birthCount (n + 1) : ℤ) =
      ∑ i ∈ range (n + 1), (lettersAt i : ℤ) * (birthCount (n - i) : ℤ) by
    exact_mod_cast this
  refine h.trans (sum_congr rfl fun i _ => ?_)
  rw [coeff_B_succ, coeff_birth]
  rw [show n + 1 - (i + 1) = n - i by omega]

open Finset


abbrev CaldwellWordTree.Letter := ℕ × ℕ
open CaldwellWordTree
abbrev CaldwellWordTree.Word := List Letter

def CaldwellWordTree.weight (w : Word) : ℕ := (w.map fun a => a.1 + 1).sum

def CaldwellWordTree.valid (alphabet : ℕ → ℕ) (w : Word) : Prop :=
  ∀ a ∈ w, a.2 < alphabet a.1

@[simp] theorem CaldwellWordTree.weight_nil : weight [] = 0 := rfl

@[simp] theorem CaldwellWordTree.weight_cons (a : Letter) (w : Word) :
    weight (a :: w) = a.1 + 1 + weight w := rfl

@[simp] theorem CaldwellWordTree.weight_append (u v : Word) : weight (u ++ v) = weight u + weight v := by
  simp [weight]

@[simp] theorem CaldwellWordTree.valid_nil (alphabet : ℕ → ℕ) : valid alphabet [] := by simp [valid]

@[simp] theorem CaldwellWordTree.valid_cons (alphabet : ℕ → ℕ) (a : Letter) (u : Word) :
    valid alphabet (a :: u) ↔ a.2 < alphabet a.1 ∧ valid alphabet u := by
  simp [valid]

@[simp] theorem CaldwellWordTree.valid_append (alphabet : ℕ → ℕ) (u v : Word) :
    valid alphabet (u ++ v) ↔ valid alphabet u ∧ valid alphabet v := by
  simp [valid, or_imp, forall_and]

theorem CaldwellWordTree.eq_nil_of_zero (w : Word) : weight w = 0 ↔ w = [] := by
  cases w <;> simp [weight_cons]

def CaldwellWordTree.insertLetter (i : ℕ) : ℕ × Word ↪ Word where
  toFun a := (i,a.1) :: a.2
  inj' := by
    rintro ⟨j,u⟩ ⟨k,v⟩ h
    change (i,j) :: u = (i,k) :: v at h
    simpa using h

def CaldwellWordTree.exactWords (alphabet : ℕ → ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => (range (n + 1)).biUnion fun i =>
    ((range (alphabet i)) ×ˢ exactWords alphabet (n - i)).map (insertLetter i)
termination_by n => n
decreasing_by omega

theorem CaldwellWordTree.mem_exactWords (alphabet : ℕ → ℕ) (n : ℕ) (w : Word) :
    w ∈ exactWords alphabet n ↔ weight w = n ∧ valid alphabet w := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases n with
    | zero => cases w <;> simp [exactWords, eq_nil_of_zero]
    | succ n =>
      rw [exactWords]
      constructor
      · intro mem
        rcases mem_biUnion.mp mem with ⟨i,hi,hmem⟩
        rcases mem_map.mp hmem with ⟨⟨j,v⟩,hv,rfl⟩
        rw [mem_product] at hv
        obtain ⟨length,good⟩ := (ih (n - i) (by omega) v).mp hv.2
        rw [mem_range] at hi
        change weight ((i,j) :: v) = n + 1 ∧ valid alphabet ((i,j) :: v)
        simp only [weight_cons, valid_cons, length]
        exact ⟨by omega, (mem_range.mp hv.1), good⟩
      · rintro ⟨hw,hv⟩
        cases w with
        | nil => simp at hw
        | cons a v =>
          rcases a with ⟨i,j⟩
          rw [weight_cons] at hw
          rw [valid_cons] at hv
          refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
          exact mem_map.mpr ⟨(j,v), mem_product.mpr ⟨mem_range.mpr hv.1,
            (ih (n - i) (by omega) v).mpr ⟨by omega,hv.2⟩⟩,rfl⟩

theorem CaldwellWordTree.exactWords_card (alphabet : ℕ → ℕ) (birth : ℕ → ℕ)
    (initial : birth 0 = 1)
    (recurrence : ∀ n, birth (n + 1) = ∑ i ∈ range (n + 1), alphabet i * birth (n - i))
    (n : ℕ) : (exactWords alphabet n).card = birth n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [exactWords, initial]
    | succ n =>
      rw [exactWords, recurrence, card_biUnion]
      · refine sum_congr rfl fun i _ => ?_
        rw [card_map, card_product, card_range, ih _ (by omega)]
      · intro i hi j hj distinct
        apply disjoint_left.mpr
        intro w hwi hwj
        rcases mem_map.mp hwi with ⟨⟨k,u⟩,_,h₁⟩
        rcases mem_map.mp hwj with ⟨⟨l,v⟩,_,h₂⟩
        have eq : (i,k) :: u = (j,l) :: v := h₁.trans h₂.symm
        exact distinct (congrArg Prod.fst (List.cons.inj eq).1)

def CaldwellWordTree.stageWords (alphabet : ℕ → ℕ) (n : ℕ) : Finset Word :=
  (range (n + 1)).biUnion (exactWords alphabet)

theorem CaldwellWordTree.mem_stageWords (alphabet : ℕ → ℕ) (n : ℕ) (w : Word) :
    w ∈ stageWords alphabet n ↔ weight w ≤ n ∧ valid alphabet w := by
  simp only [stageWords, mem_biUnion, mem_range, mem_exactWords]
  constructor
  · rintro ⟨k,hk,rfl,hv⟩
    exact ⟨by omega,hv⟩
  · rintro ⟨hw,hv⟩
    exact ⟨weight w, by omega,rfl,hv⟩

theorem CaldwellWordTree.stageWords_sdiff (alphabet : ℕ → ℕ) (n : ℕ) :
    stageWords alphabet (n + 1) \ stageWords alphabet n = exactWords alphabet (n + 1) := by
  ext w
  simp only [mem_sdiff, mem_stageWords, mem_exactWords]
  constructor
  · rintro ⟨⟨hw,hv⟩,old⟩
    have notOld : ¬ weight w ≤ n := fun h => old ⟨h,hv⟩
    exact ⟨by omega,hv⟩
  · rintro ⟨eq,hv⟩
    exact ⟨⟨by omega,hv⟩, fun h => by omega⟩

open Finset


def CaldwellWordTree.code : Word ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩

def CaldwellWordTree.decodeWord (n : ℕ) : Word := (Encodable.decode n).getD []

@[simp] theorem CaldwellWordTree.decode_code (w : Word) : decodeWord (code w) = w := by
  simp [decodeWord, code]

def CaldwellWordTree.vertices (alphabet : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (stageWords alphabet n).map code

def CaldwellWordTree.root : ℕ := code []

def CaldwellWordTree.parent (v : ℕ) : ℕ := code (decodeWord v).tail

def CaldwellWordTree.label (v : ℕ) : ℕ := weight (decodeWord v)

@[simp] theorem CaldwellWordTree.parent_code (w : Word) : parent (code w) = code w.tail := by
  simp [parent]

@[simp] theorem CaldwellWordTree.label_code (w : Word) : label (code w) = weight w := by
  simp [label]

theorem CaldwellWordTree.mem_vertices_code (alphabet : ℕ → ℕ) (n : ℕ) (w : Word) :
    code w ∈ vertices alphabet n ↔ weight w ≤ n ∧ valid alphabet w := by
  simp only [vertices, mem_map, mem_stageWords]
  constructor
  · rintro ⟨v,hv,eq⟩
    exact code.injective eq ▸ hv
  · exact fun h => ⟨w,h,rfl⟩

theorem CaldwellWordTree.represent_vertex {alphabet : ℕ → ℕ} {n v : ℕ} (hv : v ∈ vertices alphabet n) :
    code (decodeWord v) = v ∧ weight (decodeWord v) ≤ n ∧ valid alphabet (decodeWord v) := by
  rcases mem_map.mp hv with ⟨w,hw,rfl⟩
  rw [decode_code]
  exact ⟨rfl, (mem_stageWords alphabet n w).mp hw⟩

theorem CaldwellWordTree.starting_vertices (alphabet : ℕ → ℕ) : vertices alphabet 0 = {root} := by
  ext v
  constructor
  · intro h
    have hw := represent_vertex h
    have empty := (eq_nil_of_zero _).mp (Nat.eq_zero_of_le_zero hw.2.1)
    rw [empty] at hw
    exact mem_singleton.mpr hw.1.symm
  · intro h
    have eq := mem_singleton.mp h
    subst v
    exact (mem_vertices_code alphabet 0 []).mpr (by simp)

theorem CaldwellWordTree.vertices_step (alphabet : ℕ → ℕ) (n : ℕ) :
    vertices alphabet n ⊆ vertices alphabet (n + 1) := by
  intro v hv
  obtain ⟨eq,hw,hvalid⟩ := represent_vertex hv
  rw [← eq]
  exact (mem_vertices_code alphabet (n+1) (decodeWord v)).mpr ⟨by omega,hvalid⟩

theorem CaldwellWordTree.vertices_sdiff (alphabet : ℕ → ℕ) (n : ℕ) :
    vertices alphabet (n + 1) \ vertices alphabet n = (exactWords alphabet (n + 1)).map code := by
  simp only [vertices, ← Finset.map_sdiff, stageWords_sdiff]

theorem CaldwellWordTree.iterate_parent (w : Word) (d : ℕ) :
    (parent^[d]) (code w) = code (w.drop d) := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, parent_code, ih]
    cases w <;> simp

theorem CaldwellWordTree.vertex_has_parent {alphabet : ℕ → ℕ} {n v : ℕ} (h : v ∈ vertices alphabet n) :
    parent v ∈ vertices alphabet n ∧ ∃ d, (parent^[d]) v = root := by
  obtain ⟨eq,hw,hvalid⟩ := represent_vertex h
  let w := decodeWord v
  have tailSpec (word : Word) (bound : weight word ≤ n) (good : valid alphabet word) :
      weight word.tail ≤ n ∧ valid alphabet word.tail := by
    cases word with
    | nil => simp
    | cons a u =>
      rw [weight_cons] at bound
      simpa using (show weight u ≤ n ∧ valid alphabet u from
        ⟨by omega, (valid_cons alphabet a u).mp good |>.2⟩)
  have member : code w.tail ∈ vertices alphabet n :=
    (mem_vertices_code alphabet n w.tail).mpr (tailSpec w hw hvalid)
  refine ⟨member, w.length, ?_⟩
  rw [← eq, iterate_parent, List.drop_length]
  rfl

private theorem CaldwellWordTree.word_edge (u w : Word) :
    CaldwellSecondDiagonal.IsEdge root parent (code u) (code w) ↔ w ≠ [] ∧ w.tail = u := by
  simp [CaldwellSecondDiagonal.IsEdge, root, code.injective.eq_iff]

private theorem CaldwellWordTree.edge_append (u w v : Word) :
    (w ≠ [] ∧ w.tail = u) ↔ (w ++ v ≠ [] ∧ (w ++ v).tail = u ++ v) := by
  cases w with
  | nil =>
    simp only [ne_eq, not_true_eq_false, false_and, List.nil_append, false_iff]
    rintro ⟨hnil, eq⟩
    cases v with
    | nil => exact hnil rfl
    | cons a t =>
      have h := congrArg weight eq
      simp only [List.tail_cons, weight_append, weight_cons] at h
      omega
  | cons a w =>
    simp only [List.cons_append, List.tail_cons]
    exact ⟨fun h => ⟨by simp, congrArg (· ++ v) h.2⟩,
      fun h => ⟨by simp, List.append_left_injective v h.2⟩⟩

theorem CaldwellWordTree.shifted_subtree {alphabet : ℕ → ℕ} {n : ℕ} {v : Word}
    (hv : code v ∈ vertices alphabet n) :
    CaldwellSecondDiagonal.HasShiftedSubtree
      (vertices alphabet (n - weight v)) (vertices alphabet n) root parent label (code v) := by
  obtain ⟨wv,vgood⟩ := (mem_vertices_code alphabet n v).mp hv
  let SourceVertices := {u : ℕ // u ∈ vertices alphabet (n - weight v)}
  let TargetVertices := {u : ℕ // CaldwellSecondDiagonal.IsSubtreeVertex (vertices alphabet n) parent (code v) u}
  let send (u : SourceVertices) : TargetVertices := ⟨code (decodeWord u.val ++ v), by
    obtain ⟨_, wu, uGood⟩ := represent_vertex u.property
    refine ⟨?_, (decodeWord u.val).length, ?_⟩
    · apply (mem_vertices_code alphabet n _).mpr
      rw [weight_append, valid_append]
      exact ⟨by omega, uGood, vgood⟩
    · rw [iterate_parent, List.drop_left]⟩
  have sendInj : Function.Injective send := by
    intro u w eq
    apply Subtype.ext
    have e := List.append_left_injective v (code.injective (congrArg Subtype.val eq))
    exact (represent_vertex u.property).1.symm.trans
      ((congrArg code e).trans (represent_vertex w.property).1)
  have sendSurj : Function.Surjective send := by
    rintro ⟨z,hz⟩
    obtain ⟨member,d,step⟩ := hz
    obtain ⟨eq,wz,zgood⟩ := represent_vertex member
    rw [← eq, iterate_parent] at step
    have suffix := code.injective step
    let u := (decodeWord z).take d
    have appended : u ++ v = decodeWord z := by
      rw [← suffix]
      exact List.take_append_drop d (decodeWord z)
    have uMember : code u ∈ vertices alphabet (n - weight v) := by
      apply (mem_vertices_code alphabet _ _).mpr
      rw [← appended, weight_append] at wz
      rw [← appended, valid_append] at zgood
      exact ⟨by omega,zgood.1⟩
    refine ⟨⟨code u,uMember⟩, Subtype.ext ?_⟩
    change code (decodeWord (code u) ++ v) = z
    rw [decode_code, appended, eq]
  let equiv := Equiv.ofBijective send ⟨sendInj,sendSurj⟩
  refine ⟨equiv, ?_, ?_, ?_⟩
  · have hr := (mem_vertices_code alphabet (n - weight v) []).mpr (by simp)
    refine ⟨⟨root,hr⟩,rfl,?_⟩
    change code (decodeWord (code []) ++ v) = code v
    simp
  · intro a b
    obtain ⟨ha,_,_⟩ := represent_vertex a.property
    obtain ⟨hb,_,_⟩ := represent_vertex b.property
    change CaldwellSecondDiagonal.IsEdge root parent a.val b.val ↔
      CaldwellSecondDiagonal.IsEdge root parent
        (code (decodeWord a.val ++ v)) (code (decodeWord b.val ++ v))
    conv_lhs => rw [← ha, ← hb]
    rw [word_edge, word_edge]
    exact edge_append _ _ _
  · intro a
    change label (code (decodeWord a.val ++ v)) = label a.val + label (code v)
    simp [label]

theorem CaldwellWordTree.leaf_last {alphabet : ℕ → ℕ} (hasOne : 0 < alphabet 0) {n v : ℕ}
    (hv : v ∈ vertices alphabet n)
    (leaf : ∀ w ∈ vertices alphabet n, ¬ CaldwellSecondDiagonal.IsEdge root parent v w) :
    label v = n := by
  obtain ⟨eq,hw,good⟩ := represent_vertex hv
  have actual : label v = weight (decodeWord v) := rfl
  by_contra notEq
  have smaller : weight (decodeWord v) + 1 ≤ n := by omega
  let child := (0,0) :: decodeWord v
  have childMem : code child ∈ vertices alphabet n := by
    apply (mem_vertices_code alphabet n child).mpr
    exact ⟨by simpa [child, Nat.add_comm] using smaller, (valid_cons _ _ _).mpr ⟨hasOne,good⟩⟩
  apply leaf _ childMem
  rw [← eq, word_edge]
  exact ⟨List.cons_ne_nil _ _, rfl⟩

open Finset


theorem CaldwellWordTree.second_diagonal_action_tree : wishpool_target_prop := by
  let alphabet := CaldwellSecondDiagonal.lettersAt
  refine ⟨vertices alphabet, root, parent, label, starting_vertices alphabet,
    label_code [], parent_code [], ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨vertices_step alphabet n, ?_, ?_⟩
    · rw [vertices_sdiff, card_map]
      exact exactWords_card alphabet CaldwellSecondDiagonal.birthCount (by decide)
        CaldwellSecondDiagonal.birth_recurrence (n + 1)
    · intro v hv
      rw [vertices_sdiff] at hv
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
      rw [label_code]
      exact ((mem_exactWords alphabet (n + 1) w).mp hw).1
  · exact fun _ _ => vertex_has_parent
  · intro n v hv
    obtain ⟨eq,_,_⟩ := represent_vertex hv
    let w := decodeWord v
    refine ⟨n - weight w, Nat.sub_le _ _, ?_⟩
    rw [← eq] at hv ⊢
    exact shifted_subtree hv
  · exact fun _ _ => leaf_last (by decide : 0 < alphabet 0)


theorem wishpool_solution : wishpool_target_prop :=
  CaldwellWordTree.second_diagonal_action_tree
