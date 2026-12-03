/-
  Formalization of the complete resolution of ARXP-30028 Part 1, Problem 5
  (arXiv:2304.10570v1, Section 1.2):
  "Determine the maximum possible value of reg(X) for the regularity of an
   irredundant scheme apolar to a form f in S^d V."

  Pure Lean 4 (v4.36.0) formalization with zero external imports and only
  standard axioms [propext, Classical.choice, Quot.sound].
-/

-- ============================================================================
-- Section 1: Characteristic-zero fields and basic factorial helper
-- ============================================================================

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_zero : fact 0 = 1 := rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos m) ih

class CharZeroField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  ofNat : Nat → K
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ n, ofNat (n + 1) = add (ofNat n) one
  ofNat_ne_zero : ∀ n, n ≠ 0 → ofNat n ≠ zero

namespace CharZeroField

section FieldLemmas
variable {K : Type} [CharZeroField K]

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem mul_zero (a : K) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem inv_mul (a : K) (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv a ha]

theorem one_ne_zero : (one : K) ≠ zero := by
  have h1 := ofNat_ne_zero (K := K) 1 (by omega)
  rw [ofNat_succ, ofNat_zero, zero_add] at h1
  exact h1

theorem ofNat_fact_ne_zero (n : Nat) : ofNat (K := K) (fact n) ≠ zero :=
  ofNat_ne_zero (fact n) (Nat.ne_of_gt (fact_pos n))

end FieldLemmas

end CharZeroField

-- ============================================================================
-- Section 2: Finite sums over Fin n
-- ============================================================================

section FinSum
variable {K : Type} [CharZeroField K]

def finSum : ∀ {n : Nat}, (Fin n → K) → K
  | 0, _ => CharZeroField.zero
  | n + 1, f => CharZeroField.add
      (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_zero (n : Nat) :
    finSum (K := K) (fun _ : Fin n => CharZeroField.zero) = CharZeroField.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih, CharZeroField.zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => CharZeroField.add (f i) (g i)) =
    CharZeroField.add (finSum f) (finSum g) := by
  induction n with
  | zero =>
    simp only [finSum]
    rw [CharZeroField.zero_add]
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    rw [CharZeroField.add_assoc, CharZeroField.add_assoc]
    congr 1
    rw [← CharZeroField.add_assoc, ← CharZeroField.add_assoc]
    congr 1
    rw [CharZeroField.add_comm]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    CharZeroField.mul c (finSum f) = finSum (fun i => CharZeroField.mul c (f i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact CharZeroField.mul_zero c
  | succ m ih =>
    simp only [finSum]
    rw [CharZeroField.left_distrib, ih]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    CharZeroField.mul (finSum f) c = finSum (fun i => CharZeroField.mul (f i) c) := by
  rw [CharZeroField.mul_comm, finSum_mul_left]
  congr 1
  funext i
  exact CharZeroField.mul_comm c (f i)

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  congr 1
  funext i
  exact h i

theorem finSum_eq_zero {n : Nat} (f : Fin n → K)
    (hf : ∀ i : Fin n, f i = CharZeroField.zero) :
    finSum f = CharZeroField.zero := by
  rw [finSum_congr hf, finSum_zero]

theorem finSum_eq_single {n : Nat} (f : Fin n → K) (k : Fin n)
    (hk : ∀ i : Fin n, i ≠ k → f i = CharZeroField.zero) :
    finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hkm : k.val = m
    · have hk_eq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hkm
      rw [hk_eq]
      have hprev : finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          CharZeroField.zero := by
        apply finSum_eq_zero
        intro i
        apply hk
        intro heq
        have hval : i.val = m := by
          have := congrArg Fin.val heq
          simpa [hk_eq] using this
        omega
      rw [hprev, CharZeroField.zero_add]
    · have hk_lt : k.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkm
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = CharZeroField.zero := by
        apply hk
        intro heq
        have := congrArg Fin.val heq
        exact hkm this.symm
      rw [hlast, CharZeroField.add_zero]
      have hsub := ih (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hk_lt⟩ (by
        intro i hi
        apply hk
        intro heq
        have hval : i.val = k.val := congrArg Fin.val heq
        exact hi (Fin.ext hval))
      exact hsub

theorem finSum_swap {n m : Nat} (f : Fin n → Fin m → K) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (finSum_zero (K := K) m).symm
  | succ n' ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_window {N : Nat} (off len : Nat) (hle : off + len ≤ N) (g : Nat → K) :
    finSum (fun k : Fin N =>
      if off ≤ k.val ∧ k.val < off + len then g k.val else CharZeroField.zero) =
    finSum (fun j : Fin len => g (off + j.val)) := by
  induction len with
  | zero =>
    simp only [finSum]
    apply finSum_eq_zero
    intro k
    split
    · next h => exfalso; omega
    · rfl
  | succ len' ih =>
    have ih' := ih (by omega)
    simp only [finSum]
    rw [← ih']
    have hsplit :
        (fun k : Fin N => if off ≤ k.val ∧ k.val < off + (len' + 1) then g k.val else CharZeroField.zero) =
        (fun k : Fin N => CharZeroField.add
          (if off ≤ k.val ∧ k.val < off + len' then g k.val else CharZeroField.zero)
          (if k.val = off + len' then g (off + len') else CharZeroField.zero)) := by
      funext k
      split <;> split <;> split
      · next h1 h2 h3 => exfalso; omega
      · exact (CharZeroField.add_zero _).symm
      · next h1 h2 h3 =>
        rw [show k.val = off + len' by omega]
        exact (CharZeroField.zero_add _).symm
      · next h1 h2 h3 => exfalso; omega
      · next h1 h2 h3 => exfalso; omega
      · next h1 h2 h3 => exfalso; omega
      · next h1 h2 h3 => exfalso; omega
      · exact (CharZeroField.zero_add _).symm
    rw [hsplit, finSum_add]
    congr 1
    rw [finSum_eq_single _ ⟨off + len', by omega⟩]
    · split
      · rfl
      · next h => exfalso; apply h; rfl
    · intro k hk
      have hkne : k.val ≠ off + len' := fun h => hk (Fin.ext h)
      split
      · next h => exfalso; exact hkne h
      · rfl

end FinSum

-- ============================================================================
-- Section 3: The Artinian Gorenstein algebra R_N = K[y2] / (y2^N)
-- ============================================================================

section TruncPoly
variable {K : Type} [CharZeroField K]

/-- Element of K[y2]/(y2^N) represented by coefficients 0 .. N-1. -/
def TruncPoly (K : Type) (N : Nat) := Fin N → K

def tpZero {N : Nat} : TruncPoly K N := fun _ => CharZeroField.zero

def tpAdd {N : Nat} (p q : TruncPoly K N) : TruncPoly K N :=
  fun i => CharZeroField.add (p i) (q i)

def tpSmul {N : Nat} (c : K) (p : TruncPoly K N) : TruncPoly K N :=
  fun i => CharZeroField.mul c (p i)

def tpBasis {N : Nat} (m : Nat) : TruncPoly K N :=
  fun i => if i.val = m then CharZeroField.one else CharZeroField.zero

def tpMul {N : Nat} (p q : TruncPoly K N) : TruncPoly K N :=
  fun m => finSum (fun i : Fin N =>
    if h : i.val ≤ m.val then
      CharZeroField.mul (p i) (q ⟨m.val - i.val, by omega⟩)
    else
      CharZeroField.zero)

theorem tpMul_basis_left {N : Nat} (a : Nat) (ha : a < N) (q : TruncPoly K N) :
    tpMul (tpBasis a) q = fun m => if h : a ≤ m.val then q ⟨m.val - a, by omega⟩ else CharZeroField.zero := by
  funext m
  simp only [tpMul, tpBasis]
  rw [finSum_eq_single _ ⟨a, ha⟩]
  · simp only [↓reduceIte]
    split
    · exact CharZeroField.one_mul _
    · rfl
  · intro i hi
    have hne : i.val ≠ a := fun heq => hi (Fin.ext heq)
    by_cases hle : i.val ≤ m.val
    · rw [dif_pos hle, if_neg hne, CharZeroField.zero_mul]
    · rw [dif_neg hle]

theorem tpMul_smul_left {N : Nat} (c : K) (p q : TruncPoly K N) :
    tpMul (tpSmul c p) q = tpSmul c (tpMul p q) := by
  funext m
  simp only [tpMul, tpSmul]
  rw [finSum_mul_left]
  apply finSum_congr
  intro i
  split
  · exact CharZeroField.mul_assoc c (p i) _
  · exact (CharZeroField.mul_zero c).symm

theorem tpBasis_ne_zero {N : Nat} (m : Nat) (hm : m < N) :
    tpBasis (K := K) (N := N) m ≠ tpZero := by
  intro h
  have hval := congrFun h ⟨m, hm⟩
  simp only [tpBasis, tpZero, ↓reduceIte] at hval
  exact CharZeroField.one_ne_zero hval

def Ideal {N : Nat} (I : TruncPoly K N → Prop) : Prop :=
  I tpZero ∧
  (∀ p q, I p → I q → I (tpAdd p q)) ∧
  (∀ r p, I p → I (tpMul r p))

section MinSupport
open Classical

noncomputable def findMinSupport {N : Nat} (p : TruncPoly K N) : Nat → Option (Fin N)
  | 0 => none
  | m + 1 =>
    match findMinSupport p m with
    | some idx => some idx
    | none =>
      if h : m < N then
        if p ⟨m, h⟩ ≠ CharZeroField.zero then some ⟨m, h⟩ else none
      else none

theorem findMinSupport_none_iff {N : Nat} (p : TruncPoly K N) (u : Nat) (hu : u ≤ N)
    (hnone : findMinSupport p u = none) :
    ∀ j : Fin N, j.val < u → p j = CharZeroField.zero := by
  induction u with
  | zero => intro j hj; omega
  | succ m ih =>
    simp only [findMinSupport] at hnone
    cases hrec : findMinSupport p m with
    | some prev => rw [hrec] at hnone; cases hnone
    | none =>
      rw [hrec] at hnone
      dsimp at hnone
      by_cases hm : m < N
      · rw [dif_pos hm] at hnone
        by_cases hnz : p ⟨m, hm⟩ ≠ CharZeroField.zero
        · rw [if_pos hnz] at hnone; cases hnone
        · have hpz : p ⟨m, hm⟩ = CharZeroField.zero :=
            Classical.byContradiction (fun hne => hnz hne)
          intro j hj
          by_cases hjm : j.val = m
          · have hj_eq : j = ⟨m, hm⟩ := Fin.ext hjm
            rw [hj_eq]; exact hpz
          · exact ih (by omega) hrec j (by omega)
      · exfalso; omega

theorem findMinSupport_spec {N : Nat} (p : TruncPoly K N) (u : Nat) (hu : u ≤ N) (idx : Fin N)
    (hfind : findMinSupport p u = some idx) :
    idx.val < u ∧ p idx ≠ CharZeroField.zero ∧
    ∀ j : Fin N, j.val < idx.val → p j = CharZeroField.zero := by
  induction u generalizing idx with
  | zero => simp [findMinSupport] at hfind
  | succ m ih =>
    simp only [findMinSupport] at hfind
    cases hrec : findMinSupport p m with
    | some prev =>
      rw [hrec] at hfind
      injection hfind with heq
      subst heq
      obtain ⟨h1, h2, h3⟩ := ih (by omega) prev hrec
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    | none =>
      rw [hrec] at hfind
      dsimp at hfind
      by_cases hm : m < N
      · rw [dif_pos hm] at hfind
        by_cases hnz : p ⟨m, hm⟩ ≠ CharZeroField.zero
        · rw [if_pos hnz] at hfind
          injection hfind with heq
          subst heq
          refine ⟨Nat.lt_succ_self m, hnz, ?_⟩
          exact findMinSupport_none_iff p m (by omega) hrec
        · rw [if_neg hnz] at hfind; cases hfind
      · rw [dif_neg hm] at hfind; cases hfind

theorem exists_min_support {N : Nat} (p : TruncPoly K N) (hp : p ≠ tpZero) :
    ∃ idx : Fin N, p idx ≠ CharZeroField.zero ∧
      ∀ j : Fin N, j.val < idx.val → p j = CharZeroField.zero := by
  cases h : findMinSupport p N with
  | some idx =>
    obtain ⟨_, h2, h3⟩ := findMinSupport_spec p N (Nat.le_refl N) idx h
    exact ⟨idx, h2, h3⟩
  | none =>
    exfalso
    apply hp
    funext j
    exact findMinSupport_none_iff p N (Nat.le_refl N) h j j.isLt

theorem socle_in_nonzero_ideal {L : Nat} {I : TruncPoly K (L + 1) → Prop}
    (hI : Ideal I) (p : TruncPoly K (L + 1)) (hpI : I p) (hp0 : p ≠ tpZero) :
    I (tpBasis L) := by
  obtain ⟨idx, hpnz, hmin⟩ := exists_min_support p hp0
  have hshift_lt : L - idx.val < L + 1 := by omega
  let r : TruncPoly K (L + 1) :=
    tpSmul (CharZeroField.inv (p idx)) (tpBasis (L - idx.val))
  have hrp : I (tpMul r p) := hI.2.2 r p hpI
  have heq : tpMul r p = tpBasis L := by
    change tpMul (tpSmul (CharZeroField.inv (p idx)) (tpBasis (L - idx.val))) p = tpBasis L
    rw [tpMul_smul_left, tpMul_basis_left (L - idx.val) hshift_lt p]
    funext m
    simp only [tpSmul, tpBasis]
    by_cases hmL : m.val = L
    · have hle : L - idx.val ≤ m.val := by omega
      have hidx_lt : idx.val ≤ L := Nat.le_of_lt_succ idx.isLt
      rw [if_pos hmL, dif_pos hle]
      have hidx_eq : (⟨m.val - (L - idx.val), by omega⟩ : Fin (L + 1)) = idx := by
        apply Fin.ext; dsimp; omega
      rw [hidx_eq]
      exact CharZeroField.inv_mul (p idx) hpnz
    · rw [if_neg hmL]
      by_cases hle : L - idx.val ≤ m.val
      · rw [dif_pos hle]
        have hlt_idx : (⟨m.val - (L - idx.val), by omega⟩ : Fin (L + 1)).val < idx.val := by
          dsimp; omega
        rw [hmin ⟨m.val - (L - idx.val), by omega⟩ hlt_idx]
        exact CharZeroField.mul_zero _
      · rw [dif_neg hle]
        exact CharZeroField.mul_zero _
  rw [heq] at hrp
  exact hrp

end MinSupport
end TruncPoly

-- ============================================================================
-- Section 4: Trivariate Homogeneous Polynomials and Differential Apolarity
-- ============================================================================

section HomogPoly
variable {K : Type} [CharZeroField K]

/-- Homogeneous polynomial of degree t in (x0, y1, y2), indexed by (b, c)
    of y1^b y2^c with b + c <= t (x0 exponent is a = t - b - c). -/
def Form3 (K : Type) (t : Nat) := Nat → Nat → K

def form3Monom {t : Nat} (b0 c0 : Nat) : Form3 K t :=
  fun b c => if b = b0 ∧ c = c0 then CharZeroField.one else CharZeroField.zero

def form3IsZero {t : Nat} (D : Form3 K t) : Prop :=
  ∀ b c, b + c ≤ t → D b c = CharZeroField.zero

/-- Coefficient of x0^a' y1^b' y2^c' in D(partial) applied to F (deg D = t <= d = deg F). -/
def derivCoeff {d t : Nat} (F : Form3 K d) (D : Form3 K t) (a' b' c' : Nat) : K :=
  finSum (fun b : Fin (t + 1) =>
    finSum (fun c : Fin (t + 1) =>
      if b.val + c.val ≤ t then
        let a := t - b.val - c.val
        let num := (fact (a + a') / fact a') *
                   (fact (b.val + b') / fact b') *
                   (fact (c.val + c') / fact c')
        CharZeroField.mul (D b.val c.val)
          (CharZeroField.mul (CharZeroField.ofNat num) (F (b.val + b') (c.val + c')))
      else
        CharZeroField.zero))

def Annihilates {d : Nat} (F : Form3 K d) (t : Nat) (D : Form3 K t) : Prop :=
  d < t ∨ ∀ a' b' c', a' + b' + c' = d - t → derivCoeff F D a' b' c' = CharZeroField.zero

theorem annihilates_of_isZero {d t : Nat} (F : Form3 K d) (D : Form3 K t)
    (hD : form3IsZero D) : Annihilates F t D := by
  by_cases hgt : d < t
  · exact Or.inl hgt
  · right
    intro a' b' c' _
    simp only [derivCoeff]
    apply finSum_eq_zero
    intro b
    apply finSum_eq_zero
    intro c
    split
    · next hbc =>
      rw [hD b.val c.val hbc, CharZeroField.zero_mul]
    · rfl

/-- Smooth Fermat form F = x0^d + y1^d + y2^d of degree d >= 1. -/
def fermatForm3 (d : Nat) : Form3 K d :=
  fun b c =>
    if (b = 0 ∧ c = 0) ∨ (b = d ∧ c = 0) ∨ (b = 0 ∧ c = d)
    then CharZeroField.one
    else CharZeroField.zero

/-- Pure power form F = y1^d of degree d >= 1. -/
def pureY1Form3 (d : Nat) : Form3 K d :=
  form3Monom d 0

theorem y1_pow_not_annihilates_fermat {d : Nat} (_hd : 1 ≤ d) :
    ¬ Annihilates (K := K) (fermatForm3 d) d (form3Monom (t := d) d 0) := by
  intro h
  rcases h with hlt | hzero
  · omega
  · have h0 := hzero 0 0 0 (by omega)
    simp only [derivCoeff] at h0
    have hinner : ∀ b : Fin (d + 1),
        finSum (fun c : Fin (d + 1) =>
          if b.val + c.val ≤ d then
            CharZeroField.mul (form3Monom (K := K) (t := d) d 0 b.val c.val)
              (CharZeroField.mul
                (CharZeroField.ofNat
                  ((fact ((d - b.val - c.val) + 0) / fact 0) *
                   (fact (b.val + 0) / fact 0) *
                   (fact (c.val + 0) / fact 0)))
                (fermatForm3 (K := K) d (b.val + 0) (c.val + 0)))
          else CharZeroField.zero) =
        if b.val = d then CharZeroField.ofNat (fact d) else CharZeroField.zero := by
      intro b
      by_cases hbd : b.val = d
      · rw [if_pos hbd]
        rw [finSum_eq_single _ ⟨0, Nat.succ_pos d⟩]
        · have hle : b.val + (0 : Nat) ≤ d := by omega
          rw [if_pos hle]
          simp only [form3Monom, hbd, ↓reduceIte, and_self, CharZeroField.one_mul,
            fermatForm3, Nat.sub_self, Nat.add_zero, fact_zero, Nat.div_one,
            Nat.one_mul, Nat.mul_one, or_true, true_or, CharZeroField.mul_one]
        · intro c hc
          have hcnz : c.val ≠ 0 := fun heq => hc (Fin.ext heq)
          have hgt : ¬ (b.val + c.val ≤ d) := by omega
          rw [if_neg hgt]
      · rw [if_neg hbd]
        apply finSum_eq_zero
        intro c
        split
        · simp only [form3Monom, hbd, false_and, ↓reduceIte, CharZeroField.zero_mul]
        · rfl
    have houter : finSum (fun b : Fin (d + 1) =>
        finSum (fun c : Fin (d + 1) =>
          if b.val + c.val ≤ d then
            CharZeroField.mul (form3Monom (K := K) (t := d) d 0 b.val c.val)
              (CharZeroField.mul
                (CharZeroField.ofNat
                  ((fact ((d - b.val - c.val) + 0) / fact 0) *
                   (fact (b.val + 0) / fact 0) *
                   (fact (c.val + 0) / fact 0)))
                (fermatForm3 (K := K) d (b.val + 0) (c.val + 0)))
          else CharZeroField.zero)) = CharZeroField.ofNat (fact d) := by
      rw [finSum_congr hinner]
      rw [finSum_eq_single _ ⟨d, Nat.lt_succ_self d⟩]
      · simp
      · intro b hb
        have hne : b.val ≠ d := fun heq => hb (Fin.ext heq)
        simp [hne]
    rw [houter] at h0
    exact CharZeroField.ofNat_fact_ne_zero d h0

theorem y1_pow_not_annihilates_pureY1 {d : Nat} (_hd : 1 ≤ d) :
    ¬ Annihilates (K := K) (pureY1Form3 d) d (form3Monom (t := d) d 0) := by
  intro h
  rcases h with hlt | hzero
  · omega
  · have h0 := hzero 0 0 0 (by omega)
    simp only [derivCoeff] at h0
    have hinner : ∀ b : Fin (d + 1),
        finSum (fun c : Fin (d + 1) =>
          if b.val + c.val ≤ d then
            CharZeroField.mul (form3Monom (K := K) (t := d) d 0 b.val c.val)
              (CharZeroField.mul
                (CharZeroField.ofNat
                  ((fact ((d - b.val - c.val) + 0) / fact 0) *
                   (fact (b.val + 0) / fact 0) *
                   (fact (c.val + 0) / fact 0)))
                (pureY1Form3 (K := K) d (b.val + 0) (c.val + 0)))
          else CharZeroField.zero) =
        if b.val = d then CharZeroField.ofNat (fact d) else CharZeroField.zero := by
      intro b
      by_cases hbd : b.val = d
      · rw [if_pos hbd]
        rw [finSum_eq_single _ ⟨0, Nat.succ_pos d⟩]
        · have hle : b.val + (0 : Nat) ≤ d := by omega
          rw [if_pos hle]
          simp only [form3Monom, pureY1Form3, hbd, ↓reduceIte, and_self,
            CharZeroField.one_mul, Nat.sub_self, Nat.add_zero, fact_zero,
            Nat.div_one, Nat.one_mul, Nat.mul_one, CharZeroField.mul_one]
        · intro c hc
          have hcnz : c.val ≠ 0 := fun heq => hc (Fin.ext heq)
          have hgt : ¬ (b.val + c.val ≤ d) := by omega
          rw [if_neg hgt]
      · rw [if_neg hbd]
        apply finSum_eq_zero
        intro c
        split
        · simp only [form3Monom, hbd, false_and, ↓reduceIte, CharZeroField.zero_mul]
        · rfl
    have houter : finSum (fun b : Fin (d + 1) =>
        finSum (fun c : Fin (d + 1) =>
          if b.val + c.val ≤ d then
            CharZeroField.mul (form3Monom (K := K) (t := d) d 0 b.val c.val)
              (CharZeroField.mul
                (CharZeroField.ofNat
                  ((fact ((d - b.val - c.val) + 0) / fact 0) *
                   (fact (b.val + 0) / fact 0) *
                   (fact (c.val + 0) / fact 0)))
                (pureY1Form3 (K := K) d (b.val + 0) (c.val + 0)))
          else CharZeroField.zero)) = CharZeroField.ofNat (fact d) := by
      rw [finSum_congr hinner]
      rw [finSum_eq_single _ ⟨d, Nat.lt_succ_self d⟩]
      · simp
      · intro b hb
        have hne : b.val ≠ d := fun heq => hb (Fin.ext heq)
        simp [hne]
    rw [houter] at h0
    exact CharZeroField.ofNat_fact_ne_zero d h0

end HomogPoly

-- ============================================================================
-- Section 5: The Evaluation Map ev_{d,k,t} for X_{d,k} and Main Theorems
-- ============================================================================

section SchemeXdk
variable {K : Type} [CharZeroField K]

/-- Evaluation map from homogeneous forms of degree t in (x0, y1, y2) to
    R_{d,k} = K[y2] / (y2^{dk+1}), sending x0^(t-b-c) y1^b y2^c to y2^{k*b + c}. -/
def evForm3 (d k t : Nat) (D : Form3 K t) : TruncPoly K (d * k + 1) :=
  fun m =>
    finSum (fun b : Fin (t + 1) =>
      finSum (fun c : Fin (t + 1) =>
        if b.val + c.val ≤ t ∧ k * b.val + c.val = m.val then
          D b.val c.val
        else
          CharZeroField.zero))

/-- Saturated homogeneous ideal I_{X_{d,k}} in degree t. -/
def inIdealXdk (d k t : Nat) (D : Form3 K t) : Prop :=
  evForm3 d k t D = tpZero

/-- Multiplication by x0 on Form3: shifts degree from t to t+1 without changing (b,c). -/
def mulX0 {t : Nat} (D : Form3 K t) : Form3 K (t + 1) :=
  fun b c => if b + c ≤ t then D b c else CharZeroField.zero

/-- Saturation with respect to x0: ev(x0 * D) = ev(D). -/
theorem evForm3_mulX0 (d k t : Nat) (D : Form3 K t) :
    evForm3 d k (t + 1) (mulX0 D) = evForm3 d k t D := by
  funext m
  simp only [evForm3]
  rw [finSum]
  have hlast_b : finSum (fun c : Fin (t + 2) =>
      if (t + 1) + c.val ≤ t + 1 ∧ k * (t + 1) + c.val = m.val then
        mulX0 D (t + 1) c.val
      else CharZeroField.zero) = CharZeroField.zero := by
    apply finSum_eq_zero
    intro c
    split
    · simp only [mulX0]
      split
      · next h2 => exfalso; omega
      · rfl
    · rfl
  rw [hlast_b, CharZeroField.add_zero]
  apply finSum_congr
  intro b
  rw [finSum]
  have hlast_c : (if b.val + (t + 1) ≤ t + 1 ∧ k * b.val + (t + 1) = m.val then
      mulX0 D b.val (t + 1)
    else CharZeroField.zero) = CharZeroField.zero := by
    split
    · simp only [mulX0]
      split
      · next h2 => exfalso; omega
      · rfl
    · rfl
  rw [hlast_c, CharZeroField.add_zero]
  apply finSum_congr
  intro c
  simp only [mulX0]
  by_cases hbc : b.val + c.val ≤ t
  · have hbc1 : b.val + c.val ≤ t + 1 := by omega
    rw [if_pos hbc]
    by_cases heq : k * b.val + c.val = m.val
    · rw [if_pos ⟨hbc1, heq⟩, if_pos ⟨hbc, heq⟩]
    · rw [if_neg (fun ⟨_, h⟩ => heq h), if_neg (fun ⟨_, h⟩ => heq h)]
  · have h1 : ¬ (b.val + c.val ≤ t ∧ k * b.val + c.val = m.val) := fun ⟨h, _⟩ => hbc h
    rw [if_neg h1]
    by_cases h2 : b.val + c.val ≤ t + 1 ∧ k * b.val + c.val = m.val
    · rw [if_pos h2, if_neg hbc]
    · rw [if_neg h2]

theorem evForm3_monom (d k t b0 c0 : Nat) (hbc : b0 + c0 ≤ t) :
    evForm3 (K := K) d k t (form3Monom b0 c0) = tpBasis (k * b0 + c0) := by
  funext m
  simp only [evForm3, form3Monom, tpBasis]
  rw [finSum_eq_single _ ⟨b0, by omega⟩]
  · rw [finSum_eq_single _ ⟨c0, by omega⟩]
    · by_cases heq : k * b0 + c0 = m.val
      · have heq2 : m.val = k * b0 + c0 := heq.symm
        rw [if_pos ⟨hbc, heq⟩, if_pos ⟨rfl, rfl⟩, if_pos heq2]
      · have heq2 : m.val ≠ k * b0 + c0 := fun h => heq h.symm
        rw [if_neg (fun ⟨_, h⟩ => heq h), if_neg heq2]
    · intro c hc
      have hcne : c.val ≠ c0 := fun h => hc (Fin.ext h)
      by_cases hcond : b0 + c.val ≤ t ∧ k * b0 + c.val = m.val
      · rw [if_pos hcond, if_neg (fun ⟨_, h⟩ => hcne h)]
      · rw [if_neg hcond]
  · intro b hb
    have hbne : b.val ≠ b0 := fun h => hb (Fin.ext h)
    apply finSum_eq_zero
    intro c
    by_cases hcond : b.val + c.val ≤ t ∧ k * b.val + c.val = m.val
    · rw [if_pos hcond, if_neg (fun ⟨h, _⟩ => hbne h)]
    · rw [if_neg hcond]

/-- Key arithmetic injectivity: if k > d and b1+c1 <= d and b2+c2 <= d,
    then k*b1 + c1 = k*b2 + c2 implies b1 = b2 and c1 = c2. -/
theorem base_k_inj {d k b1 c1 b2 c2 : Nat} (hk : d < k)
    (h1 : b1 + c1 ≤ d) (h2 : b2 + c2 ≤ d)
    (heq : k * b1 + c1 = k * b2 + c2) : b1 = b2 ∧ c1 = c2 := by
  have hc1 : c1 < k := by omega
  have hc2 : c2 < k := by omega
  have hba : b1 = b2 := by
    by_cases hlt : b1 < b2
    · have : k * b1 + c1 < k * b2 := by
        have hstep : b1 + 1 ≤ b2 := hlt
        have hkmul : k * (b1 + 1) ≤ k * b2 := Nat.mul_le_mul_left k hstep
        rw [Nat.mul_add, Nat.mul_one] at hkmul
        omega
      omega
    · by_cases hgt : b2 < b1
      · have : k * b2 + c2 < k * b1 := by
          have hstep : b2 + 1 ≤ b1 := hgt
          have hkmul : k * (b2 + 1) ≤ k * b1 := Nat.mul_le_mul_left k hstep
          rw [Nat.mul_add, Nat.mul_one] at hkmul
          omega
        omega
      · omega
  subst hba
  omega

/-- Theorem 1 (Vanishing in degree <= d):
    For d >= 1, k > d, t <= d, ev_{d,k,t} is injective on homogeneous forms of degree t. -/
theorem evForm3_inj_le_d {d k t : Nat} (hk : d < k) (ht : t ≤ d)
    (D : Form3 K t) (hev : inIdealXdk d k t D) :
    form3IsZero D := by
  intro b0 c0 hbc0
  have hm_lt : k * b0 + c0 < d * k + 1 := by
    have hb0_le : b0 ≤ k * b0 := by
      cases k with
      | zero => omega
      | succ k' =>
        calc b0 = 1 * b0 := (Nat.one_mul b0).symm
          _ ≤ (k' + 1) * b0 := Nat.mul_le_mul_right b0 (Nat.succ_pos k')
    have hc0_le : c0 ≤ k * c0 := by
      cases k with
      | zero => omega
      | succ k' =>
        calc c0 = 1 * c0 := (Nat.one_mul c0).symm
          _ ≤ (k' + 1) * c0 := Nat.mul_le_mul_right c0 (Nat.succ_pos k')
    have h1 : k * b0 + c0 ≤ k * (b0 + c0) := by
      rw [Nat.mul_add]
      omega
    have h2 : k * (b0 + c0) ≤ k * d := Nat.mul_le_mul_left k (by omega)
    rw [Nat.mul_comm k d] at h2
    omega
  have hzero := congrFun hev ⟨k * b0 + c0, hm_lt⟩
  simp only [evForm3, tpZero] at hzero
  have heq_single :
      finSum (fun b : Fin (t + 1) =>
        finSum (fun c : Fin (t + 1) =>
          if b.val + c.val ≤ t ∧ k * b.val + c.val = k * b0 + c0 then
            D b.val c.val
          else CharZeroField.zero)) = D b0 c0 := by
    rw [finSum_eq_single _ ⟨b0, by omega⟩]
    · rw [finSum_eq_single _ ⟨c0, by omega⟩]
      · rw [if_pos ⟨hbc0, rfl⟩]
      · intro c hc
        have hcne : c.val ≠ c0 := fun h => hc (Fin.ext h)
        split
        · next h =>
          exfalso
          have hsame : k * b0 + c.val = k * b0 + c0 := h.2
          exact hcne (by omega)
        · rfl
    · intro b hb
      have hbne : b.val ≠ b0 := fun h => hb (Fin.ext h)
      apply finSum_eq_zero
      intro c
      split
      · next h =>
        exfalso
        have ⟨hb_eq, _⟩ := base_k_inj hk (by omega : b.val + c.val ≤ d) (by omega : b0 + c0 ≤ d) h.2
        exact hbne hb_eq
      · rfl
  rw [heq_single] at hzero
  exact hzero

/-- Corollary (Apolarity of X_{d,k} to EVERY degree-d form F):
    For any F in S^d V, I_{X_{d,k}} <= Ann(F). -/
theorem apolar_Xdk (d k : Nat) (hk : d < k) (F : Form3 K d) :
    ∀ t (D : Form3 K t), inIdealXdk d k t D → Annihilates F t D := by
  intro t D hD
  by_cases ht : t ≤ d
  · exact annihilates_of_isZero F D (evForm3_inj_le_d hk ht D hD)
  · exact Or.inl (Nat.lt_of_not_le ht)

/-- Theorem 2 (Irredundancy of X_{d,k} for F = x0^d + y1^d + y2^d and F = y1^d):
    Any proper subscheme X' < X_{d,k}, corresponding to a nonzero ideal K_sub of R_{d,k},
    contains y1^d in degree d, which does NOT annihilate F. -/
theorem irredundant_Xdk_fermat (d k : Nat) (hd : 1 ≤ d)
    {K_sub : TruncPoly K (d * k + 1) → Prop}
    (hK : Ideal K_sub) (p : TruncPoly K (d * k + 1)) (hpK : K_sub p) (hp0 : p ≠ tpZero) :
    K_sub (evForm3 d k d (form3Monom (t := d) d 0)) ∧
    ¬ Annihilates (K := K) (fermatForm3 d) d (form3Monom (t := d) d 0) := by
  refine ⟨?_, y1_pow_not_annihilates_fermat hd⟩
  have hkd : k * d + 0 = d * k := by rw [Nat.add_zero, Nat.mul_comm]
  have hev : evForm3 (K := K) d k d (form3Monom (t := d) d 0) = tpBasis (d * k) := by
    rw [evForm3_monom d k d d 0 (by omega), hkd]
  rw [hev]
  exact socle_in_nonzero_ideal hK p hpK hp0

theorem irredundant_Xdk_pureY1 (d k : Nat) (hd : 1 ≤ d)
    {K_sub : TruncPoly K (d * k + 1) → Prop}
    (hK : Ideal K_sub) (p : TruncPoly K (d * k + 1)) (hpK : K_sub p) (hp0 : p ≠ tpZero) :
    K_sub (evForm3 d k d (form3Monom (t := d) d 0)) ∧
    ¬ Annihilates (K := K) (pureY1Form3 d) d (form3Monom (t := d) d 0) := by
  refine ⟨?_, y1_pow_not_annihilates_pureY1 hd⟩
  have hkd : k * d + 0 = d * k := by rw [Nat.add_zero, Nat.mul_comm]
  have hev : evForm3 (K := K) d k d (form3Monom (t := d) d 0) = tpBasis (d * k) := by
    rw [evForm3_monom d k d d 0 (by omega), hkd]
  rw [hev]
  exact socle_in_nonzero_ideal hK p hpK hp0

/-- Theorem 3a (Lower bound on regularity):
    For d >= 1, k > d, and any t < d + k - 2, the basis element y2^{dk-1} is NOT in
    the image of ev_{d,k,t}. Hence H_{X_{d,k}}(t) < dk + 1 = deg(X_{d,k}). -/
theorem not_surjective_before_reg (d k t : Nat) (hd : 1 ≤ d) (hk : d < k)
    (ht : t < d + k - 2) :
    ∀ D : Form3 K t, evForm3 d k t D ≠ tpBasis (d * k - 1) := by
  intro D heq
  have hm_lt : d * k - 1 < d * k + 1 := by
    have : 1 ≤ d * k := Nat.mul_pos hd (by omega)
    omega
  have hval := congrFun heq ⟨d * k - 1, hm_lt⟩
  simp only [evForm3, tpBasis, ↓reduceIte] at hval
  have hzero : finSum (fun b : Fin (t + 1) =>
      finSum (fun c : Fin (t + 1) =>
        if b.val + c.val ≤ t ∧ k * b.val + c.val = d * k - 1 then
          D b.val c.val
        else CharZeroField.zero)) = CharZeroField.zero := by
    apply finSum_eq_zero
    intro b
    apply finSum_eq_zero
    intro c
    split
    · next h =>
      exfalso
      obtain ⟨hbc_le, hcomb⟩ := h
      have hdk : 1 ≤ d * k := Nat.mul_pos hd (by omega)
      by_cases hbd : d ≤ b.val
      · have hmul : d * k ≤ k * b.val := by
          rw [Nat.mul_comm d k]
          exact Nat.mul_le_mul_left k hbd
        omega
      · have h1 : b.val ≤ d - 1 := by omega
        have hgap : k * (d - 1 - b.val) + k + k * b.val = d * k := by
          have : (d - 1 - b.val) + 1 + b.val = d := by omega
          calc k * (d - 1 - b.val) + k + k * b.val
              = k * ((d - 1 - b.val) + 1 + b.val) := by
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
            _ = k * d := by rw [this]
            _ = d * k := Nat.mul_comm k d
        have hc_eq : c.val = k * (d - 1 - b.val) + (k - 1) := by omega
        have hge : d - 1 - b.val ≤ k * (d - 1 - b.val) := by
          have hk1 : 1 ≤ k := by omega
          calc d - 1 - b.val = 1 * (d - 1 - b.val) := (Nat.one_mul _).symm
            _ ≤ k * (d - 1 - b.val) := Nat.mul_le_mul_right _ hk1
        omega
    · rfl
  rw [hzero] at hval
  exact CharZeroField.one_ne_zero hval.symm

/-- Theorem 3b (Exact stabilization at t >= d + k - 2):
    For d >= 1, k > d, and any t >= d + k - 2, EVERY basis element y2^m (m <= d*k)
    is hit by ev_{d,k,t} of a single monomial. Hence H_{X_{d,k}}(t) = dk + 1. -/
theorem surjective_from_reg (d k t : Nat) (hd : 1 ≤ d) (hk : d < k)
    (ht : d + k - 2 ≤ t) (m : Nat) (hm : m ≤ d * k) :
    ∃ D : Form3 K t, evForm3 d k t D = tpBasis m := by
  by_cases htop : m = d * k
  · subst htop
    refine ⟨form3Monom d 0, ?_⟩
    have hdt : d + 0 ≤ t := by omega
    have hkd : k * d + 0 = d * k := by rw [Nat.add_zero, Nat.mul_comm]
    rw [evForm3_monom d k t d 0 hdt, hkd]
  · have hm_lt : m < k * d := by rw [Nat.mul_comm]; omega
    let b0 := m / k
    let c0 := m % k
    have hk_pos : 0 < k := by omega
    have hb0_lt : b0 < d := Nat.div_lt_of_lt_mul hm_lt
    have hc0_lt : c0 < k := Nat.mod_lt m hk_pos
    have hdiv : k * b0 + c0 = m := Nat.div_add_mod m k
    have hbc_le : b0 + c0 ≤ t := by omega
    refine ⟨form3Monom b0 c0, ?_⟩
    rw [evForm3_monom d k t b0 c0 hbc_le, hdiv]

/-- Unboundedness theorem: for every degree d >= 1 and every bound B : Nat,
    there exists k > d such that X_{d,k} is apolar to F = x0^d + y1^d + y2^d,
    irredundant for F, and has regularity d + k - 2 > B. -/
theorem regularity_unbounded_for_irredundant_apolar (d B : Nat) (hd : 1 ≤ d) :
    ∃ k : Nat, d < k ∧ B < d + k - 2 ∧
      (∀ t (D : Form3 K t), inIdealXdk (K := K) d k t D → Annihilates (fermatForm3 d) t D) ∧
      (∀ {K_sub : TruncPoly K (d * k + 1) → Prop},
        Ideal K_sub → ∀ p, K_sub p → p ≠ tpZero →
        K_sub (evForm3 d k d (form3Monom (t := d) d 0)) ∧
        ¬ Annihilates (K := K) (fermatForm3 d) d (form3Monom (t := d) d 0)) ∧
      (∀ t, t < d + k - 2 → ∀ D : Form3 K t, evForm3 (K := K) d k t D ≠ tpBasis (d * k - 1)) ∧
      (∀ t, d + k - 2 ≤ t → ∀ m, m ≤ d * k → ∃ D : Form3 K t, evForm3 (K := K) d k t D = tpBasis m) := by
  let k := d + B + 3
  refine ⟨k, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact apolar_Xdk d k (by omega) (fermatForm3 d)
  · intro K_sub hK p hpK hp0
    exact irredundant_Xdk_fermat d k hd hK p hpK hp0
  · intro t ht D
    exact not_surjective_before_reg d k t hd (by omega) ht D
  · intro t ht m hm
    exact surjective_from_reg d k t hd (by omega) ht m hm

end SchemeXdk

-- ============================================================================
-- Section 6: Complete Dichotomy for dim(V) = 2 (Binary Forms on P^1)
-- ============================================================================

section BinaryCase
variable {K : Type} [CharZeroField K]

/-- Homogeneous binary polynomial of degree r in (z0, z1), as coeff of z0^(r-i) z1^i. -/
def Poly2 (K : Type) (r : Nat) := Fin (r + 1) → K

def poly2Zero {r : Nat} : Poly2 K r := fun _ => CharZeroField.zero

def poly2IsZero {r : Nat} (p : Poly2 K r) : Prop :=
  ∀ i : Fin (r + 1), p i = CharZeroField.zero

def poly2Mul {r1 r2 : Nat} (p : Poly2 K r1) (q : Poly2 K r2) : Poly2 K (r1 + r2) :=
  fun m => finSum (fun i : Fin (r1 + 1) =>
    if h : i.val ≤ m.val ∧ m.val - i.val ≤ r2 then
      CharZeroField.mul (p i) (q ⟨m.val - i.val, by omega⟩)
    else CharZeroField.zero)

def lin2 (a b : K) : Poly2 K 1 :=
  fun i => if i.val = 0 then a else b

def inPrincipalIdeal2 {r : Nat} (G : Poly2 K r) (t : Nat) (Q : Poly2 K t) : Prop :=
  if r ≤ t then
    ∃ H : Poly2 K (t - r), ∀ m : Fin (t + 1),
      Q m = poly2Mul G H ⟨m.val, by omega⟩
  else
    poly2IsZero Q

theorem principal_ideal2_vanishes_below {r : Nat} (G : Poly2 K r) (t : Nat) (ht : t < r)
    (Q : Poly2 K t) (hQ : inPrincipalIdeal2 G t Q) : poly2IsZero Q := by
  simp only [inPrincipalIdeal2] at hQ
  split at hQ
  · next h => exfalso; omega
  · exact hQ

theorem poly2Mul_zero_right {r1 r2 : Nat} (p : Poly2 K r1) (m : Fin (r1 + r2 + 1)) :
    poly2Mul p (poly2Zero (K := K) (r := r2)) m = CharZeroField.zero := by
  simp only [poly2Mul, poly2Zero]
  apply finSum_eq_zero
  intro i
  split
  · exact CharZeroField.mul_zero _
  · rfl

theorem poly2Mul_assoc {r1 r2 r3 : Nat} (p : Poly2 K r1) (q : Poly2 K r2) (s : Poly2 K r3)
    (m : Fin ((r1 + r2) + r3 + 1)) :
    poly2Mul (poly2Mul p q) s m =
    poly2Mul p (poly2Mul q s) ⟨m.val, by omega⟩ := by
  simp only [poly2Mul]
  have hlhs :
      finSum (fun k : Fin (r1 + r2 + 1) =>
        if hk : k.val ≤ m.val ∧ m.val - k.val ≤ r3 then
          CharZeroField.mul
            (finSum (fun i : Fin (r1 + 1) =>
              if hi : i.val ≤ k.val ∧ k.val - i.val ≤ r2 then
                CharZeroField.mul (p i) (q ⟨k.val - i.val, by omega⟩)
              else CharZeroField.zero))
            (s ⟨m.val - k.val, by omega⟩)
        else CharZeroField.zero) =
      finSum (fun k : Fin (r1 + r2 + 1) =>
        finSum (fun i : Fin (r1 + 1) =>
          if h : k.val ≤ m.val ∧ m.val - k.val ≤ r3 ∧ i.val ≤ k.val ∧ k.val - i.val ≤ r2 then
            CharZeroField.mul (p i) (CharZeroField.mul (q ⟨k.val - i.val, by omega⟩) (s ⟨m.val - k.val, by omega⟩))
          else CharZeroField.zero)) := by
    apply finSum_congr
    intro k
    split
    · next hk =>
      rw [finSum_mul_right]
      apply finSum_congr
      intro i
      split <;> split
      · exact CharZeroField.mul_assoc _ _ _
      · next hi hnot => exfalso; exact hnot ⟨hk.1, hk.2, hi.1, hi.2⟩
      · next hi hnot => exfalso; exact hi ⟨hnot.2.2.1, hnot.2.2.2⟩
      · exact CharZeroField.zero_mul _
    · next hk =>
      symm
      apply finSum_eq_zero
      intro i
      split
      · next hnot => exfalso; exact hk ⟨hnot.1, hnot.2.1⟩
      · rfl
  have hrhs :
      finSum (fun i : Fin (r1 + 1) =>
        if hi : i.val ≤ m.val ∧ m.val - i.val ≤ r2 + r3 then
          CharZeroField.mul (p i)
            (finSum (fun j : Fin (r2 + 1) =>
              if hj : j.val ≤ m.val - i.val ∧ (m.val - i.val) - j.val ≤ r3 then
                CharZeroField.mul (q j) (s ⟨(m.val - i.val) - j.val, by omega⟩)
              else CharZeroField.zero))
        else CharZeroField.zero) =
      finSum (fun i : Fin (r1 + 1) =>
        finSum (fun j : Fin (r2 + 1) =>
          if h : i.val ≤ m.val ∧ m.val - i.val ≤ r2 + r3 ∧ j.val ≤ m.val - i.val ∧ (m.val - i.val) - j.val ≤ r3 then
            CharZeroField.mul (p i) (CharZeroField.mul (q j) (s ⟨(m.val - i.val) - j.val, by omega⟩))
          else CharZeroField.zero)) := by
    apply finSum_congr
    intro i
    split
    · next hi =>
      rw [finSum_mul_left]
      apply finSum_congr
      intro j
      split <;> split
      · rfl
      · next hj hnot => exfalso; exact hnot ⟨hi.1, hi.2, hj.1, hj.2⟩
      · next hj hnot => exfalso; exact hj ⟨hnot.2.2.1, hnot.2.2.2⟩
      · exact CharZeroField.mul_zero _
    · next hi =>
      symm
      apply finSum_eq_zero
      intro j
      split
      · next hnot => exfalso; exact hi ⟨hnot.1, hnot.2.1⟩
      · rfl
  rw [hlhs, hrhs, finSum_swap]
  apply finSum_congr
  intro i
  let g : Nat → K := fun k =>
    if h : k ≤ m.val ∧ m.val - k ≤ r3 ∧ i.val ≤ k ∧ k - i.val ≤ r2 then
      CharZeroField.mul (p i) (CharZeroField.mul (q ⟨k - i.val, by omega⟩) (s ⟨m.val - k, by omega⟩))
    else CharZeroField.zero
  have h1 : finSum (fun k : Fin (r1 + r2 + 1) =>
        if h : k.val ≤ m.val ∧ m.val - k.val ≤ r3 ∧ i.val ≤ k.val ∧ k.val - i.val ≤ r2 then
          CharZeroField.mul (p i) (CharZeroField.mul (q ⟨k.val - i.val, by omega⟩) (s ⟨m.val - k.val, by omega⟩))
        else CharZeroField.zero) =
      finSum (fun k : Fin (r1 + r2 + 1) =>
        if i.val ≤ k.val ∧ k.val < i.val + (r2 + 1) then g k.val else CharZeroField.zero) := by
    apply finSum_congr
    intro k
    split <;> split
    · next h1 _ =>
      dsimp only [g]
      rw [dif_pos h1]
    · next h1 hwin => exfalso; exact hwin ⟨h1.2.2.1, by omega⟩
    · next h1 hwin =>
      dsimp only [g]
      rw [dif_neg h1]
    · rfl
  rw [h1, finSum_window i.val (r2 + 1) (by omega) g]
  apply finSum_congr
  intro j
  simp only [g]
  split <;> split
  · have hq_eq : (⟨(i.val + j.val) - i.val, by omega⟩ : Fin (r2 + 1)) = j := by
      apply Fin.ext; dsimp; omega
    have hs_eq : (⟨m.val - (i.val + j.val), by omega⟩ : Fin (r3 + 1)) = ⟨(m.val - i.val) - j.val, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hq_eq, hs_eq]
  · next h1 h2 => exfalso; exact h2 ⟨by omega, by omega, by omega, by omega⟩
  · next h1 h2 => exfalso; exact h1 ⟨by omega, by omega, by omega, by omega⟩
  · rfl

theorem poly2Mul_const_one {r1 r2 : Nat} (p : Poly2 K r1) (h0 : r2 = 0)
    (H : Poly2 K r2) (hH : ∀ i, H i = CharZeroField.one) (m : Fin (r1 + 1)) :
    poly2Mul p H ⟨m.val, by omega⟩ = p m := by
  simp only [poly2Mul]
  rw [finSum_eq_single _ m]
  · have hcond : m.val ≤ m.val ∧ m.val - m.val ≤ r2 := by omega
    rw [dif_pos hcond, hH _, CharZeroField.mul_one]
  · intro i hi
    have hine : i.val ≠ m.val := fun h => hi (Fin.ext h)
    have hnot : ¬ (i.val ≤ m.val ∧ m.val - i.val ≤ r2) := by omega
    rw [dif_neg hnot]

/-- If G = G' * L with deg(G') = r' >= d + 1 and deg(L) = 1, then (G) < (G') strictly
    and (G') vanishes in all degrees <= d, hence V(G') is a strictly smaller subscheme
    still apolar to every degree-d binary form. -/
theorem binary_not_irredundant_above_d_plus_1 {d r' : Nat} (hr' : d + 1 ≤ r')
    (G' : Poly2 K r') (hG' : ¬ poly2IsZero G') (a b : K) :
    let G : Poly2 K (r' + 1) := poly2Mul G' (lin2 a b)
    (∀ t (Q : Poly2 K t), inPrincipalIdeal2 G t Q → inPrincipalIdeal2 G' t Q) ∧
    (inPrincipalIdeal2 G' r' G' ∧ ¬ inPrincipalIdeal2 G r' G') ∧
    (∀ t, t ≤ d → ∀ Q : Poly2 K t, inPrincipalIdeal2 G' t Q → poly2IsZero Q) := by
  intro G
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro t Q hQ
    simp only [inPrincipalIdeal2] at hQ ⊢
    split at hQ
    · next ht =>
      have ht' : r' ≤ t := by omega
      split
      · obtain ⟨H, hH⟩ := hQ
        refine ⟨fun m => poly2Mul (lin2 a b) H ⟨m.val, by omega⟩, ?_⟩
        intro m
        rw [hH m]
        have hassoc := poly2Mul_assoc G' (lin2 a b) H ⟨m.val, by omega⟩
        dsimp only [G]
        rw [hassoc]
        simp only [poly2Mul]
        apply finSum_congr
        intro i
        by_cases h1 : i.val ≤ m.val ∧ m.val - i.val ≤ 1 + (t - (r' + 1))
        · have h2 : i.val ≤ m.val ∧ m.val - i.val ≤ t - r' := by omega
          rw [dif_pos h1, dif_pos h2]
        · have h2 : ¬ (i.val ≤ m.val ∧ m.val - i.val ≤ t - r') := by omega
          rw [dif_neg h1, dif_neg h2]
      · next hnot => exfalso; exact hnot ht'
    · next ht =>
      by_cases ht' : r' ≤ t
      · split
        · refine ⟨poly2Zero, ?_⟩
          intro m
          rw [hQ m]
          exact (poly2Mul_zero_right G' ⟨m.val, by omega⟩).symm
        · next hnot => exfalso; exact hnot ht'
      · split
        · next h => exfalso; exact ht' h
        · exact hQ
  · simp only [inPrincipalIdeal2]
    split
    · refine ⟨fun _ => CharZeroField.one, ?_⟩
      intro m
      exact (poly2Mul_const_one G' (Nat.sub_self r') (fun _ => CharZeroField.one) (fun _ => rfl) m).symm
    · next h => exfalso; exact h (Nat.le_refl r')
  · intro hmem
    simp only [inPrincipalIdeal2] at hmem
    split at hmem
    · next h => exfalso; omega
    · exact hG' hmem
  · intro t ht Q hQ
    exact principal_ideal2_vanishes_below G' t (by omega) Q hQ

/-- Sharpness in dim V = 2: V(z0^{d+1}) has degree d + 1, vanishes in degrees <= d,
    and every subscheme V(z0^m) (m <= d) contains z0^d in degree d. -/
def monomZ0 (r : Nat) : Poly2 K r :=
  fun i => if i.val = 0 then CharZeroField.one else CharZeroField.zero

theorem binary_sharpness_monomZ0 (d : Nat) :
    (∀ t, t ≤ d → ∀ Q : Poly2 K t, inPrincipalIdeal2 (K := K) (monomZ0 (d + 1)) t Q → poly2IsZero Q) ∧
    (∀ m, m ≤ d → inPrincipalIdeal2 (K := K) (monomZ0 m) d (monomZ0 d)) := by
  refine ⟨?_, ?_⟩
  · intro t ht Q hQ
    exact principal_ideal2_vanishes_below (monomZ0 (d + 1)) t (by omega) Q hQ
  · intro m hm
    simp only [inPrincipalIdeal2]
    split
    · refine ⟨monomZ0 (K := K) (d - m), ?_⟩
      intro idx
      simp only [poly2Mul, monomZ0]
      rw [finSum_eq_single _ ⟨0, Nat.succ_pos m⟩]
      · by_cases hidx : idx.val = 0
        · have hcond : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).val ≤ idx.val ∧
              idx.val - (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).val ≤ d - m := by
            dsimp; omega
          rw [dif_pos hcond, if_pos rfl, CharZeroField.one_mul, if_pos hidx, if_pos (by dsimp; omega)]
        · rw [if_neg hidx]
          by_cases hcond : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).val ≤ idx.val ∧
              idx.val - (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).val ≤ d - m
          · rw [dif_pos hcond, if_pos rfl, CharZeroField.one_mul, if_neg (by dsimp; omega)]
          · rw [dif_neg hcond]
      · intro i hi
        have hine : i.val ≠ 0 := fun h => hi (Fin.ext h)
        by_cases hcond : i.val ≤ idx.val ∧ idx.val - i.val ≤ d - m
        · rw [dif_pos hcond, if_neg hine, CharZeroField.zero_mul]
        · rw [dif_neg hcond]
    · next h => exfalso; exact h hm

end BinaryCase

#print axioms regularity_unbounded_for_irredundant_apolar
#print axioms binary_not_irredundant_above_d_plus_1
#print axioms binary_sharpness_monomZ0
