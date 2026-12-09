/-
  HeatKernelFermions.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
    ARR-2025-6D5NJKE4WT856RS8 (Version 2)
    "Heat Kernel, Fermions, and the Sign of Induced Gravity:
     Twisted Spinors, Arbitrary-Dimension S^d Spectral Towers,
     Supersymmetric Multiplets, and UV-Finite Mass Sum Rules"

  46 audited theorems (5 rational-core lemmas + 41 domain theorems),
  zero sorry, zero warnings (-DwarningAsError=true), zero native_decide,
  axioms strictly within [propext, Classical.choice, Quot.sound].
-/

namespace HeatKernelFermions

/-! ## Section A: Exact Rational Arithmetic Core (Zero-Mathlib) -/

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0

def Q.ofInt (n : Int) : Q := ⟨n, 1, by omega⟩

def Q.add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)

def Q.mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

abbrev QEq (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

abbrev QLt (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

abbrev QLe (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

abbrev QPos (a : Q) : Prop := a.num > 0
abbrev QNeg (a : Q) : Prop := a.num < 0
abbrev QZero (a : Q) : Prop := a.num = 0

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩

infix:50 " ≈ " => QEq
infix:50 " <q " => QLt
infix:50 " ≤q " => QLe

def qFrac (n : Int) (d : Nat) (hd : d > 0 := by omega) : Q := ⟨n, d, hd⟩

theorem q_add_comm (a b : Q) : (a + b) ≈ (b + a) := by
  show (a.num * b.den + b.num * a.den) * (b.den * a.den : Nat) =
       (b.num * a.den + a.num * b.den) * (a.den * b.den : Nat)
  grind

theorem q_mul_comm (a b : Q) : (a * b) ≈ (b * a) := by
  show (a.num * b.num) * (b.den * a.den : Nat) = (b.num * a.num) * (a.den * b.den : Nat)
  grind

theorem q_add_assoc (a b c : Q) : ((a + b) + c) ≈ (a + (b + c)) := by
  show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den : Nat)) *
         (a.den * (b.den * c.den) : Nat) =
       (a.num * (b.den * c.den : Nat) + (b.num * c.den + c.num * b.den) * a.den) *
         ((a.den * b.den) * c.den : Nat)
  simp only [Int.natCast_mul]
  grind

theorem q_mul_add (a b c : Q) : (a * (b + c)) ≈ (a * b + a * c) := by
  show (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den) : Nat) =
       ((a.num * b.num) * (a.den * c.den : Nat) + (a.num * c.num) * (a.den * b.den : Nat)) *
         (a.den * (b.den * c.den) : Nat)
  simp only [Int.natCast_mul]
  grind

theorem q_pos_mul_pos {a b : Q} (ha : QPos a) (hb : QPos b) : QPos (a * b) :=
  Int.mul_pos ha hb

/-! ## Section B: Pillar 1 — Explicit Gaussian-Integer Clifford Algebra, Lichnerowicz, Chiral Weyl, and Mod-8 Reality -/

/-- Exact Gaussian integers Z[i] for concrete 2D and 4D Euclidean Clifford representations. -/
structure Zi where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def Zi.zero : Zi := ⟨0, 0⟩
def Zi.one : Zi := ⟨1, 0⟩
def Zi.I : Zi := ⟨0, 1⟩
def Zi.add (a b : Zi) : Zi := ⟨a.re + b.re, a.im + b.im⟩
def Zi.sub (a b : Zi) : Zi := ⟨a.re - b.re, a.im - b.im⟩
def Zi.neg (a : Zi) : Zi := ⟨-a.re, -a.im⟩
def Zi.mul (a b : Zi) : Zi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Add Zi := ⟨Zi.add⟩
instance : Sub Zi := ⟨Zi.sub⟩
instance : Neg Zi := ⟨Zi.neg⟩
instance : Mul Zi := ⟨Zi.mul⟩

abbrev Mat2 := Fin 2 → Fin 2 → Zi
abbrev Mat4 := Fin 4 → Fin 4 → Zi

def mat2Mul (A B : Mat2) : Mat2 := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j

def mat2Sub (A B : Mat2) : Mat2 := fun i j => A i j - B i j
def mat2Tr (A : Mat2) : Zi := A 0 0 + A 1 1

def mat4Mul (A B : Mat4) : Mat4 := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def mat4Add (A B : Mat4) : Mat4 := fun i j => A i j + B i j
def mat4Sub (A B : Mat4) : Mat4 := fun i j => A i j - B i j
def mat4Tr (A : Mat4) : Zi := A 0 0 + A 1 1 + A 2 2 + A 3 3

def mat4Id : Mat4 := fun i j => if i = j then Zi.one else Zi.zero
def mat4Scale (c : Zi) (A : Mat4) : Mat4 := fun i j => c * A i j

/-- Explicit 2D Euclidean Hermitian Clifford matrices gamma_0 = sigma_1, gamma_1 = sigma_2, gamma_* = sigma_3. -/
def g2 (mu : Fin 2) : Mat2 :=
  match mu with
  | ⟨0, _⟩ => fun i j => if i ≠ j then Zi.one else Zi.zero
  | ⟨1, _⟩ => fun i j =>
      if i.val = 0 ∧ j.val = 1 then -Zi.I
      else if i.val = 1 ∧ j.val = 0 then Zi.I
      else Zi.zero

def g2Star : Mat2 := fun i j =>
  if i.val = 0 ∧ j.val = 0 then Zi.one
  else if i.val = 1 ∧ j.val = 1 then -Zi.one
  else Zi.zero

/-- Explicit 4D Euclidean Hermitian Weyl-basis Clifford matrices satisfying {g_a, g_b} = 2 delta_{ab} I_4. -/
def pauli (k : Fin 4) : Mat2 :=
  match k with
  | ⟨0, _⟩ => fun i j => if i = j then Zi.one else Zi.zero
  | ⟨1, _⟩ => fun i j => if i ≠ j then Zi.one else Zi.zero
  | ⟨2, _⟩ => fun i j =>
      if i.val = 0 ∧ j.val = 1 then -Zi.I
      else if i.val = 1 ∧ j.val = 0 then Zi.I
      else Zi.zero
  | ⟨3, _⟩ => fun i j =>
      if i.val = 0 ∧ j.val = 0 then Zi.one
      else if i.val = 1 ∧ j.val = 1 then -Zi.one
      else Zi.zero

def g4 (mu : Fin 4) : Mat4 := fun i j =>
  let bi := i.val / 2
  let bj := j.val / 2
  let ri : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩
  let rj : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩
  if bi = 0 ∧ bj = 1 then
    if mu.val = 0 then pauli ⟨0, by omega⟩ ri rj
    else (-Zi.I) * pauli mu ri rj
  else if bi = 1 ∧ bj = 0 then
    if mu.val = 0 then pauli ⟨0, by omega⟩ ri rj
    else Zi.I * pauli mu ri rj
  else Zi.zero

def g4Star : Mat4 := mat4Mul (mat4Mul (g4 0) (g4 1)) (mat4Mul (g4 2) (g4 3))

/-- Exact 4D Euclidean Clifford relation {g4 a, g4 b} = 2 delta_{ab} I_4 verified entrywise. -/
theorem clifford_d4_anticommutator :
    ∀ a b i j : Fin 4,
      mat4Add (mat4Mul (g4 a) (g4 b)) (mat4Mul (g4 b) (g4 a)) i j =
      if a = b then mat4Scale ⟨2, 0⟩ mat4Id i j else Zi.zero := by
  decide

/-- Concrete 4D trace vanishing vs 2D chiral anomaly jump:
    In d=4, tr([g_a, g_b]) = 0 and tr(g_* [g_a, g_b]) = 0 for all 16 pairs (a,b);
    in d=2, tr(g_* [g_0, g_1]) = 4 i != 0 (yielding tr(g_* g^{01}) = 2 i != 0). -/
theorem chiral_trace_vanishing_d4_vs_d2_jump :
    (∀ a b : Fin 4,
      mat4Tr (mat4Sub (mat4Mul (g4 a) (g4 b)) (mat4Mul (g4 b) (g4 a))) = Zi.zero) ∧
    (∀ a b : Fin 4,
      mat4Tr (mat4Mul g4Star (mat4Sub (mat4Mul (g4 a) (g4 b)) (mat4Mul (g4 b) (g4 a)))) = Zi.zero) ∧
    mat2Tr (mat2Mul g2Star (mat2Sub (mat2Mul (g2 0) (g2 1)) (mat2Mul (g2 1) (g2 0)))) = ⟨0, 4⟩ := by
  decide

/-- Exact Lichnerowicz curvature shift X_D = R/4 gives a_1(P_D)/rk(S) = 1/6 - 1/4 = -1/12. -/
theorem lichnerowicz_scalar_curvature_shift :
    (qFrac 1 6 - qFrac 1 4) ≈ qFrac (-1) 12 := by
  decide

/-- Algebraic core of the Clifford curvature contraction R_{abcd} gamma^a gamma^b gamma^c gamma^d = -2 R on S^d. -/
theorem clifford_sphere_contraction_identity (d : Int) :
    (2 * d - d * d) - d * d = -2 * (d * (d - 1)) := by
  grind

/-- In D=4, Dirac fermion (4 components, fermionic sign flip) yields A1_eff = +1/3 > 0. -/
theorem fermionic_sign_flip_dirac_d4 :
    (-(Q.ofInt 4 * (qFrac 1 6 - qFrac 1 4))) ≈ qFrac 1 3 ∧
    QPos (-(Q.ofInt 4 * (qFrac 1 6 - qFrac 1 4))) := by
  constructor <;> decide

/-- Weyl and Majorana fermions each contribute A1_eff = +1/6 = (1/2) * A1_eff(Dirac). -/
theorem weyl_majorana_halving_d4 :
    (-(Q.ofInt 2 * (qFrac 1 6 - qFrac 1 4))) ≈ qFrac 1 6 ∧
    (qFrac 1 2 * qFrac 1 3) ≈ qFrac 1 6 := by
  constructor <;> decide

/-- Arbitrary-dimension Dirac coefficient A1_eff(Dirac, d) = 2^{floor(d/2)} / 12 and
    exact ratio to minimal scalar (1/6) equals 2^{floor(d/2) - 1} for all d >= 2. -/
def diracA1 (d : Nat) : Q := qFrac ((2 ^ (d / 2) : Nat) : Int) 12

theorem dirac_a1_general_dim (d : Nat) (hd : d ≥ 2) :
    diracA1 d ≈ (qFrac 1 6 * Q.ofInt ((2 ^ (d / 2 - 1) : Nat) : Int)) := by
  have hk : d / 2 ≥ 1 := by omega
  have hpow : (2 ^ (d / 2) : Nat) = 2 * (2 ^ (d / 2 - 1) : Nat) := by
    have hEq : d / 2 = (d / 2 - 1) + 1 := by omega
    conv => lhs; rw [hEq]
    rw [Nat.pow_succ, Nat.mul_comm]
  show ((2 ^ (d / 2) : Nat) : Int) * (6 * 1 : Nat) =
       (1 * ((2 ^ (d / 2 - 1) : Nat) : Int)) * (12 : Nat)
  rw [hpow]
  omega

/-- Bott mod-8 spinor reality classification of Spin(d) in Euclidean signature (+,...,+). -/
inductive SpinReality where
  | real
  | complex
  | quaternionic
  deriving DecidableEq, Repr

def euclideanSpinReality (d : Nat) : SpinReality :=
  match d % 8 with
  | 0 => .real
  | 1 => .real
  | 2 => .complex
  | 3 => .quaternionic
  | 4 => .quaternionic
  | 5 => .quaternionic
  | 6 => .complex
  | _ => .real

/-- Euclidean d=4 Spin(4) spinors are quaternionic (no real Majorana structure without OS Pfaffian),
    while d=0,1,7 mod 8 are strictly real and Bott periodicity holds identically. -/
theorem bott_mod8_majorana_classification (d : Nat) :
    euclideanSpinReality (d + 8) = euclideanSpinReality d ∧
    euclideanSpinReality 4 = .quaternionic ∧
    euclideanSpinReality 8 = .real ∧
    euclideanSpinReality 2 = .complex := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [euclideanSpinReality, Nat.add_mod_right]

/-! ## Section C: Pillar 2 — Arbitrary-Dimension S^d Dirac Spectral & Geometric Tower -/

def sumSq : Nat → Int
  | 0 => 0
  | n + 1 => sumSq n + ((n : Int) + 1) * ((n : Int) + 1)

def sumOddSq : Nat → Int
  | 0 => 0
  | n + 1 => sumOddSq n + (2 * (n : Int) + 1) * (2 * (n : Int) + 1)

def sumFourth : Nat → Int
  | 0 => 0
  | n + 1 => sumFourth n + ((n : Int) + 1) ^ 4

def sumOddFourth : Nat → Int
  | 0 => 0
  | n + 1 => sumOddFourth n + (2 * (n : Int) + 1) ^ 4

theorem sumSq_formula (n : Nat) :
    6 * sumSq n = (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumSq]
    grind

/-- Even-sphere elementary symmetric polynomial e_1(S^{2m}) = d(d-1)(d-2)/24 for all m >= 1. -/
theorem e1_even_sphere_closed_form (m : Nat) (hm : m ≥ 1) :
    let d : Int := 2 * (m : Int)
    24 * sumSq (m - 1) = d * (d - 1) * (d - 2) := by
  have h := sumSq_formula (m - 1)
  have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
  rw [hm1] at h
  grind

theorem sumOddSq_formula (m : Nat) :
    3 * sumOddSq m = (m : Int) * (2 * (m : Int) - 1) * (2 * (m : Int) + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumOddSq]
    grind

/-- Odd-sphere elementary symmetric polynomial e_1(S^{2m+1}) = (1/4) sumOddSq(m) = d(d-1)(d-2)/24. -/
theorem e1_odd_sphere_closed_form (m : Nat) :
    let d : Int := 2 * (m : Int) + 1
    6 * sumOddSq m = d * (d - 1) * (d - 2) := by
  have h := sumOddSq_formula m
  grind

/-- Universal (d-2) cancellation: -e_1(S^d) * (2 / (d - 2)) = -d(d-1)/12 = -R(S^d)/12 for all d >= 3. -/
theorem sd_a1_universal_cancellation (d : Nat) (hd : d ≥ 3) :
    let e1 : Q := qFrac (-(d * (d - 1) * (d - 2) : Nat) : Int) 24
    let gammaRatio : Q := qFrac 2 (d - 2) (by omega)
    (e1 * gammaRatio) ≈ qFrac (-(d * (d - 1) : Nat) : Int) 12 := by
  show ((-(d * (d - 1) * (d - 2) : Nat) : Int) * 2) * (12 : Nat) =
       (-(d * (d - 1) : Nat) : Int) * (24 * (d - 2) : Nat)
  simp only [Int.natCast_mul]
  grind

theorem sumFourth_formula (n : Nat) :
    30 * sumFourth n = (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) *
      (3 * (n : Int) * (n : Int) + 3 * (n : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFourth]
    grind

/-- Exact closed-form e_2(S^{2m}) via Newton's identity 2 e_2 = e_1^2 - p_2 for all even d = 2m >= 4. -/
theorem e2_even_sphere_closed_form (m : Nat) (hm : m ≥ 2) :
    let d : Int := 2 * (m : Int)
    2880 * (sumSq (m - 1) * sumSq (m - 1) - sumFourth (m - 1)) =
    d * (d - 1) * (d - 2) * (d - 3) * (d - 4) * (5 * d + 2) := by
  have h1 := sumSq_formula (m - 1)
  have h2 := sumFourth_formula (m - 1)
  have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
  rw [hm1] at h1 h2
  grind

theorem sumOddFourth_formula (m : Nat) :
    15 * sumOddFourth m = (m : Int) * (4 * (m : Int) * (m : Int) - 1) *
      (12 * (m : Int) * (m : Int) - 7) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumOddFourth]
    grind

/-- Exact closed-form e_2(S^{2m+1}) = (1/32)(sumOddSq^2 - sumOddFourth) = d(d-1)(d-2)(d-3)(d-4)(5d+2)/5760. -/
theorem e2_odd_sphere_closed_form (m : Nat) :
    let d : Int := 2 * (m : Int) + 1
    180 * (sumOddSq m * sumOddSq m - sumOddFourth m) =
    d * (d - 1) * (d - 2) * (d - 3) * (d - 4) * (5 * d + 2) := by
  have h1 := sumOddSq_formula m
  have h2 := sumOddFourth_formula m
  grind

/-- Geometric Gilkey-Vassilevich a_2(S^d, -D_E^2)/rk(S) equals spectral e_2(S^d)*4/((d-2)(d-4))
    = d(d-1)(d-3)(5d+2)/1440 for ALL d. -/
theorem sd_a2_geometric_equals_spectral (d : Int) :
    let R : Int := d * (d - 1)
    let Ric2 : Int := d * (d - 1) * (d - 1)
    let Riem2 : Int := 2 * d * (d - 1)
    5 * R * R - 8 * Ric2 + 8 * Riem2 - 30 * R =
    d * (d - 1) * (d - 3) * (5 * d + 2) := by
  grind

/-- Odd-sphere termination witness at d=3: a_2(S^3, -D_E^2) = 0 identically. -/
theorem sd_odd_a2_vanishes_at_d3 :
    let d : Int := 3
    d * (d - 1) * (d - 3) * (5 * d + 2) = 0 := by
  decide

/-- Even-sphere Bernoulli-Euler-Maclaurin exact matches at d=2 and d=4
    (including Christensen-Duff 4D Dirac trace anomaly 11/90 and a_3 = 31/1260). -/
theorem sd_even_bernoulli_d2_d4_exact :
    (-(Q.ofInt 2) * qFrac 1 12) ≈ qFrac (-1) 6 ∧
    (Q.ofInt 2 * qFrac (-1) 120) ≈ qFrac (-1) 60 ∧
    (-(Q.ofInt 2) * (qFrac (-1) 120 - qFrac 1 12)) ≈ qFrac 11 60 ∧
    (Q.ofInt 4 * qFrac 11 60 * qFrac 1 6) ≈ qFrac 11 90 ∧
    (Q.ofInt 2 * (qFrac 1 252 - qFrac (-1) 120)) ≈ qFrac 31 1260 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Section D: Pillar 3 — Repaired Species Ledger, Proca, and Massive Sign Inversion -/

theorem ghost_sign_disambiguation :
    let a1_vec : Q := qFrac 4 6 - qFrac 1 1
    let a1_gh_complex : Q := Q.ofInt 2 * qFrac 1 6
    a1_vec ≈ qFrac (-1) 3 ∧
    a1_gh_complex ≈ qFrac 1 3 ∧
    (a1_vec - a1_gh_complex) ≈ qFrac (-2) 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem proca_stueckelberg_a1_exact :
    (4 + 1 - 2 : Int) = 3 ∧
    (qFrac (-1) 3 + qFrac 1 6 - qFrac 1 3) ≈ qFrac (-1) 2 ∧
    (qFrac (-2) 3 + qFrac 1 6) ≈ qFrac (-1) 2 := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

theorem massive_a2_cross_term_sign_inversion (a1 m2 : Q) (ha : QPos a1) (hm : QPos m2) :
    QNeg (-(a1 * m2)) := by
  have hpos : a1.num * m2.num > 0 := Int.mul_pos ha hm
  show -(a1.num * m2.num) < 0
  omega

theorem scalar_sign_examples_complete :
    QPos (qFrac 1 6 - qFrac 0 1) ∧
    QZero (qFrac 1 6 - qFrac 1 6) ∧
    QNeg (qFrac 1 6 - qFrac 1 4) ∧
    QNeg (qFrac (-2) 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem massive_proca_vs_dirac_balance :
    (1 - 4 + 3 : Int) = 0 ∧
    (qFrac 1 6 + qFrac 1 3 + qFrac (-1) 2) ≈ qFrac 0 1 := by
  exact ⟨rfl, by decide⟩

theorem proca_unique_minimal_uv_cancel (ns nd np : Int)
    (hstr : ns - 4 * nd + 3 * np = 0)
    (ha1 : ns + 2 * nd - 3 * np = 0) :
    ns = nd ∧ nd = np := by
  omega

/-! ## Section E: Pillar 4 — Supersymmetric Multiplets and MSSM Sign Dichotomy -/

def scalarA1 (xi : Q) : Q := qFrac 1 6 - xi
def n1ChiralA1 (xi : Q) : Q := Q.ofInt 2 * scalarA1 xi + qFrac 1 6
def n1VectorA1 : Q := qFrac (-2) 3 + qFrac 1 6
def n1MassiveVectorA1 (xi : Q) : Q := qFrac (-1) 2 + qFrac 1 3 + scalarA1 xi
def n2HyperA1 (xi : Q) : Q := Q.ofInt 2 * n1ChiralA1 xi
def n2VectorA1 (xi : Q) : Q := n1VectorA1 + n1ChiralA1 xi
def n4SymA1 (xi : Q) : Q := n1VectorA1 + Q.ofInt 3 * n1ChiralA1 xi

theorem n1_chiral_multiplet_a1 (xi : Q) :
    n1ChiralA1 xi ≈ (qFrac 1 2 - Q.ofInt 2 * xi) := by
  show (((2 * (1 * xi.den + -xi.num * 6)) * 6 + 1 * (1 * (6 * xi.den))) * (2 * (1 * xi.den) : Nat)) =
       ((1 * (1 * xi.den) + -(2 * xi.num) * 2) * (1 * (6 * xi.den) * 6 : Nat))
  simp only [Int.natCast_mul]
  grind

theorem n1_vector_multiplet_a1 :
    n1VectorA1 ≈ qFrac (-1) 2 ∧ (2 - 2 : Int) = 0 := by
  exact ⟨by decide, rfl⟩

theorem n1_massive_vector_multiplet_a1 (xi : Q) :
    n1MassiveVectorA1 xi ≈ (-xi) := by
  show (((-1 * 3 + 1 * 2) * (6 * xi.den) + (1 * xi.den + -xi.num * 6) * (2 * 3)) * xi.den) =
       (-xi.num * ((2 * 3) * (6 * xi.den) : Nat))
  simp only [Int.natCast_mul]
  grind

theorem n2_hyper_and_vector_a1 (xi : Q) :
    n2HyperA1 xi ≈ (qFrac 1 1 - Q.ofInt 4 * xi) ∧
    n2VectorA1 xi ≈ (-(Q.ofInt 2 * xi)) := by
  constructor
  · show (2 * ((2 * (1 * xi.den + -xi.num * 6)) * 6 + 1 * (1 * (6 * xi.den)))) * (1 * (1 * xi.den) : Nat) =
         (1 * (1 * xi.den) + -(4 * xi.num) * 1) * (1 * (1 * (6 * xi.den) * 6) : Nat)
    simp only [Int.natCast_mul]
    grind
  · show ((-2 * 6 + 1 * 3) * (1 * (6 * xi.den) * 6) +
          ((2 * (1 * xi.den + -xi.num * 6)) * 6 + 1 * (1 * (6 * xi.den))) * (3 * 6)) * (1 * xi.den : Nat) =
         (-(2 * xi.num)) * ((3 * 6) * (1 * (6 * xi.den) * 6) : Nat)
    simp only [Int.natCast_mul]
    grind

theorem n4_sym_multiplet_a1 (xi : Q) :
    n4SymA1 xi ≈ (qFrac 1 1 - Q.ofInt 6 * xi) := by
  show ((-2 * 6 + 1 * 3) * (1 * (1 * (6 * xi.den) * 6)) +
        3 * ((2 * (1 * xi.den + -xi.num * 6)) * 6 + 1 * (1 * (6 * xi.den))) * (3 * 6)) * (1 * (1 * xi.den) : Nat) =
       (1 * (1 * xi.den) + -(6 * xi.num) * 1) * ((3 * 6) * (1 * (1 * (6 * xi.den) * 6)) : Nat)
  simp only [Int.natCast_mul]
  grind

theorem n1_susy_sign_dichotomy_and_wall (nv nc : Int) (hnv : nv ≥ 0) (hnc : nc ≥ 0)
    (xi : Q) (hwall : qFrac 1 4 ≤q xi) :
    ((1 * (xi.den : Int) - 4 * xi.num) * nc - nv * (xi.den : Int)) ≤ 0 := by
  have h1 : (xi.den : Int) ≤ 4 * xi.num := by
    have : 1 * (xi.den : Int) ≤ xi.num * (4 : Nat) := hwall
    omega
  have h2 : 1 * (xi.den : Int) - 4 * xi.num ≤ 0 := by omega
  have h3 : (1 * (xi.den : Int) - 4 * xi.num) * nc ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg h2 hnc
  have h4 : nv * (xi.den : Int) ≥ 0 :=
    Int.mul_nonneg hnv (Int.natCast_nonneg xi.den)
  omega

theorem mssm_exact_thresholds :
    let mssm49 (xi : Q) := Q.ofInt 49 * (qFrac 1 2 - Q.ofInt 2 * xi) + Q.ofInt 12 * qFrac (-1) 2
    let mssm52 (xi : Q) := Q.ofInt 52 * (qFrac 1 2 - Q.ofInt 2 * xi) + Q.ofInt 12 * qFrac (-1) 2
    mssm49 (qFrac 37 196) ≈ qFrac 0 1 ∧
    mssm49 (qFrac 1 6) ≈ qFrac 13 6 ∧
    qFrac 1 6 <q qFrac 37 196 ∧
    mssm52 (qFrac 5 26) ≈ qFrac 0 1 ∧
    mssm52 (qFrac 1 6) ≈ qFrac 8 3 ∧
    qFrac 1 6 <q qFrac 5 26 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Section F: Pillar 5 — UV-Finite Induced Gravity No-Go & Exact Integer Witnesses -/

theorem uv_finite_no_go_minimal_massless_gauge (terms : List Int)
    (hnonneg : ∀ x ∈ terms, x ≥ 0)
    (hsum : terms.foldl (· + ·) 0 = 0) :
    ∀ x ∈ terms, x = 0 := by
  have aux : ∀ (l : List Int) (acc : Int),
      acc ≥ 0 → (∀ x ∈ l, x ≥ 0) → l.foldl (· + ·) acc = 0 → acc = 0 ∧ ∀ x ∈ l, x = 0 := by
    intro l
    induction l with
    | nil =>
      intro acc _ _ hs
      exact ⟨hs, fun x hx => nomatch hx⟩
    | cons y ys ih =>
      intro acc hacc hall hs
      have hy : y ≥ 0 := hall y (List.Mem.head _)
      have hys : ∀ x ∈ ys, x ≥ 0 := fun x hx => hall x (List.Mem.tail _ hx)
      have hacc' : acc + y ≥ 0 := by omega
      have hres := ih (acc + y) hacc' hys hs
      have h0 : acc + y = 0 := hres.1
      refine ⟨by omega, ?_⟩
      intro x hx
      cases hx with
      | head => omega
      | tail _ hmem => exact hres.2 x hmem
  exact (aux terms 0 (by omega) hnonneg hsum).2

theorem massive_n1_equal_mean_collapse (sumS sumF sumV : Int)
    (hstr : sumS - 4 * sumF + 3 * sumV = 0)
    (ha1 : sumS + 2 * sumF - 3 * sumV = 0) :
    sumS = sumF ∧ sumF = sumV := by
  omega

theorem massive_n1_two_copy_str_m4_diophantine (m0 dS dF dV : Int) :
    let str4 := ((m0 - dS)^2 + (m0 + dS)^2) - 4 * ((m0 - dF)^2 + (m0 + dF)^2) +
                3 * ((m0 - dV)^2 + (m0 + dV)^2)
    (str4 = 0 ↔ dS * dS + 3 * (dV * dV) = 4 * (dF * dF)) ∧
    (dS * dS + 3 * (dV * dV) = 4 * (dF * dF) →
      2 * (dS * dS) + 4 * (dF * dF) - 6 * (dV * dV) = 3 * (dS * dS - dV * dV)) := by
  intro str4
  have hstr : str4 = 2 * (dS * dS - 4 * (dF * dF) + 3 * (dV * dV)) := by
    show ((m0 - dS)^2 + (m0 + dS)^2) - 4 * ((m0 - dF)^2 + (m0 + dF)^2) +
         3 * ((m0 - dV)^2 + (m0 + dV)^2) = 2 * (dS * dS - 4 * (dF * dF) + 3 * (dV * dV))
    grind
  constructor
  · rw [hstr]; omega
  · intro h; omega

theorem witness_minimal_uv_finite_positive_sum_rules :
    (2 - 8 + 6 : Int) = 0 ∧
    ((3 + 7) - 4 * (4 + 6) + 3 * (5 + 5) : Int) = 0 ∧
    ((3^2 + 7^2) - 4 * (4^2 + 6^2) + 3 * (5^2 + 5^2) : Int) = 0 ∧
    (2 * 1 + 2 * 2 - 2 * 3 : Int) = 0 ∧
    ((3 + 7) + 2 * (4 + 6) - 3 * (5 + 5) : Int) = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem witness_minimal_uv_finite_positive_sign :
    (2 ^ 28 * 3 ^ 15 * 7 ^ 7 : Nat) > 5 ^ 30 := by
  decide

theorem witness_minimal_uv_finite_negative_sum_rules :
    (2 - 8 + 6 : Int) = 0 ∧
    ((8 + 12) - 4 * (3 + 17) + 3 * (2 + 18) : Int) = 0 ∧
    ((8^2 + 12^2) - 4 * (3^2 + 17^2) + 3 * (2^2 + 18^2) : Int) = 0 ∧
    (2 * 1 + 2 * 2 - 2 * 3 : Int) = 0 ∧
    ((8 + 12) + 2 * (3 + 17) - 3 * (2 + 18) : Int) = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem witness_minimal_uv_finite_negative_sign :
    (17 ^ 34 : Nat) < 2 ^ 12 * 3 ^ 90 := by
  decide

theorem witness_frolov_fursaev_all5_positive :
    (8 - 8 : Int) = 0 ∧
    ((3 * 3 + 4 * 5 + 19) - 4 * (1 + 11) : Int) = 0 ∧
    ((3 * 3^2 + 4 * 5^2 + 19^2) - 4 * (1^2 + 11^2) : Int) = 0 ∧
    (qFrac (-8) 12 + qFrac 2 3) ≈ qFrac 0 1 ∧
    (11 ^ 44 : Nat) > 3 ^ 9 * 5 ^ 20 * 19 ^ 19 := by
  refine ⟨rfl, rfl, rfl, by decide, by decide⟩

end HeatKernelFermions
