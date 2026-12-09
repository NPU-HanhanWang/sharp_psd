-- Propositions named here are proof obligations. A definition of type Prop
-- declares no theorem and adds no axiom to the environment.
import SDPFormal

/-!
Module `Audit11.Foundation.Statements`: Proof obligations corresponding to paper propositions.

See `Audit11/Foundation/README.md` for the group layout.
-/
open Finset MeasureTheory
noncomputable section
namespace Paper11
abbrev Mat (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ
open SDPFormal
def valSDP {n : ℕ} (q : Mat n n) := sSup {r | ∃ X, Elliptope X ∧ r = frobSq q X}
def valCut {n : ℕ} (q : Mat n n) := sSup {r | ∃ x : Fin n → ℝ,
  (∀ i, x i = 1 ∨ x i = -1) ∧ r = ∑ i, ∑ j, x i * q i j * x j}
def stationary {n k : ℕ} (q : Mat n n) (y : Mat n k) :=
  ∀ i p, QYrow q y i p = dval q y i * y i p
def costRankGlobality : Prop := ∀ (n k : ℕ), 0 < n → 2 ≤ k →
  ∀ (q : Mat n n) (y : Mat n k), q.PosSemidef → q.rank ≤ k →
    UnitRows y → stationary q y → TauConcave q y 0 → Fval q y = valSDP q
def localMaximum {n k : ℕ} (q : Mat n n) (y : Mat n k) : Prop :=
  UnitRows y ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z, UnitRows z → dist z y < ε → Fval q z ≤ Fval q y
def orbit {n k : ℕ} (y z : Mat n k) : Prop :=
  ∃ O : Mat k k, O.transpose * O = 1 ∧ z = y * O
def strictMaximum {n k : ℕ} (q : Mat n n) (y : Mat n k) : Prop :=
  localMaximum q y ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z, UnitRows z → dist z y < ε →
    Fval q z = Fval q y → orbit y z
def sharpRanks : Prop := ∀ (k c : ℕ), 2 ≤ k → 1 ≤ c →
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (q : Mat n n) (y : Mat n k) (x : Mat n n),
    0 < n ∧ q.PosSemidef ∧ q.rank = k+c ∧ strictMaximum q y ∧ Fval q y < valSDP q ∧
    x.rank = 1 ∧ Elliptope x ∧ frobSq q x = valSDP q ∧
    (∀ z, Elliptope z → frobSq q z = valSDP q → z = x) ∧
    |Fval q y / valSDP q - ((k:ℝ)-1)/k| < ε

def normalizedValue {n : ℕ} (y : Mat n 2) :=
  sInf {r | ∃ q : Mat n n, q.PosSemidef ∧ frobSq q (gram y) = 1 ∧ r = valCut q}
def polygon (n : ℕ) : Mat n 2 := circleRow fun j => 2*Real.pi*(j.val:ℝ)/n
def polygonValues : Prop :=
  sInf {r | ∃ (n : ℕ) (y : Mat n 2), 0<n ∧ UnitRows y ∧ r = normalizedValue y} =
    8/Real.pi^2 ∧ ∀ n : ℕ, 4 ≤ n → Even n →
      normalizedValue (polygon n) = 8/((n:ℝ)^2 * Real.sin (Real.pi/n)^2)

abbrev Cube (k : ℕ) := Fin k → Bool
def sgn (x : Bool) : ℝ := if x then 1 else -1
def chi {k : ℕ} (A : Finset (Fin k)) (s : Cube k) := ∏ j ∈ A, sgn (s j)
def coeff {k : ℕ} (x : Cube k → Fin k → ℝ) (A : Finset (Fin k)) (j : Fin k) :=
  (∑ s, chi A s * x s j) / (2:ℝ)^k
def energy {k : ℕ} (v : Fin k → ℝ) := ∑ j, v j ^ 2
def higher {k : ℕ} (x : Cube k → Fin k → ℝ) :=
  ∑ A : Finset (Fin k), if 2 ≤ A.card then energy (coeff x A) else 0
def weighted {k : ℕ} (p : Fin k → ℝ) (s : Cube k) (j : Fin k) :=
  sgn (s j) * Real.sqrt (p j)
def sphere {k : ℕ} (x : Cube k → Fin k → ℝ) := ∀ s, energy (x s) = 1
def cubeValue {k : ℕ} (a : ℝ) (x : Cube k → Fin k → ℝ) :=
  a * energy (coeff x ∅) + ∑ j, energy (coeff x {j})
def nearCube {k : ℕ} (ε : ℝ) (x y : Cube k → Fin k → ℝ) :=
  ∀ s, Real.sqrt (energy (fun j => x s j - y s j)) ≤ ε
def Ck (k : ℕ) := Real.sqrt ((k:ℝ)*(k-1:ℝ)) + Real.sqrt k + k/2
def Kk (k : ℕ) (ε : ℝ) :=
  (Real.sqrt ((k:ℝ)-1) + Ck k * ε) / (1-Real.sqrt k * ε)
def meanDispersion : Prop := ∀ (k : ℕ), 2 ≤ k → ∀ (ε : ℝ) (x : Cube k → Fin k → ℝ),
  sphere x → nearCube ε x (weighted (fun _ => 1/(k:ℝ))) → ε < 1/Real.sqrt k →
  Real.sqrt (energy (coeff x ∅)) ≤ Kk k ε * Real.sqrt (higher x)
def flat {k : ℕ} (x : Cube k → Fin k → ℝ) : Prop :=
  ∃ u : Mat k k, (∀ i, 0 < energy (u i)) ∧ (∀ i j, i ≠ j → ∑ l, u i l*u j l = 0) ∧
  (∑ i, energy (u i)) = 1 ∧ ∀ s j, x s j = ∑ i, sgn (s i) * u i j
def weightedStability : Prop := ∀ (k : ℕ), 2 ≤ k → ∀ (p : Fin k → ℝ) (a : ℝ),
  (∀ j, 0 < p j) → (∑ j, p j) = 1 → 0 < a →
  ((∃ ε : ℝ, 0 < ε ∧ ∀ x, sphere x → nearCube ε x (weighted p) → cubeValue a x ≤ 1) ↔
   ∀ j, a * (1-p j) < 1)
def subcriticalEquality : Prop := ∀ (k : ℕ), 2 ≤ k → ∀ a : ℝ,
  0<a → a < k/((k:ℝ)-1) → ∃ ε : ℝ, 0<ε ∧ ∀ x : Cube k → Fin k → ℝ, sphere x →
  nearCube ε x (weighted (fun _ => 1/(k:ℝ))) →
  cubeValue a x ≤ 1 ∧ (cubeValue a x = 1 ↔ flat x)

open scoped ComplexOrder
abbrev CM (n k : ℕ) := Matrix (Fin n) (Fin k) ℂ
def unitC {n k : ℕ} (y : CM n k) := ∀ i, ∑ j, Complex.normSq (y i j) = 1
def FC {n k : ℕ} (q : CM n n) (y : CM n k) := (y.conjTranspose*q*y).trace.re
def dC {n k : ℕ} (q : CM n n) (y : CM n k) (i : Fin n) :=
  (∑ j, (q*y) i j * star (y i j)).re
def concaveC {n k : ℕ} (q : CM n n) (y : CM n k) (τ : ℝ) :=
  ∀ v : CM n k, (∀ i, (∑ j, v i j * star (y i j)).re = 0) →
  2*(FC q v - ∑ i, dC q y i * ∑ j, Complex.normSq (v i j)) ≤
    τ * ∑ i, ∑ j, Complex.normSq (v i j)
def sdpC {n : ℕ} (q : CM n n) :=
  sSup {r | ∃ x : CM n n, x.PosSemidef ∧ (∀ i, x i i = 1) ∧ r = (q*x).trace.re}
def complexCurvature : Prop := ∀ (n k : ℕ), 0<n → 2≤k → ∀ (q : CM n n) (y : CM n k) (τ : ℝ),
  q.PosSemidef → unitC y → 0≤τ → concaveC q y τ →
  (2*k-1:ℝ)/(2*k)*sdpC q - n*τ/2 ≤ FC q y ∧
    (k-1:ℝ)/k*sdpC q - (k-1:ℝ)/(2*k-1)*n*τ ≤ FC q y
def complexRank : Prop := ∀ (n k : ℕ), 0<n → 2≤k → ∀ (q : CM n n) (y : CM n k),
  q.PosSemidef → q.rank ≤ k → unitC y → (∀ i j, (q*y) i j = dC q y i * y i j) →
  concaveC q y 0 → FC q y = sdpC q
def phaseMean (g : ℝ → ℝ) {n : ℕ} (θ : Fin n → ℝ) (q : Mat n n) :=
  (1 / (2*Real.pi)) * ∫ φ in (0:ℝ)..(2*Real.pi),
    ∑ i, ∑ j, q i j * g (θ i-φ) * g (θ j-φ)
def firstEnergy (g : ℝ → ℝ) :=
  2*((((∫ t in (0:ℝ)..(2*Real.pi), g t * Real.cos t)/(2*Real.pi))^2) +
    (((∫ t in (0:ℝ)..(2*Real.pi), g t * Real.sin t)/(2*Real.pi))^2))
def sharedPhase : Prop := ∀ g : ℝ → ℝ, Measurable g → Function.Periodic g (2*Real.pi) →
  (∀ t, g t = 1 ∨ g t = -1) →
  IsGreatest {c : ℝ | ∀ (n : ℕ), 0<n → ∀ (θ : Fin n → ℝ) (q : Mat n n),
    q.PosSemidef → c * Fval q (circleRow θ) ≤ phaseMean g θ q} (firstEnergy g) ∧
  firstEnergy g ≤ 8/Real.pi^2 ∧ (firstEnergy g = 8/Real.pi^2 ↔
    ∃ α : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioc 0 (2*Real.pi)), g t = sgncos (t-α))
abbrev Rule := (n : ℕ) → Mat n 2 → (Fin n → Bool) → ℝ
def probabilityRule (R : Rule) := ∀ n y, (∀ x, 0 ≤ R n y x) ∧ ∑ x, R n y x = 1
def expectedCut (R : Rule) {n : ℕ} (y : Mat n 2) (q : Mat n n) :=
  ∑ x, R n y x * (∑ i, ∑ j, sgn (x i) * q i j * sgn (x j))
def gamma (R : Rule) := sInf {r : ℝ | ∃ (n : ℕ) (q : Mat n n) (y : Mat n 2),
  0<n ∧ q.PosSemidef ∧ 0<valCut q ∧ localMaximum q y ∧ r = expectedCut R y q / valCut q}
def blindValue : Prop :=
  IsGreatest {v | ∃ R : Rule, probabilityRule R ∧ v = gamma R} (4/Real.pi^2)
def fromMoments {n k : ℕ} (y : Mat n k) :=
  Frame y ∧ ThirdMoment y ∧ FourthMoment y
def frameSharpness : Prop := ∀ (n k : ℕ), 0<n → 2≤k → ∀ y : Mat n k, fromMoments y →
  (∀ a : ℝ, 1<a → a<k/((k:ℝ)-1) → strictMaximum (Qa y a) y ∧
    Fval (Qa y a) y / valCut (Qa y a) = 1/a ∧ Fval (Qa y a) y / valSDP (Qa y a) = 1/a) ∧
  (∀ τ : ℝ, 0≤τ → let a := (k/((k:ℝ)-1))*(1+τ/2)
    stationary (Qa y a) y ∧ IsLeast {b | TauConcave (Qa y a) y b} τ ∧
    Fval (Qa y a) y = ((k:ℝ)-1)/k * valSDP (Qa y a) - n*τ/2)
def stiefelGap : Prop := ∀ (n k : ℕ), 0<k → k≤n → ∀ (q : Mat n n) (y : Mat n k) (τ : ℝ),
  q.IsSymm → y.transpose*y = 1 → q*y = y*(y.transpose*q*y) → 0≤τ →
  (∀ v : Mat n k, y.transpose*v + v.transpose*y = 0 →
    2*((v.transpose*q*v).trace - ((y.transpose*q*y)*(v.transpose*v)).trace) ≤
    τ*(v.transpose*v).trace) →
  ∀ w : Mat n k, w.transpose*w = 1 → Fval q w - Fval q y ≤ (min k (n-k):ℕ)*τ/2

end Paper11

