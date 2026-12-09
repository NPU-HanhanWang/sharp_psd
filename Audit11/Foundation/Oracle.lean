import Audit11.Foundation.Statements

/-!
Module `Audit11.Foundation.Oracle`: Oracle definitions for paper propositions.

See `Audit11/Foundation/README.md` for the group layout.
-/
open Finset SDPFormal
noncomputable section
namespace Paper11
variable {n k : ℕ}

def gradQ (q : Mat n n) (y : Mat n k) : Mat n k :=
  fun i j => 2*(QYrow q y i j - dval q y i * y i j)
def ip (v w : Mat n k) : ℝ := ∑ i, ∑ j, v i j * w i j
def lengthF (v : Mat n k) := Real.sqrt (ip v v)
def expStep (y v : Mat n k) (t : ℝ) : Mat n k := fun i j =>
  let r := Real.sqrt (∑ p, v i p ^ 2)
  Real.cos (r*t)*y i j + (if r=0 then t else Real.sin (r*t)/r)*v i j
def G (n : ℕ) (M : ℝ) := 2*(1+Real.sqrt n)*M
def L (n : ℕ) (M : ℝ) := 2*(Real.sqrt n+3)*M
def terminal (q : Mat n n) (y : Mat n k) (eg eh : ℝ) :=
  lengthF (gradQ q y) ≤ eg ∧ TauConcave q y eh
inductive OracleStep (q : Mat n n) (eg eh M : ℝ) (y : Mat n k) : Mat n k → Prop
  | gradient (large : eg < lengthF (gradQ q y)) :
    OracleStep q eg eh M y (expStep y (fun i p => gradQ q y i p / lengthF (gradQ q y))
      (lengthF (gradQ q y)/G n M))
  | curvature (small : lengthF (gradQ q y) ≤ eg) (v : Mat n k) (eig : ℝ)
    (large : eh < eig) (tangent : IsTangent y v) (unit : ip v v = 1)
    (upper : TauConcave q y eig) (attains : 2*hessForm q y v = eig)
    (oriented : 0 ≤ ip (gradQ q y) v) : OracleStep q eg eh M y (expStep y v (eig/L n M))
def oracleClaim : Prop := ∀ (n k : ℕ), 0<n → 2≤k → ∀ (q : Mat n n) (M eg eh : ℝ),
  q.PosSemidef → q ≠ 0 → 0<M → 0<eg → 0<eh →
  (∀ v : Fin n → ℝ, ∑ i, ∑ j, v i*q i j*v j ≤ M * ∑ i, v i^2) →
  ∀ path : ℕ → Mat n k, UnitRows (path 0) →
    (∀ t, ¬ terminal q (path t) eg eh → OracleStep q eg eh M (path t) (path (t+1))) →
    ∃ T : ℕ, UnitRows (path T) ∧ terminal q (path T) eg eh ∧
      (T:ℝ)+1 ≤ 2*G n M*(n*M-Fval q (path 0))/eg^2
        + 3*(L n M)^2*(n*M-Fval q (path 0))/eh^3 + 1 ∧
      ((k:ℝ)-1)/k * valSDP q - n*eh/2 ≤ Fval q (path T)

/-- Counts after the two independent progress estimates are available. -/
theorem iteration_count (gSteps hSteps : ℕ) {δ g h : ℝ} (hg : 0<g) (hh : 0<h)
    (budget : gSteps*g+hSteps*h ≤ δ) :
    (gSteps:ℝ)+hSteps+1 ≤ δ/g + δ/h + 1 := by
  have a : (gSteps:ℝ) ≤ δ/g := (le_div_iff₀ hg).mpr (by
    have : 0 ≤ (hSteps:ℝ)*h := by positivity
    linarith)
  have b : (hSteps:ℝ) ≤ δ/h := (le_div_iff₀ hh).mpr (by
    have : 0 ≤ (gSteps:ℝ)*g := by positivity
    linarith)
  linarith

#print axioms iteration_count
end Paper11

