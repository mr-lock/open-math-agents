import OMAStatements.S_mo_291645

namespace MO291645Proof

theorem solve : ∀ (R : Type*) [Ring R] (a b c : R),
    a*b = 0 → b*a = 0 → (a+b)*c = 1 → c*(a+b) = 1 → a*c*a = a := by
  intro R _ a b c hab hba h1 h2
  have e1 : c * (a * a) = a := by
    calc c * (a * a) = c * ((a + b) * a) := by rw [add_mul, hba, add_zero]
    _ = (c * (a + b)) * a := by rw [mul_assoc]
    _ = a := by rw [h2, one_mul]
  have e2 : a * a * c * b = 0 := by
    have h3 : a * ((a + b) * c) * b = 0 := by rw [h1, mul_one, hab]
    calc a * a * c * b = a * ((a + b) * c) * b - a * b * c * b := by noncomm_ring
    _ = 0 := by rw [h3, hab]; simp
  have e3 : a * c * b = 0 := by
    calc a * c * b = c * (a * a) * c * b := by rw [e1]
    _ = c * (a * a * c * b) := by noncomm_ring
    _ = 0 := by rw [e2, mul_zero]
  calc a * c * a = a * (c * (a + b)) - a * c * b := by noncomm_ring
  _ = a := by rw [h2, e3, mul_one, sub_zero]

end MO291645Proof

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := MO291645Proof.solve
