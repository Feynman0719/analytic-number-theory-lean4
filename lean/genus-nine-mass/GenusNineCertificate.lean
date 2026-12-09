import GroupOrders
import LocalGenus
namespace GenusNine
noncomputable section
theorem E8_gram_det : (LinearMap.BilinForm.toMatrix' E8.B).det = 1 := by
  change (LinearMap.BilinForm.toMatrix' ((CartanMatrix.E 8).toBilin')).det = 1
  simpa using E8_det
theorem I9_units : Nat.card (standard 9).UnitVector = 18 := standard_card 9
theorem I8_units : Nat.card (standard 8).UnitVector = 16 := standard_card 8
theorem E8_no_units : IsEmpty E8.UnitVector := inferInstance
theorem finite_representatives :
    (∀ i, Finite (upper i).UnitVector ∧ Finite (upper i).aut) ∧
    (∀ i, Finite (lower i).UnitVector ∧ Finite (lower i).aut) := by
  constructor <;> intro i <;> cases i <;> constructor <;> first
    | change Finite (standard _).UnitVector; infer_instance
    | change Finite (standard _).aut; infer_instance
    | change Finite E8.UnitVector; infer_instance
    | change Finite E8.aut; infer_instance
    | infer_instance

end
end GenusNine
#print axioms GenusNine.E8_gram_det
#print axioms GenusNine.E8_even
#print axioms GenusNine.E8_positive
#print axioms GenusNine.E8_min
#print axioms GenusNine.E8_no_units
#print axioms GenusNine.axis_onto
#print axioms GenusNine.standard_card
#print axioms GenusNine.I9_units
#print axioms GenusNine.I8_units
#print axioms GenusNine.mixed_card
#print axioms GenusNine.deleteAxis
#print axioms GenusNine.dropPole
#print axioms GenusNine.finite_representatives
#print axioms GenusNine.upper_unique
#print axioms GenusNine.lower_unique
#print axioms GenusNine.closed
#print axioms GenusNine.exhaust
#print axioms GenusNine.genus_nine_mass_identity
#print axioms GenusNine.standard_aut_card
#print axioms GenusNine.mixed_aut_card
#print axioms GenusNine.mixedGram_eq
#print axioms GenusNine.upper_same_genus
