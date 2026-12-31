import Uniform
import Examples

/-! Entry point for the statement and dependency checks. -/
namespace IDSP

theorem checked (field : Common) : Two ∧ Many ∧ Three ∧ Joint ∧ Obstruction :=
  ⟨two field, many field, three field, joint (three field), obstruction field⟩

theorem checkedAAC (input : AAC) : Two ∧ Many ∧ Three ∧ Joint ∧ Obstruction :=
  checked (fromAAC input)

theorem checkedSernau (input : Sernau) : Two ∧ Many ∧ Three ∧ Joint ∧ Obstruction :=
  checked (fromSernau input)

#print Low
#print Expands
#print Common
#print Three
#print Two
#print Many
#print Joint
#print Obstruction
#print Reciprocal
#print tower
#print AAC
#print Sernau
#print SmallPairs
#print IntegerPowerExamples
#check checked
#check checkedAAC
#check checkedSernau
#check fieldOfReciprocal
#check descent
#check localize
#check threeAt_of_field
#check few
#check sharpness
#check fromYu
#check quantitative
#print Growing
#print JointAt
#check varying
#check growing
#check growingJoint
#check growingFew
#print axioms extract
#print axioms bad_column
#print axioms fix_sum
#print axioms fix_prod
#print axioms unique_sum
#print axioms project_prod
#print axioms count
#print axioms descent
#print axioms galois_reduction
#print axioms low_shift
#print axioms localize
#print axioms partners
#print axioms threeAt_of_field
#print axioms three
#print axioms grow
#print axioms joint
#print axioms two
#print axioms many
#print axioms few
#print axioms obstruction
#print axioms checked
#print axioms checkedAAC
#print axioms checkedSernau
#print axioms sharpness
#print axioms fromYu
#print axioms quantitative
#print axioms varying
#print axioms growing
#print axioms growingJoint
#print axioms aacOfSernau
#print axioms growingFew
end IDSP
