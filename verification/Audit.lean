module

public import PolyaCylinders
public import Solution

/-!
# Verification audit for the Pólya-for-cylinders formalization

Checks:
1. All six Palomar exports, the two real-valued inequalities and Dirichlet sharpness
   on the compact-embedding class depend only on `[propext, Classical.choice, Quot.sound]`.
2. Every statement-side definition in `PalomarPolyaCylinders` is definitionally equal (`rfl`)
   to its counterpart in `PolyaCylinders`, `DirichletHalfOrder`, and `NeumannHalfOrder`.
-/

/-- info: 'PalomarPolyaCylinders.theorem_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PalomarPolyaCylinders.theorem_cylinder

/-- info: 'PalomarPolyaCylinders.theorem_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PalomarPolyaCylinders.theorem_half

/-- info: 'PalomarPolyaCylinders.strict_polya_cylinder_dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PalomarPolyaCylinders.strict_polya_cylinder_dirichlet

/-- info: 'PalomarPolyaCylinders.strict_dirichlet_half_order_riesz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PalomarPolyaCylinders.strict_dirichlet_half_order_riesz

/-- info: 'PalomarPolyaCylinders.strict_dirichlet_half_order_riesz_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PalomarPolyaCylinders.strict_dirichlet_half_order_riesz_optimal

/-- info: 'PalomarPolyaCylinders.strict_neumann_half_order_riesz_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PalomarPolyaCylinders.strict_neumann_half_order_riesz_optimal

/-- info: 'PolyaCylinders.strict_dirichlet_half_order_riesz_optimal_compact_H1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolyaCylinders.strict_dirichlet_half_order_riesz_optimal_compact_H1

/-- info: 'PolyaCylinders.theorem_cylinder_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolyaCylinders.theorem_cylinder_real

/-- info: 'PolyaCylinders.theorem_half_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolyaCylinders.theorem_half_real

/-! Definitional equality checks against `PolyaCylinders`, `DirichletHalfOrder`, and `NeumannHalfOrder`. -/

example : PalomarPolyaCylinders.unitBallVolume = NeumannHalfOrder.unitBallVolume := rfl
example : PalomarPolyaCylinders.unitBallVolume = DirichletHalfOrder.unitBallVolume := rfl
example : PalomarPolyaCylinders.semiclassicalConstant = NeumannHalfOrder.semiclassicalConstant := rfl
example : @PalomarPolyaCylinders.leftCylinder = @PolyaCylinders.leftCylinder := rfl
example : @PalomarPolyaCylinders.L2R = @DirichletHalfOrder.L2R := rfl
example : @PalomarPolyaCylinders.L2Real = @DirichletHalfOrder.L2 := rfl
example : @PalomarPolyaCylinders.TestFunctionReal = @DirichletHalfOrder.TestFunction := rfl
example : @PalomarPolyaCylinders.H1Ambient = @DirichletHalfOrder.H1Ambient := rfl
example : @PalomarPolyaCylinders.IsH10Pair = @DirichletHalfOrder.IsH10Pair := rfl
example : @PalomarPolyaCylinders.dirichletEnergy = @DirichletHalfOrder.dirichletEnergy := rfl
example : @PalomarPolyaCylinders.dirichletRayleigh = @DirichletHalfOrder.rayleigh := rfl
example : @PalomarPolyaCylinders.dirichletEigenvalue = @DirichletHalfOrder.dirichletEigenvalue := rfl
example : @PalomarPolyaCylinders.dirichletRieszMean = @DirichletHalfOrder.dirichletRieszMean := rfl
example : @PalomarPolyaCylinders.L2 = @NeumannHalfOrder.L2 := rfl
example : @PalomarPolyaCylinders.TestFunction = @NeumannHalfOrder.TestFunction := rfl
example : @PalomarPolyaCylinders.IsWeakGradient = @NeumannHalfOrder.IsWeakGradient := rfl
example : @PalomarPolyaCylinders.H1AmbientC = @PolyaCylinders.H1AmbientC := rfl
example : @PalomarPolyaCylinders.H1Submodule = @PolyaCylinders.H1Submodule := rfl
example : @PalomarPolyaCylinders.h1ToL2 = @PolyaCylinders.h1ToL2 := rfl
example : @PalomarPolyaCylinders.IsBoundedDomainCompactH1 = @PolyaCylinders.IsBoundedDomainCompactH1 := rfl
example : @PalomarPolyaCylinders.neumannEnergy = @NeumannHalfOrder.neumannEnergy := rfl
example : @PalomarPolyaCylinders.neumannRayleigh = @NeumannHalfOrder.rayleigh := rfl
example : @PalomarPolyaCylinders.neumannEigenvalue = @NeumannHalfOrder.neumannEigenvalue := rfl
example : @PalomarPolyaCylinders.neumannRieszMean = @NeumannHalfOrder.neumannRieszMean := rfl
