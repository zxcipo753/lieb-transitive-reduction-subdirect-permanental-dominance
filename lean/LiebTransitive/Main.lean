module

public import LiebTransitive.FoldAmplify
public import LiebTransitive.A9Counterexample

@[expose] public section

namespace LiebTransitive

theorem lieb_transitive_reduction : SpecGate.lieb_transitive_reduction :=
  Fold.reduction

theorem a9_pot_counterexample : SpecGate.a9_pot_counterexample :=
  Nine.witness

theorem an_pot_counterexample_all_ge_9 : SpecGate.an_pot_counterexample_all_ge_9 :=
  Padding.all_ge

end LiebTransitive
