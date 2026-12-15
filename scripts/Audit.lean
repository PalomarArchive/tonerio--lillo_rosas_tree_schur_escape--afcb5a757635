module

import all Record.Broom.Barrier
import all Record.Broom.Boundary
import all Record.Broom.Classification
import all Record.Broom.Columns
import all Record.Broom.Cone
import all Record.Broom.Coordinates
import all Record.Broom.Edges
import all Record.Broom.LongStem
import all Record.Broom.Model
import all Record.Broom.Moves
import all Record.Broom.Padding
import all Record.Broom.PathTest
import all Record.Broom.Paths
import all Record.Broom.Repair
import all Record.Broom.Rule
import all Record.Broom.Stem
import all Record.Broom.Support
import all Record.Broom.Symmetry
import all Record.Broom.Tail
import all Record.Broom.Transfer
import all Record.Checks
import all Record.Colour
import all Record.Definitions
import all Record.Digits
import all Record.Families
import all Record.Height
import all Record.Inventory
import all Record.Leaf
import all Record.Minors
import all Record.Points
import all Record.Pruning
import all Record.Radix
import all Record.Reconstruct
import all Record.Results
import all Record.Scores
import all Record.Shapes
import all Record.Small
import all Record.Table
import all Record.Union
import all Record.WidthThree
import all Record.JacobiTrudi
import all Record.Schur.AlphaPower
import all Record.Schur.BalancedCore
import all Record.Schur.Blocks
import all Record.Schur.CoreDebt
import all Record.Schur.Corners
import all Record.Schur.Diagrams
import all Record.Schur.Edges
import all Record.Schur.EscapeBlocker
import all Record.Schur.EscapeSeries
import all Record.Schur.Expansion
import all Record.Schur.ForestDictionary
import all Record.Schur.ForestOrder
import all Record.Schur.Four
import all Record.Schur.Gaunt
import all Record.Schur.Hall
import all Record.Schur.Harmonic
import all Record.Schur.HeightBlocker
import all Record.Schur.HookHall
import all Record.Schur.HookProducts
import all Record.Schur.Ideal
import all Record.Schur.InfiniteBlockers
import all Record.Schur.Jacobi
import all Record.Schur.JetMoments
import all Record.Schur.Labeling
import all Record.Schur.LargePadding
import all Record.Schur.LiteralPositive
import all Record.Schur.LongTwig
import all Record.Schur.Marked
import all Record.Schur.Narrow
import all Record.Schur.OddAlphabet
import all Record.Schur.OddBlocker
import all Record.Schur.OddTransform
import all Record.Schur.Packets
import all Record.Schur.Pair
import all Record.Schur.Permanent
import all Record.Schur.Polarity
import all Record.Schur.Primitive
import all Record.Schur.Realize
import all Record.Schur.Rim
import all Record.Schur.Separator
import all Record.Schur.Signs
import all Record.Schur.Spike
import all Record.Schur.StrictOdd
import all Record.Schur.Terminal
import all Record.Schur.Threshold
import all Record.Schur.Transport
import all Record.Schur.TwigBlocker
import all Record.Schur.TwoArms
import all Record.Schur.Unique
import all Record.Schur.UniversalHook
import all Record.Schur.Vacuum
import all Record.Schur.Wedge
import all Record
import all Solution
meta import Lean

#print axioms Bonsai.pruning_recursion
#print axioms Bonsai.integral_law
#print axioms Bonsai.power_sum_recursion
#print axioms Bonsai.character_class
#print axioms Bonsai.connected_tree
#print axioms Bonsai.window_sizes
#print axioms Bonsai.second_part
#print axioms Bonsai.durfee_two
#print axioms Bonsai.sharp_bound
#print axioms Bonsai.negative_coefficient
#print axioms Bonsai.escape
#print axioms Bonsai.hook_calibration
#print axioms Bonsai.border_strip
#print axioms Bonsai.path_spectrum
#print axioms Bonsai.broom_criterion
#print axioms Bonsai.broom_obstruction
#print axioms Bonsai.broom_window
#print axioms Bonsai.stem_support
#print axioms Bonsai.long_stem
#print axioms Bonsai.height_invariant
#print axioms Bonsai.multiplicative
#print axioms Bonsai.isolated_vertex
#print axioms Bonsai.small_forests
#print axioms Bonsai.repaired_fork
#print axioms Bonsai.padding_criterion
#print axioms Bonsai.persistent_hook
#print axioms Bonsai.all_vertex_orders
#print axioms Bonsai.edge_expectation
#print axioms Bonsai.literal_iff
#print axioms Bonsai.diagram_index
#print axioms Bonsai.record_expansion
#print axioms Bonsai.record_unique
#print axioms Bonsai.dictionary
#print axioms Bonsai.character_eq_jacobiTrudi
#print axioms Bonsai.schur_eq_hallInner_jacobiTrudi
#print axioms Bonsai.gap_forever
#print axioms Bonsai.infinite_blockers
#print axioms Bonsai.permanent_family
#print axioms Bonsai.negative_four
#print axioms Bonsai.no_mask
#print axioms Bonsai.long_arm_blocker
#print axioms Bonsai.balanced_family

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isProjectModule (m : Name) : Bool := (`Record).isPrefixOf m || m == `Solution
  for m in env.header.moduleNames do
    if isProjectModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/Audit.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProjectModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no project declarations were found to audit"
  logInfo m!"Checked {audited} declarations against {permitted}"
