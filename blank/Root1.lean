module
public import Search
@[expose] public section

namespace Worm
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem root1 : safe 30 (start 1) = true := by decide +kernel
#print axioms root1
end Worm
