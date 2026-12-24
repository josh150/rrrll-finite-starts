module
public import Search
@[expose] public section

namespace Worm
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem root0 : safe 30 (start 0) = true := by decide +kernel
#print axioms root0
end Worm
