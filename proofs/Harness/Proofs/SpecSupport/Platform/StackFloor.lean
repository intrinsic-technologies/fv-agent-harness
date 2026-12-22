set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.Low

def stackFloor : Nat := 0x1200000
theorem stackFloor_min : 0x1200000 ≤ stackFloor := by decide
theorem stackFloor_max : stackFloor ≤ 0x1209000 := by decide

namespace Irq.Low
def stackFloor : Nat := 0x1209000
theorem stackFloor_min : 0x1200000 ≤ stackFloor := by decide
theorem stackFloor_max : stackFloor ≤ 0x1209000 := by decide
end Irq.Low
end JobChannel.HTTPS.Agent.Low
