import Kernel.Proofs.NetRunRxStores
import Kernel.Proofs.NicBarRead

namespace Kernel.Proofs.Direct.NetRun

open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem rx_reposted (m : Ram) (pos id : Nat)
    (back : ∀ i < 16, (peek m (BitVec.ofNat 64 (rxEntry pos + i))).isSome) :
    readBytes (rxStored m pos id) (rxEntry pos) 16 = some (rxBytes m pos id) :=
  NicBar.readBytes_eq (m := rxStored m pos id) (a := rxEntry pos)
    (data := rxBytes m pos id) (rx_bytes m pos id back)

end Kernel.Proofs.Direct.NetRun
