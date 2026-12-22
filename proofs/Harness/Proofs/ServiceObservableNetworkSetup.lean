import Harness.Proofs.ServiceObservableNetwork

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure.Retry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure SetupEntry (s : Slot.CPU) (mac : Bytes) : Prop extends
    NetworkEntry s 0x27d 1 (pcAt 0x155e) where
  dest : Destination s
  source : Resident s.external accessAddr mac
  height : (stackPtr s).toNat ≤ (gpr s 7).toNat
  one : DataReadable s (gpr s 7) 8
  two : DataReadable s (gpr s 7+8) 8
  three : DataReadable s (gpr s 7+16) 8

end JobChannel.HTTPS.Agent.ServiceElf.Secure.Retry
