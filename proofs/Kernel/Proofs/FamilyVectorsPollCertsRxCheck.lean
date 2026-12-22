import Kernel.Proofs.FamilyVectorsPollFreshFront
import Kernel.Proofs.FamilyVectorsPollFreshBody
import Kernel.Proofs.FamilyVectorsPollRetry
import Kernel.Proofs.FamilyVectorsPollExit
import Kernel.Proofs.NicAdminMacTrackRxSource
import Kernel.Proofs.FamilyVectorsPollNicCerts
import Kernel.Proofs.FamilyVectorsPollNicCall

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtScan.scanDenied
tamex_read SlotModel.Borrow.Poll.Scanned.waitK
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.block
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollInvalid
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Head.step
tamex_read SlotModel.Borrow.Poll.netCallK
tamex_read SlotModel.Borrow.Poll.rxOfflineK
tamex_read SlotModel.Borrow.Poll.rxStartK
tamex_read SlotModel.Borrow.Poll.rxDoneCallK
tamex_read SlotModel.Borrow.Poll.txSpaceK
tamex_read SlotModel.Borrow.Poll.txDoneK
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NetRun.Ready.rxReturn
tamex_read SlotModel.Borrow.Poll.freshFetchK
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Fetch.loaded
tamex_read SlotModel.Borrow.Poll.startK
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Fetch.fault
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.invalidAt
tamex_read SlotModel.Borrow.Poll.AtRetryHandler.pollFetchK
tamex_read SlotModel.Borrow.Poll.Loaded.scanRetryK
tamex_read SlotModel.Borrow.Poll.Scanned.writeEntryK
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.WriteCall.finish
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.check_state
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.check_sign
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.infinite_timeout
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.finite_timeout
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy (SCert)
set_option autoImplicit false

theorem pollCall2086ed {t : Addr} {x : View} (ip : x.pc = 0x2086ed) (sp : x.regs[4] = t-344)
    (lo : 0x1220170 ≤ t.toNat) (hi : t.toNat ≤ 0x123fff8) (nz : Direct.NanoTime.mhz x.ram ≠ 0) :
    SCert 19 x (fun y => ∃ tick, Direct.NanoTime.CallPost (t-368) 0x2086f2 x tick y) :=
  NanoTime.pollCallK NanoTime.site2086ed ip sp lo hi nz

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
tamex_read SlotModel.Borrow.Poll.pollCall2086ed
end Kernel.Proofs.Direct.SlotModel.StackCopy
