import Kernel.Proofs.NicAdminMacBaseRxCheck
import Kernel.Proofs.RunServiceRamfsWriteReplay

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

tamex_read SlotModel.StackCopy.HighCopy.kzero_page_tameP
tamex_read SlotModel.StackCopy.HighCopy.memset_tameP
tamex_read SlotModel.RamfsWrite.Expanded.allocate
tamex_read SlotModel.RamfsWrite.Expanded.finish
tamex_read SlotModel.RamfsWrite.Expanded.gapTrack

tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.entry
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.startLoop
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.chunk
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.copyArgs
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.advance
tamex_read SlotModel.RamfsWrite.noFree

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
