import Harness.Proofs.IrqBase
import Harness.Proofs.IrqPipeUser
import Harness.Proofs.CopyBridge
import Harness.Proofs.VmClockConfinement
import Harness.Proofs.VmMunmapFull
import Harness.Proofs.VmHugeFixedMap
import Harness.Proofs.VmHugeSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

namespace JobChannel.HTTPS.Agent.Low

derive_irq Transfer.procedure, Transfer.uaccessOkFault, Transfer.copyToUserFault,
  Transfer.emptyProcedure, Transfer.uaccess_ok_base, Transfer.uaccess_ok_empty,
  maxSize, Trap.load64Step, Channel.dec32Step, Channel.and8Imm8Step, Channel.add32MemStep,
  Channel.cmp32Imm8Step, Channel.imul64Imm32Step

derive_irq VmClock.Covered,
  sys_munmap_huge, sys_munmap, sys_mmap_huge_fixed, sys_mmap_huge_search,
  sys_arch_prctl_confined, sys_munmap_confined, sys_brk_confined, sys_mmap_confined,
  user_map_page_confined, user_unmap_range_confined, user_map_huge_page_confined,
  user_unmap_huge_range_confined, VmClock.Preserved.authority, VmClock.Preserved.confined,
  VmClock.Preserved.quiet, VmClock.Preserved.fds, VmClock.Preserved.spaces,
  VmClock.Preserved.otherProcs, VmClock.Preserved.ofiles, VmClock.Preserved.pipes,
  VmClock.Preserved.inodes, VmClock.Preserved.waits

end JobChannel.HTTPS.Agent.Low
