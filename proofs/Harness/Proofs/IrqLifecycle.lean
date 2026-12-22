import Harness.Proofs.IrqDispatch
import Harness.Proofs.ProcLifecycle
import Harness.Proofs.GlobalConfinement
import Harness.Proofs.ImageCommit
import Harness.Proofs.ExcEntry
import Harness.Proofs.ExecVecHybrid

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
namespace JobChannel.HTTPS.Agent.Low
open Channel

derive_irq proc_exit, procExit_final, procExit_preserves_confinedFds, procExit_preserves_authority,
  sys_wait4, sysWait4_preserves_confinedFds, sysWait4_preserves_authority, sys_fork,
  sysFork_preserves_confinedFds, sysFork_child_no_net, globalConfinement_preserved_fork

derive_irq ElfExec.image_commit, ElfExec.imageCommit_preserves_tables, sys_execve,
  sysExecve_preserves_confinedFds, sysExecve_preserves_authority,
  globalConfinement_preserved_execve

derive_irq Channel.ExecVec.walk, Channel.ExecVec.pair, Channel.execCopyVec_discharged,
  Channel.sys_execve_discharged, Channel.sys_execve_from_memory,
  StackCopy.HybridBuffers.copyFromUser, StackCopy.HybridBuffers.copyToUser

derive_irq ExcEntry.trap_bad_resume, ExcEntry.isr_db_ist1, ExcEntry.faultCall,
  ExcEntry.faultToScheduler, ExcEntry.returnUser, ExcEntry.scheduleToExit,
  ExcEntry.isr_fault_common, ExcEntry.debugToRing3, ExcEntry.badResumeToRing3

end JobChannel.HTTPS.Agent.Low
