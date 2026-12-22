import Harness.Proofs.IrqDerive
import Harness.Proofs.IrqView
import Harness.Proofs.ElfOps
import Harness.Proofs.NicSysABI
import Harness.Proofs.RoleAuthority

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

namespace JobChannel.HTTPS.Agent.Low

derive_irq Fetched.advance, EffectAt.held, call, Direct.Flow.trans, Direct.Flow.allow,
  Direct.Flow.push, Direct.Flow.mapped, Direct.Flow.live, Direct.Flow.tick,
  Direct.Flow.frame, Direct.Flow.quiet, Direct.Flow.order, Direct.Flow.fixed,
  Channel.SyscallResult.dest, Channel.SyscallResult.rsp, Channel.SyscallResult.rax,
  Channel.SyscallResult.callee, Channel.SyscallResult.flow, Channel.sameFds_of_flow,
  Channel.sameAuthority_of_flow, Sched.Trail.order, Sched.Trail.frame,
  Sched.Trail.quiet, Sched.Trail.tick, Sched.Trail.ctrl, Sched.Trail.trans,
  ElfExec.AbiReturn.dest, ElfExec.AbiReturn.ptr, ElfExec.AbiReturn.keep, ElfExec.AbiReturn.trail,
  NicSys.Returned.dest, NicSys.Returned.trace, NicSys.Returned.stack, NicSys.Returned.val,
  NicSys.AbiReturn.toReturned, NicSys.AbiReturn.saved, NicSys.Trace.order, NicSys.Trace.cpu,
  NicSys.Trace.frame, NicSys.Trace.tick, NicSys.Trace.confinement

end JobChannel.HTTPS.Agent.Low
