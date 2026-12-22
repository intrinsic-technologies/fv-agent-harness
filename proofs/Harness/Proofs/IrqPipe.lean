import Harness.Proofs.IrqLifecycle
import Harness.Proofs.IrqPipeUser
import Harness.Proofs.IrqReleaseWalk
import Harness.Proofs.SysPipe2
import Harness.Proofs.SysRwv
import Harness.Proofs.SysPoll
import Harness.Proofs.PipeFlow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
namespace JobChannel.HTTPS.Agent

derive_irq Low.sysPipe2_efault, Low.sysPipe2_preserves_confinedFds, Low.sysReadv_efault, Low.sysWritev_efault,
  Low.sysIoStep_fault, Low.sysIoCallback_of_access, Low.sysRwv, Low.sysPoll_efault, Low.sysPoll, Low.PollResult.preserves, Low.PollResult.blocked

derive_irq Low.Dispatch.writeCompleteFlow, Low.Dispatch.readCompleteFlow,
  Low.Dispatch.dispatchParkedRead, Low.Dispatch.dispatchWriteComplete,
  Low.Dispatch.doSyscallReadComplete, Low.Exchange.scheduledPipeExchange,
  Low.Exchange.contiguousPipeExchange, scheduledPipeWrite, scheduledCloseEof, scheduledCloseEpipe

derive_irq exchangeBatch, exchangeCoreReturn, writeCoreReturn, eofCoreReturn, epipeCoreReturn,
  CloseReturn.histories, CompiledSeries.ofWriteComplete, CompiledSeries.ofReadComplete,
  CompiledSeries.ofEof, CompiledSeries.ofEpipe, CompiledWalk.series, CompiledWalk.toWalk,
  CompiledSeries.ofSeries, CompiledSeries.checked, CompiledWalk.checked_irq, Pipes.Checked.frames, Pipes.Checked.effect, Pipes.Checked.privateSteps,
  Pipes.Frames.keep, Pipes.Checked.issued_eq, Pipes.Checked.acquired_eq

derive_irq Low.Exchange.ExchangeResult.cuts, Low.Exchange.ExchangeResult.covered,
  Low.Exchange.ExchangeResult.quiet, Low.Exchange.ExchangeResult.cpl3,
  Low.Exchange.ExchangeResult.cr3, Low.Exchange.ExchangeResult.rip,
  Low.Exchange.ExchangeResult.rax, Low.Exchange.ExchangeResult.delivered,
  Low.Exchange.ExchangeResult.sentEq, Low.Exchange.ExchangeResult.takenEq,
  Low.Exchange.ExchangeResult.drained, exchangeRegsKept, writeRegsKept,
  WriteResult.cuts, WriteResult.covered, WriteResult.quiet, WriteResult.cpl3,
  WriteResult.cr3, WriteResult.rip, WriteResult.rax, WriteResult.highPreserved,
  CloseReturn.order, CloseReturn.covered, CloseReturn.quiet, CloseReturn.cpl3,
  CloseReturn.cr3, CloseReturn.rip, CloseReturn.rax, CloseReturn.regs, CloseReturn.high,
  EofResult.toCloseReturn, EpipeResult.toCloseReturn, EpipeResult.regsKept

derive_irq Pipes.Receipt.single, Pipes.Single.event, Pipes.Single.tail, Pipes.Waits.order,
  Pipes.Occurs.order, Low.Received.result, Low.Received.bytes

end JobChannel.HTTPS.Agent
