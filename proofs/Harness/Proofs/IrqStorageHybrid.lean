import Harness.Proofs.IrqStorage
import Harness.Proofs.HybridCopyBase
import Harness.Proofs.HybridCopyCrossing
import Harness.Proofs.HybridCopyFileRead
import Harness.Proofs.HybridCopyFileWrite
import Harness.Proofs.HybridCopyPipe
import Harness.Proofs.HybridCopyString

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

namespace JobChannel.HTTPS.Agent.Low

derive_irq Transfer.HybridCopy.Context.ofBase, Transfer.HybridCopy.Context.span,
  Transfer.HybridCopy.procedure, Transfer.HybridCopy.copy_from_user,
  Transfer.HybridCopy.copy_to_user, Transfer.HybridCopy.copy_str_from_user,
  Transfer.HybridCopy.sys_read_pipe, Transfer.HybridCopy.sys_write_pipe,
  Transfer.HybridCopy.sys_read_file, Transfer.HybridCopy.sys_write_file

derive_irq Pipes.Back.dest, Pipes.Back.ptr, Pipes.Back.keep, Direct.Moved.flow, Direct.Moved.copied,
  Transfer.HybridCopy.FileReadResult.dest, Transfer.HybridCopy.FileReadResult.rsp,
  Transfer.HybridCopy.FileReadResult.rax, Transfer.HybridCopy.FileReadResult.saved,
  Transfer.HybridCopy.FileReadResult.cursor, Transfer.HybridCopy.FileReadResult.frame,
  Transfer.HybridCopy.FileReadResult.bytes, Transfer.HybridCopy.FileReadResult.quiet,
  Ramfs.FileWriteResult.dest, Ramfs.FileWriteResult.rsp, Ramfs.FileWriteResult.rax,
  Ramfs.FileWriteResult.saved, Ramfs.FileWriteResult.cursor, Ramfs.FileWriteResult.frame,
  Ramfs.FileReadResult.dest, Ramfs.FileReadResult.rsp, Ramfs.FileReadResult.rax,
  Ramfs.FileReadResult.saved, Ramfs.FileReadResult.cursor, Ramfs.FileReadResult.frame,
  Transfer.CopyContext.span

derive_irq Transfer.HybridCopy.Context.ofHugePair, Transfer.HybridCopy.sysRead_refines_read,
  Transfer.HybridCopy.sysWrite_file_refines_patch, Transfer.HybridCopy.Crossing.ofMaps,
  Transfer.HybridCopy.Crossing.context, Transfer.HybridCopy.Crossing.parts,
  Transfer.HybridCopy.Crossing.fromUser, Transfer.HybridCopy.Crossing.toUser,
  Transfer.HybridCopy.Crossing.string, Transfer.HybridCopy.Crossing.readPipe,
  Transfer.HybridCopy.Crossing.writePipe, Transfer.HybridCopy.Crossing.readFile,
  Transfer.HybridCopy.Crossing.writeFile, Transfer.HybridCopy.Crossing.low,
  Transfer.HybridCopy.Crossing.cross, Transfer.HybridCopy.Crossing.cap

end JobChannel.HTTPS.Agent.Low
