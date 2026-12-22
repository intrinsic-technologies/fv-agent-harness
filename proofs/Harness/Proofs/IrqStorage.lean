import Harness.Proofs.IrqNic
import Harness.Proofs.IrqStorageNmi
import Harness.Proofs.RamfsQueryEnd
import Harness.Proofs.RamfsMutate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

namespace JobChannel.HTTPS.Agent.Low

derive_irq Transfer.procedure, Transfer.fromReturnOfProcedure, Transfer.toReturnOfProcedure,
  Transfer.writeRuleOfContext, Transfer.readRuleOfContext, Transfer.syscallComplete,
  Transfer.writeComplete, Transfer.readComplete, RamfsPath.copy_str_from_user

derive_irq Ramfs.ramfs_perm, Ramfs.fill_stat_inode, Ramfs.dir_has_children, Ramfs.inode_alloc,
  Ramfs.ramfs_read_kernel, Ramfs.ramfs_read_kernel_eof, Ramfs.ramfs_write_kernel,
  Ramfs.ramfs_write_kernel_zero, Ramfs.ramfs_write_kernel_oversize,
  Ramfs.ramfsWrite_byte_spec, Ramfs.ramfsRead_refines_read, Ramfs.ramfsWrite_refines_patch,
  Ramfs.sys_read_file, Ramfs.sys_write_file, Ramfs.sys_write_file_short,
  Ramfs.sys_read_efault, Ramfs.sys_write_efault, Ramfs.sys_fstat_efault,
  Ramfs.sys_write_rdonly, Ramfs.sys_read_wronly, Ramfs.sys_fstat, Ramfs.sys_lseek,
  Ramfs.sysRead_refines_read, Ramfs.sysWrite_refines_patch, Ramfs.sysWrite_file_refines_patch

derive_irq RamfsPath.End.resolve_user_direct, RamfsPath.End.ramfs_resolve_exec_direct,
  RamfsPath.End.sys_chmod_direct, RamfsPath.End.sys_stat_direct, RamfsPath.End.sys_mkdir_direct,
  RamfsPath.End.sys_getcwd_direct, RamfsPath.End.sys_getdents64_direct

derive_irq RamfsMut.BootFS.ramfs_init, RamfsMut.sys_open, RamfsMut.sys_rmdir,
  RamfsMut.sys_unlink, RamfsMut.sys_chdir, RamfsMut.sys_rename,
  RamfsMut.sysRename_preserves_confinedFds, Channel.ramfs_truncate, Channel.ramfs_inode_put,
  Channel.ofilePutNonPipe_discharged, Channel.ofile_put_any_verified, Channel.sys_close_any_verified,
  Channel.fd_close_all_verified, Channel.fd_close_on_exec_verified,
  Channel.fd_close_all_preserves_confined_verified

end JobChannel.HTTPS.Agent.Low
