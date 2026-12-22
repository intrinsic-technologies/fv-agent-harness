import Harness.Proofs.IrqStorageHybrid
import Harness.Proofs.DispatchFull
import Harness.Proofs.ScheduleLoadFull
import Harness.Proofs.SyscallEntry
import Harness.Proofs.TrapExit

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
namespace JobChannel.HTTPS.Agent.Low
open Dispatch

theorem Irq.trapKeptSample {s t : Cpu} (h : Trap.TrapKept s t) (u : Cpu) :
    Trap.TrapKept s {t with
      external := u.external
      oracle := u.oracle
      traceEventsRev := u.traceEventsRev
      Next_IP := u.Next_IP} :=
  h.trans (.ofFixed rfl)

derive_irq Trap.syscallEntry, Trap.syscallReturnJmp, Trap.trapExitSysretq, Trap.trapExitIretq,
  doSyscall_enosys, doSyscall_net_deny, doSyscall_net_allow, doSyscall_service_input,
  doSyscall_fs_deny, doSyscall_fork_deny

derive_irq route_read, route_write, route_readv, route_writev, route_open, route_close,
  route_lseek, route_fstat, route_stat8, route_stat9, route_chmod, route_getdents64,
  route_mkdir, route_rmdir, route_unlink, route_rename, route_chdir, route_getcwd,
  route_brk, route_mmap, route_munmap, route_arch_prctl, route_fork, route_execve,
  route_wait4, route_exit_group, route_kill, route_pipe2, route_dup2, route_fcntl,
  route_poll, route_getpid, route_clock_gettime, route_getrandom, route_tx, route_rx,
  route_read_api_token

derive_irq dispatchNetDeny, dispatchApiTokenDenied, dispatchApiToken, dispatchFsDeny, dispatchForkDeny, dispatchEnosys,
  dispatchGetpid, dispatchClose, dispatchDup2, dispatchFcntl, scheduledNetDeny,
  scheduledFsDeny, scheduledForkDeny, scheduleAndLoadFull, scheduleAndLoadUntilWake

end JobChannel.HTTPS.Agent.Low
