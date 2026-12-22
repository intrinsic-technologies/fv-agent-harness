import Harness.Proofs.PollNic
import Harness.Proofs.HybridCopyPipe
import Harness.Proofs.HybridCopyFileRead
import Harness.Proofs.HybridCopyFileWrite
import Harness.Proofs.RamfsWiring
import Harness.Proofs.ConfinementAll
import Harness.Proofs.VmClockConfinement
import Harness.Proofs.PipeFlow
import Harness.Proofs.ExcEntry
import Harness.Proofs.ScheduleLoadFull
import Harness.Proofs.IdlePoll
import Harness.Proofs.SyscallEntry
import Harness.Proofs.TrapExit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Low Low.Loop Low.Channel Unified
open Low.Sched (M D R)
open Low.Direct (Flow StackPart Protected)

variable {r : KernelRun} {k l depth : Nat} {root ret sp : Word} {s : Fin 16}

open Low.Dispatch (CleanDispatch DispatchInput ServiceNr NetDenied FsNr)
open Kernel.Spec.PacketFilter (FilterConfig)
open Low.Transfer (InvalidUserSpan)
open Low.Trap (kstackTf StackBacked)
open Low.Sched (Slot proc field)
open Pipes (small_add)

open RamfsPath (CharPages)
open RamfsPath.Spec (Window Data Tree UserPath cwd resolvePath)
open RamfsPath.End

inductive KernelEntry where
  | syscall (nr : Nat)
  | syscall_entry | trap_exit | isr_fault_common | isr_db_ist1 | trap_bad_resume
  | fault_dispatch | proc_exit | schedule_and_load | idle_poll_head

abbrev Rule := KernelRun → Nat → (Nat → Prop) → Prop

namespace Input

def sys_read_pipe : Rule := fun r k P =>
  ∃ (root ret buf asked : Word) (d : Harness.Pipe) (live : Startup.Window.Present) (len : Nat),
    Syscall r k root ret d false buf asked ∧ Pipes.Window r k 0 d ∧
    decision r k d false asked = .copy len ∧
    Transfer.CopyContext r k root (Pipes.actor d false) live buf len ∧
    P = (fun l => l = k + (afterRead 0 (Transfer.checkCost buf len) (Transfer.copyCost buf len) len + 19) ∧
      Flow r k l (Dispatch.PipeReadMask (R r k 4) d (Pipes.actor d false) buf len))

def sys_read_file : Rule := fun r k P =>
  ∃ (root ret buf asked : Word) (slot : Fin 16) (fd : Fin 32) (idx : Fin 128)
      (i : Fin 256) (d : Harness.Pipe) (live : Startup.Window.Present),
    Ramfs.FileEntry r k root ret false 12 slot fd idx buf asked ∧
    Ramfs.flagsWord (M r k) idx &&& 3 ≠ 1 ∧
    ofileIdx (M r k) idx = BitVec.ofNat 32 i.val ∧
    Transfer.CopyContext r k root slot live buf (amount asked) ∧
    Pipes.Area (M r k) d ∧ Ramfs.Resident (M r k) ∧
    Ramfs.ReadPool (M r k) ∧ Ramfs.RamfsInvariants (M r k) ∧
    P = (fun l => Ramfs.FileReadResult r k l root ret slot idx i buf
      (Ramfs.requestedRead (M r k) idx i (amount asked)))

def sys_write_pipe : Rule := fun r k P =>
  ∃ (root ret buf asked : Word) (d : Harness.Pipe) (live : Startup.Window.Present) (data : List UInt8),
    Syscall r k root ret d true buf asked ∧ Pipes.Window r k 0 d ∧
    decision r k d true asked = .copy data.length ∧
    Transfer.CopyContext r k root (Pipes.actor d true) live buf data.length ∧
    Pipes.HoldsBytes (M r k) (Transfer.userAt (Transfer.homeOf (Pipes.actor d true)) buf) data ∧
    P = (fun l => l = k + (logSend (afterWrite 0 (Transfer.copyCost buf data.length)) data.length + 6) ∧
      Flow r k l (Dispatch.PipeWriteMask (R r k 4) d))

def sys_write_file : Rule := fun r k P =>
  ∃ (root ret buf asked : Word) (slot : Fin 16) (fd : Fin 32) (idx : Fin 128)
      (i : Fin 256) (d : Harness.Pipe) (live : Startup.Window.Present),
    Ramfs.FileEntry r k root ret true 18 slot fd idx buf asked ∧
    Ramfs.flagsByte (M r k) idx &&& 3 ≠ 0 ∧
    ofileIdx (M r k) idx = BitVec.ofNat 32 i.val ∧
    Transfer.CopyContext r k root slot live buf (amount asked) ∧
    Pipes.Area (M r k) d ∧ Ramfs.Resident (M r k) ∧
    0 < amount asked ∧ Ramfs.CanWrite (M r k) i (Ramfs.writePosition (M r k) idx i).toNat (amount asked) ∧
    P = (fun l => ∃ done, Ramfs.FileWriteResult r k l root ret idx i (if done = 0 then Ramfs.noSpace else num done) ∧
      done ≤ amount asked ∧ (done < amount asked → Ramfs.Exhausted (M r l)))

def sys_read_pipe_hybrid : Rule := fun r k P =>
  ∃ (root ret buf asked : Word) (d : Harness.Pipe) (pa : Word) (len : Nat),
    Syscall r k root ret d false buf asked ∧ Pipes.Window r k 0 d ∧
    decision r k d false asked = .copy len ∧
    Transfer.HybridCopy.Context r k root (Pipes.actor d false) buf len true pa ∧
    P = (fun l => l = k + (afterRead 0 (Transfer.HybridCopy.checkCost buf len) (Transfer.HybridCopy.copyCost buf len) len + 19) ∧
      Flow r k l (Transfer.HybridCopy.PipeReadMask (R r k 4) d pa len) ∧
      Received r k 0 (afterRead 0 (Transfer.HybridCopy.checkCost buf len) (Transfer.HybridCopy.copyCost buf len) len) root ret pa d len)

def sys_read_file_hybrid : Rule := fun r k P =>
  ∃ (root ret buf asked : Word) (slot : Fin 16) (fd : Fin 32) (idx : Fin 128)
      (i : Fin 256) (d : Harness.Pipe) (pa : Word),
    Ramfs.FileEntry r k root ret false 12 slot fd idx buf asked ∧
    Ramfs.flagsWord (M r k) idx &&& 3 ≠ 1 ∧
    ofileIdx (M r k) idx = BitVec.ofNat 32 i.val ∧
    Transfer.HybridCopy.Context r k root slot buf (amount asked) true pa ∧
    Pipes.Area (M r k) d ∧ Ramfs.Resident (M r k) ∧
    Ramfs.ReadPool (M r k) ∧ Ramfs.RamfsInvariants (M r k) ∧
    P = (fun l => Transfer.HybridCopy.FileReadResult r k l root ret pa idx i
      (Ramfs.requestedRead (M r k) idx i (amount asked)))

def sys_write_pipe_hybrid : Rule := fun r k P =>
  ∃ (root ret buf asked : Word) (d : Harness.Pipe) (pa : Word) (data : List UInt8),
    Syscall r k root ret d true buf asked ∧ Pipes.Window r k 0 d ∧
    decision r k d true asked = .copy data.length ∧
    Transfer.HybridCopy.Context r k root (Pipes.actor d true) buf data.length false pa ∧
    Pipes.HoldsBytes (M r k) pa data ∧
    P = (fun l => l = k + (logSend (afterWrite 0 (Transfer.HybridCopy.copyCost buf data.length)) data.length + 6) ∧
      Flow r k l (Dispatch.PipeWriteMask (R r k 4) d) ∧
      let u := afterWrite 0 (Transfer.HybridCopy.copyCost buf data.length)
      Pipes.Receipt r k 0 (logSend u data.length) (logSend u data.length+6)
        root ret (num data.length) d (.send d data))

def sys_write_file_hybrid : Rule := fun r k P =>
  ∃ (root ret buf asked : Word) (slot : Fin 16) (fd : Fin 32) (idx : Fin 128)
      (i : Fin 256) (d : Harness.Pipe) (pa : Word),
    Ramfs.FileEntry r k root ret true 18 slot fd idx buf asked ∧
    Ramfs.flagsByte (M r k) idx &&& 3 ≠ 0 ∧
    ofileIdx (M r k) idx = BitVec.ofNat 32 i.val ∧
    Transfer.HybridCopy.Context r k root slot buf (amount asked) false pa ∧
    Pipes.Area (M r k) d ∧ Ramfs.Resident (M r k) ∧
    0 < amount asked ∧ Ramfs.CanWrite (M r k) i (Ramfs.writePosition (M r k) idx i).toNat (amount asked) ∧
    P = (fun l => ∃ done, Ramfs.FileWriteResult r k l root ret idx i (if done = 0 then Ramfs.noSpace else num done) ∧
      done ≤ amount asked ∧ (done < amount asked → Ramfs.Exhausted (M r l)))

def sys_readv : Rule := fun r k P =>
  ∃ (root ret buf : Word) (d : Harness.Pipe) (n : Nat) (live : Startup.Window.Present),
    Entering r k root (iovEntry false) ret 7 ∧
    R r k 7 = Pipes.process d false ∧
    R r k 6 = num (Pipes.fd d false).val ∧
    R r k 2 = buf ∧
    R r k 1 = num n ∧
    0 < n ∧
    n ≤ 16 ∧
    Space (M r k) (iovSp r k) (12+pushes false+1) ∧
    Transfer.CopyContext r k root (Pipes.actor d false) live buf (n*16) ∧
    StackCopy.LocalBuffer (M r k) (iovSp r k) (n*16) ∧
    Mapped (M r k) d false ∧
    Pipes.Window r k 0 d ∧
    IovAccess r k root d false buf n ∧
    P = (fun l => ∃ u v log, l = k+u ∧ SyscallResult r k (k+u) root ret (R r k 4) v (IovWrites (R r k 4) d) ∧
        IovRun r k root d false 0 (iovItems r k (Pipes.actor d false) buf 0 n) 0 u v log ∧
        IovExact r k 0 u log ∧ log.length ≤ n)

def sysReadv_einval : Rule := fun r k P =>
  ∃ (root ret : Word),
    Entering r k root 0x2028c0 ret 7 ∧
    16 < (R r k 1).toNat ∧
    P = (fun l => SyscallResult r k l root ret (R r k 4) 0xffffffffffffffea (StackPart (R r k 4)))

def sysReadv_efault : Rule := fun r k P =>
  ∃ (root ret buf : Word) (who : Fin 16) (n : Nat),
    Entering r k root 0x2028c0 ret 7 ∧
    R r k 7 = Roles.procAddr who ∧
    R r k 2 = buf ∧
    R r k 1 = num n ∧
    0 < n ∧
    n ≤ 16 ∧
    Space (M r k) (iovSp r k) 12 ∧
    InvalidUserSpan (M r k) who buf (n*16) false ∧
    P = (fun l => SyscallResult r k l root ret (R r k 4) 0xfffffffffffffff2 (StackPart (R r k 4)))

def sysReadv_zero : Rule := fun r k P =>
  ∃ (root ret : Word) (who : Fin 16),
    Entering r k root 0x2028c0 ret 7 ∧
    R r k 7 = Roles.procAddr who ∧
    R r k 1 = 0 ∧
    Space (M r k) (iovSp r k) 12 ∧
    P = (fun l => SyscallResult r k l root ret (R r k 4) 0 (StackPart (R r k 4)))

def sys_writev : Rule := fun r k P =>
  ∃ (root ret buf : Word) (d : Harness.Pipe) (n : Nat) (live : Startup.Window.Present),
    Entering r k root (iovEntry true) ret 7 ∧
    R r k 7 = Pipes.process d true ∧
    R r k 6 = num (Pipes.fd d true).val ∧
    R r k 2 = buf ∧
    R r k 1 = num n ∧
    0 < n ∧
    n ≤ 16 ∧
    Space (M r k) (iovSp r k) (12+pushes true+1) ∧
    Transfer.CopyContext r k root (Pipes.actor d true) live buf (n*16) ∧
    StackCopy.LocalBuffer (M r k) (iovSp r k) (n*16) ∧
    Mapped (M r k) d true ∧
    Pipes.Window r k 0 d ∧
    IovAccess r k root d true buf n ∧
    P = (fun l => ∃ u v log, l = k+u ∧ SyscallResult r k (k+u) root ret (R r k 4) v (IovWrites (R r k 4) d) ∧
        IovRun r k root d true 0 (iovItems r k (Pipes.actor d true) buf 0 n) 0 u v log ∧
        IovExact r k 0 u log ∧ log.length ≤ n)

def sysWritev_einval : Rule := fun r k P =>
  ∃ (root ret : Word),
    Entering r k root 0x2029c0 ret 7 ∧
    16 < (R r k 1).toNat ∧
    P = (fun l => SyscallResult r k l root ret (R r k 4) 0xffffffffffffffea (StackPart (R r k 4)))

def sysWritev_efault : Rule := fun r k P =>
  ∃ (root ret buf : Word) (who : Fin 16) (n : Nat),
    Entering r k root 0x2029c0 ret 7 ∧
    R r k 7 = Roles.procAddr who ∧
    R r k 2 = buf ∧
    R r k 1 = num n ∧
    0 < n ∧
    n ≤ 16 ∧
    Space (M r k) (iovSp r k) 12 ∧
    InvalidUserSpan (M r k) who buf (n*16) false ∧
    P = (fun l => SyscallResult r k l root ret (R r k 4) 0xfffffffffffffff2 (StackPart (R r k 4)))

def sysWritev_zero : Rule := fun r k P =>
  ∃ (root ret : Word) (who : Fin 16),
    Entering r k root 0x2029c0 ret 7 ∧
    R r k 7 = Roles.procAddr who ∧
    R r k 1 = 0 ∧
    Space (M r k) (iovSp r k) 12 ∧
    P = (fun l => SyscallResult r k l root ret (R r k 4) 0 (StackPart (R r k 4)))

def sys_open : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    RamfsMut.Room (M r k) sp ∧
    RamfsMut.Entry r k root 0x203c70 sp ret ∧
    Direct.Mapped r k root ∧
    R r k 7 = Roles.procAddr slot ∧
    MutationAccess r root ∧
    RamfsMut.LiveEnds (M r k) ∧
    P = (fun l => RamfsMut.OpenResult r k l root ret sp slot)

def sys_close : Rule := fun r k P =>
  ∃ (root ret sp : Word) (depth : Nat) (slot : Fin 16) (fd : Fin 32) (idx : Fin 128),
    5 ≤ depth ∧
    Reached r k root 0x202ac0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp (depth + 2) ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    R r k 6 = num fd.val ∧
    fdOfile (M r k) slot fd = idx.val + 1 ∧
    PipeIdxValid (M r k) ∧
    ValidRamfsLinks r root ∧
    P = (fun l => SyscallResult r k l root ret sp 0 (FdLifecycleMask sp slot))

def sys_close_ebadf : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Reached r k root 0x202ac0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    (31 < (R r k 6).toNat ∨
      ∃ fd : Fin 32, R r k 6 = num fd.val ∧
        (fdOfile (M r k) slot fd = 0 ∨ 128 < fdOfile (M r k) slot fd)) ∧
    P = (fun l => SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False))

def sys_lseek : Rule := fun r k P =>
  ∃ (root ret : Word) (slot : Fin 16) (fd : Fin 32) (idx : Fin 128) (i : Fin 256),
    Entering r k root 0x202b30 ret 1 ∧ LiveTables (M r k) ∧ Ramfs.Resident (M r k) ∧
    fdOfile (M r k) slot fd = idx.val+1 ∧ R r k 7 = Roles.procAddr slot ∧ R r k 6 = num fd.val ∧
    Ramfs.ValidSeekFile (M r k) idx i ∧
    P = (fun l => let target := Ramfs.seekResult (M r k) idx i (R r k 2) (R r k 1)
      SyscallResult r k l root ret (R r k 4) (target.getD (Ramfs.seekError (ofileKind (M r k) idx)))
        (Ramfs.SeekMask (R r k 4) idx target) ∧
      Ramfs.filePosition (M r l) idx = target.getD (Ramfs.filePosition (M r k) idx))

def sys_fstat : Rule := fun r k P =>
  ∃ (root ret : Word) (slot : Fin 16) (fd : Fin 32) (idx : Fin 128) (i : Fin 256) (live : Startup.Window.Present),
    Entering r k root 0x202c00 ret 21 ∧ LiveTables (M r k) ∧ Ramfs.Resident (M r k) ∧
    fdOfile (M r k) slot fd = idx.val+1 ∧ R r k 7 = Roles.procAddr slot ∧ R r k 6 = num fd.val ∧
    Ramfs.StatSource (M r k) idx i ∧ Transfer.CopyContext r k root slot live (R r k 2) 32 ∧
    P = (fun l => SyscallResult r k l root ret (R r k 4) 0
      (fun x => StackPart (R r k 4) x ∨ Ramfs.StatUser slot (R r k 2) x) ∧
      Ramfs.StatValue (M r k) (M r l) idx i slot (Transfer.userAt (Transfer.homeOf slot) (R r k 2)))

def sys_stat : Rule := fun r k P =>
  ∃ (root ret : Word) (who : Fin 16) (xs : RamfsPath.Spec.Bytes) (ok : Bool),
    Reached r k root 0x204250 ∧ Direct.Mapped r k root ∧ Window (M r k) (R r k 4) ∧
    Contains (M r k) (R r k 4) ret ∧ ret.toNat < 2^32 ∧ Data (M r k) ∧
    R r k 7 = Roles.procAddr who ∧ CharPages (M r k) who (R r k 6) 256 ∧
    UserPath (M r k) who (R r k 6) xs ∧ 0 < xs.length ∧ Tree (M r k) ∧ cwd (M r k) who < 256 ∧
    CopyPlan (M r k) who (R r k 2) 32 ok ∧
    P = (fun l => StatReply r k l root ret who xs (R r k 2) ok)

def sys_lstat : Rule := fun r k P =>
  ∃ (root ret : Word) (who : Fin 16) (xs : RamfsPath.Spec.Bytes) (ok : Bool),
    Reached r k root 0x204250 ∧ Direct.Mapped r k root ∧ Window (M r k) (R r k 4) ∧
    Contains (M r k) (R r k 4) ret ∧ ret.toNat < 2^32 ∧ Data (M r k) ∧
    R r k 7 = Roles.procAddr who ∧ CharPages (M r k) who (R r k 6) 256 ∧
    UserPath (M r k) who (R r k 6) xs ∧ 0 < xs.length ∧ Tree (M r k) ∧ cwd (M r k) who < 256 ∧
    CopyPlan (M r k) who (R r k 2) 32 ok ∧
    P = (fun l => StatReply r k l root ret who xs (R r k 2) ok)

def sys_chmod : Rule := fun r k P =>
  ∃ (root ret : Word) (who : Fin 16) (xs : RamfsPath.Spec.Bytes),
    Reached r k root 0x204310 ∧ Direct.Mapped r k root ∧ Window (M r k) (R r k 4) ∧
    Contains (M r k) (R r k 4) ret ∧ ret.toNat < 2^32 ∧ Data (M r k) ∧
    R r k 7 = Roles.procAddr who ∧ CharPages (M r k) who (R r k 6) 256 ∧
    UserPath (M r k) who (R r k 6) xs ∧ 0 < xs.length ∧ Tree (M r k) ∧ cwd (M r k) who < 256 ∧
    P = (fun l => ChmodReply r k l root ret who xs (lo (stage r k) 2))

def sys_getdents64 : Rule := fun r k P =>
  ∃ (root ret : Word) (who : Fin 16) (fd : Fin 32) (file : Fin 128) (ok : Bool),
    Reached r k root 0x2043b0 ∧ Direct.Mapped r k root ∧ Window (M r k) (R r k 4) ∧
    Contains (M r k) (R r k 4) ret ∧ ret.toNat < 2^32 ∧ Data (M r k) ∧
    R r k 7 = Roles.procAddr who ∧ R r k 6 = num fd.val ∧
    fdOfile (M r k) who fd = file.val+1 ∧ ofileKind (M r k) file = 2 ∧ 72 ≤ (R r k 1).toNat ∧
    (let n := (RamfsPath.Spec.pack (M r k)
      (RamfsPath.Spec.dentPage (M r k) file (R r k 1).toNat).1).length
     0 < n → CopyPlan (M r k) who (R r k 2) n ok) ∧
    P = (fun l => DentReply r k l root ret who fd file (R r k 2) (R r k 1) ok)

def sys_mkdir : Rule := fun r k P =>
  ∃ (root ret : Word) (who : Fin 16) (xs : RamfsPath.Spec.Bytes),
    Reached r k root 0x2045f0 ∧ Direct.Mapped r k root ∧ Window (M r k) (R r k 4) ∧
    Contains (M r k) (R r k 4) ret ∧ ret.toNat < 2^32 ∧ Data (M r k) ∧
    R r k 7 = Roles.procAddr who ∧ CharPages (M r k) who (R r k 6) 256 ∧
    UserPath (M r k) who (R r k 6) xs ∧ 0 < xs.length ∧ Tree (M r k) ∧ cwd (M r k) who < 256 ∧
    P = (fun l => MkdirReply r k l root ret who xs (lo (stage r k) 2)
      (RamfsPath.Spec.mkdirCall (M r k) who xs (lo (stage r k) 2)).1)

def sys_rmdir : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    RamfsMut.Room (M r k) sp ∧
    RamfsMut.Entry r k root 0x2047c0 sp ret ∧
    Direct.Mapped r k root ∧
    R r k 7 = Roles.procAddr slot ∧
    MutationAccess r root ∧
    P = (fun l => MutationResult r k root ret sp slot false (RamfsMut.RmdirPost r k root sp) l)

def sys_unlink : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    RamfsMut.Room (M r k) sp ∧
    RamfsMut.Entry r k root 0x204960 sp ret ∧
    Direct.Mapped r k root ∧
    R r k 7 = Roles.procAddr slot ∧
    MutationAccess r root ∧
    RamfsMut.BlockBounds (M r k) ∧
    P = (fun l => MutationResult r k root ret sp slot false (RamfsMut.Unlinked (M r k)) l)

def sys_rename : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    RamfsMut.Room (M r k) sp ∧
    RamfsMut.Entry r k root 0x204ab0 sp ret ∧
    Direct.Mapped r k root ∧
    R r k 7 = Roles.procAddr slot ∧
    MutationAccess r root ∧
    RamfsMut.ParentBounds (M r k) ∧
    P = (fun l => MutationResult r k root ret sp slot false (RamfsMut.Renamed r k root sp) l)

def sys_chdir : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    RamfsMut.Room (M r k) sp ∧
    RamfsMut.Entry r k root 0x204d20 sp ret ∧
    Direct.Mapped r k root ∧
    R r k 7 = Roles.procAddr slot ∧
    MutationAccess r root ∧
    RamfsMut.BlockBounds (M r k) ∧
    (RamfsMut.cwdVal (M r k) slot).toNat < 256 ∧
    P = (fun l => MutationResult r k root ret sp slot true (RamfsMut.ChangedDir (M r k) slot) l)

def sys_getcwd : Rule := fun r k P =>
  ∃ (root ret : Word) (who : Fin 16) (ok : Bool),
    Reached r k root 0x204e80 ∧ Direct.Mapped r k root ∧ Window (M r k) (R r k 4) ∧
    Contains (M r k) (R r k 4) ret ∧ ret.toNat < 2^32 ∧ Data (M r k) ∧
    R r k 7 = Roles.procAddr who ∧ Tree (M r k) ∧ cwd (M r k) who < 256 ∧
    CwdPlan (M r k) who (R r k 6) (R r k 2) ok ∧
    P = (fun l => CwdReply r k l root ret who (R r k 6) (R r k 2) ok)

def sys_brk : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Sched.Here r k root 0x201090 ∧ R r k 4 = sp ∧ Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧ Sched.Room sp 136 ∧ R r k 7 = Roles.procAddr slot ∧
    Sched.IsRoot root ∧ VmClock.Covered r k root slot 0x201090 ∧
    P = (fun l => ∃ v rt, VmClock.Returned r k l rt ret sp v (VmClock.allowed slot sp) ∧
      VmClock.Preserved r k l slot)

def sys_mmap : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Sched.Here r k root 0x201190 ∧ R r k 4 = sp ∧ Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧ Sched.Room sp 168 ∧ R r k 7 = Roles.procAddr slot ∧
    Sched.IsRoot root ∧ VmClock.Covered r k root slot 0x201190 ∧
    P = (fun l => ∃ v rt, VmClock.Returned r k l rt ret sp v (VmClock.allowed slot sp) ∧
      VmClock.Preserved r k l slot)

def sys_munmap : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Sched.Here r k root 0x201340 ∧ R r k 4 = sp ∧ Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧ Sched.Room sp 136 ∧ R r k 7 = Roles.procAddr slot ∧
    Sched.IsRoot root ∧ VmClock.Covered r k root slot 0x201340 ∧
    P = (fun l => ∃ v rt, VmClock.Returned r k l rt ret sp v (VmClock.allowed slot sp) ∧
      VmClock.Preserved r k l slot)

def sys_arch_prctl : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Sched.Here r k root 0x2013a0 ∧ R r k 4 = sp ∧ Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧ Sched.Room sp 136 ∧ R r k 7 = Roles.procAddr slot ∧
    Sched.IsRoot root ∧ VmClock.Covered r k root slot 0x2013a0 ∧
    P = (fun l => ∃ v rt, VmClock.Returned r k l rt ret sp v (VmClock.allowed slot sp) ∧
      VmClock.Preserved r k l slot)

def sys_fork : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Reached r k root 0x2013f0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp 25 ∧
    ret.toNat < 2^32 ∧
    R r k 7 = Roles.procAddr slot ∧
    ForkFacts r k root slot ∧
    P = (fun l => ∃ v, SyscallResult r k l root ret sp v (ForkWrites (M r k) sp slot) ∧
        ForkOutcome (M r k) (M r l) slot v)

def dispatchForkDeny : Rule := fun r k P =>
  ∃ (root ret tf : Word) (slot : Fin 16),
    DispatchInput r k root ret tf slot 22 ∧
    D r k (Roles.procAddr slot + 0x2c8) 32 = 0 ∧
    P = (fun l => CleanDispatch r k l root ret tf slot 0xffffffffffffffff)

def sys_execve : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16) (depth : Nat),
    Reached r k root 0x201980 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp (depth+20) ∧
    ret.toNat < 2^32 ∧
    R r k 7 = Roles.procAddr slot ∧
    ExecFacts (M r k) slot ∧
    ExecInputs r root depth ∧
    P = (fun l => ∃ v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
        ExecOutcome (M r k) (M r l) slot v)

def sys_execve_memory : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16) (depth : Nat),
    Reached r k root 0x201980 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp (depth+20) ∧
    ret.toNat < 2^32 ∧
    R r k 7 = Roles.procAddr slot ∧
    ExecFacts (M r k) slot ∧
    ExecServices r root depth ∧ ExecVec.UserVectors r k root slot ∧
    P = (fun l => ∃ v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
        ExecOutcome (M r k) (M r l) slot v)

def sys_wait4 : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Reached r k root 0x201c50 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp 23 ∧
    ret.toNat < 2^32 ∧
    R r k 7 = Roles.procAddr slot ∧
    LiveTables (M r k) ∧
    (R r k 2 ≠ 0 → WaitMemory r k root slot (R r k 2)) ∧
    P = (fun l => Waited r k l root ret sp slot)

def sys_exit_group : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Sched.Hardware r ∧
    Reached r k root 0x201d60 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp 17 ∧
    ret.toNat < 2^32 ∧
    R r k 7 = Roles.procAddr slot ∧
    ExitReady r k root slot ∧
    P = (fun l => GroupExited r k l root ret sp slot)

def sys_kill : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Sched.Hardware r ∧
    Reached r k root 0x201d80 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp 23 ∧
    ret.toNat < 2^32 ∧
    R r k 7 = Roles.procAddr slot ∧
    (∀ s, ExitReady r k root s) ∧
    P = (fun l => ∃ rt target, Killed r k l root ret sp slot rt target)

def sys_pipe2 : Rule := fun r k P =>
  ∃ (root ret buf : Word) (who : Fin 16),
    Entering r k root 0x202cc0 ret 6 ∧
    R r k 7 = Roles.procAddr who ∧
    R r k 6 = buf ∧
    StackCopy.LocalBuffer (M r k) (pipeArray r k) 16 ∧
    Space (M r k) (pipeSp r k) 12 ∧
    LiveTables (M r k) ∧
    BootReserved (M r k) ∧
    (InvalidUserSpan (M r k) who buf 8 true ∨
      ∃ live, Transfer.CopyContext r k root who live buf 8) ∧
    P = (fun l => Pipe2Safe r k l root ret buf who)

def sys_dup2 : Rule := fun r k P =>
  ∃ (root ret sp : Word) (depth : Nat) (slot : Fin 16) (oldfd newfd : Fin 32) (oldIdx : Fin 128),
    5 ≤ depth ∧
    Reached r k root 0x202df0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp (depth + 6) ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    oldfd ≠ newfd ∧
    R r k 7 = Roles.procAddr slot ∧
    R r k 6 = num oldfd.val ∧
    R r k 2 = num newfd.val ∧
    fdOfile (M r k) slot oldfd = oldIdx.val + 1 ∧
    FdValidTable (M r k) slot ∧
    (ofileRefs (M r k) oldIdx ≠ 0#32 ∨
      (ofileKind (M r k) oldIdx ≠ 3#32 ∧ ofileKind (M r k) oldIdx ≠ 4#32)) ∧
    PipeIdxValid (M r k) ∧
    ValidRamfsLinks r root ∧
    P = (fun l => SyscallResult r k l root ret sp (num newfd.val) (FdLifecycleMask sp slot) ∧
        (fdFlags (M r l) slot newfd &&& 2#8) =
          (fdFlags (M r k) slot oldfd &&& 2#8))

def sys_dup2_same : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16) (fd : Fin 32),
    Reached r k root 0x202df0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    R r k 6 = num fd.val ∧
    R r k 2 = num fd.val ∧
    (1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128) ∧
    P = (fun l => SyscallResult r k l root ret sp (num fd.val) (fun _ => False))

def sys_dup2_ebadf : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Reached r k root 0x202df0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    (31 < (R r k 6).toNat ∨
      ∃ oldfd : Fin 32, R r k 6 = num oldfd.val ∧
        ((fdOfile (M r k) slot oldfd = 0 ∨ 128 < fdOfile (M r k) slot oldfd) ∨
         31 < (R r k 2).toNat)) ∧
    P = (fun l => SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False))

def sys_fcntl_setfd : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16) (fd : Fin 32),
    Reached r k root 0x202ec0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    R r k 6 = num fd.val ∧
    R r k 2 = 2 ∧
    (1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128) ∧
    P = (fun l => SyscallResult r k l root ret sp 0 (FdSlotBytes slot fd) ∧
        (fdFlags (M r l) slot fd &&& 2#8) =
        (fdFlags (M r k) slot fd &&& 2#8))

def sys_fcntl_dupfd : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16) (fd minfd : Fin 32) (oldIdx : Fin 128),
    Reached r k root 0x202ec0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp 7 ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    R r k 6 = num fd.val ∧
    fdOfile (M r k) slot fd = oldIdx.val + 1 ∧
    (R r k 2 = 0 ∨ R r k 2 = 0x406) ∧
    R r k 1 = num minfd.val ∧
    (∃ dst : Fin 32, minfd.val ≤ dst.val ∧ fdOfile (M r k) slot dst = 0) ∧
    P = (fun l => ∃ dst : Fin 32, SyscallResult r k l root ret sp (num dst.val)
          (fun x => StackPart sp x ∨ FdSlotBytes slot dst x ∨ OfileBytes oldIdx x))

def sys_fcntl_ebadf : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Reached r k root 0x202ec0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    (31 < (R r k 6).toNat ∨
      ∃ fd : Fin 32, R r k 6 = num fd.val ∧
        (fdOfile (M r k) slot fd = 0 ∨ 128 < fdOfile (M r k) slot fd)) ∧
    P = (fun l => SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False))

def sys_fcntl_einval : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16) (fd : Fin 32),
    Reached r k root 0x202ec0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    R r k 6 = num fd.val ∧
    (1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128) ∧
    (R r k 2 ≠ 0 ∧ R r k 2 ≠ 1 ∧ R r k 2 ≠ 2 ∧ R r k 2 ≠ 0x406) ∧
    P = (fun l => SyscallResult r k l root ret sp 0xffffffffffffffea (fun _ => False))

def sys_fcntl : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16) (fd : Fin 32),
    Reached r k root 0x202ec0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    R r k 6 = num fd.val ∧
    R r k 2 = 1 ∧
    (1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128) ∧
    P = (fun l => SyscallResult r k l root ret sp
        (if (fdFlags (M r k) slot fd &&& 3#8) ≠ 0#8 then 1 else 0) (fun _ => False))

def sys_fcntl_dupfd_einval : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16) (fd : Fin 32),
    Reached r k root 0x202ec0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    R r k 6 = num fd.val ∧
    (1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128) ∧
    (R r k 2 = 0 ∨ R r k 2 = 0x406) ∧
    31 < (R r k 1).toNat ∧
    P = (fun l => SyscallResult r k l root ret sp 0xffffffffffffffea (fun _ => False))

def sys_fcntl_dupfd_emfile : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16) (fd minfd : Fin 32),
    Reached r k root 0x202ec0 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧
    LiveTables (M r k) ∧
    R r k 7 = Roles.procAddr slot ∧
    R r k 6 = num fd.val ∧
    (1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128) ∧
    (R r k 2 = 0 ∨ R r k 2 = 0x406) ∧
    R r k 1 = num minfd.val ∧
    (∀ j : Fin 32, minfd.val ≤ j.val → fdOfile (M r k) slot j ≠ 0) ∧
    P = (fun l => SyscallResult r k l root ret sp 0xffffffffffffffe8 (fun _ => False))

def sysPoll_einval : Rule := fun r k P =>
  ∃ (root ret : Word),
    Entering r k root 0x208680 ret 1 ∧
    32 < (R r k 2).toNat ∧
    P = (fun l => SyscallResult r k l root ret (R r k 4) 0xffffffffffffffea (StackPart (R r k 4)))

def sysPoll_efault : Rule := fun r k P =>
  ∃ (root ret buf : Word) (who : Fin 16) (n : Nat),
    Entering r k root 0x208680 ret 6 ∧
    R r k 7 = Roles.procAddr who ∧
    R r k 6 = buf ∧
    R r k 2 = num n ∧
    0 < n ∧
    n ≤ 32 ∧
    Space (M r k) (pollSp r k) 12 ∧
    Transfer.InvalidUserSpan (M r k) who buf (n*8) false ∧
    P = (fun l => SyscallResult r k l root ret (R r k 4) 0xfffffffffffffff2 (StackPart (R r k 4)))

def sys_poll : Rule := fun r k P =>
  ∃ (root ret buf : Word) (who : Fin 16) (n : Nat),
    Entering r k root 0x208680 ret 6 ∧
    R r k 7 = Roles.procAddr who ∧
    R r k 6 = buf ∧
    R r k 2 = num n ∧
    n ≤ 32 ∧
    Space (M r k) (pollSp r k) 12 ∧
    StackCopy.LocalBuffer (M r k) (pollSp r k) 296 ∧
    LiveTables (M r k) ∧
    PollLinks (M r k) ∧
    PollAccess r k root who buf n ∧
    ClockReady r k ∧
    PollAllowed (M r k) who (Transfer.userAt (Transfer.homeOf who) buf) n ∧
    P = (fun l => ∃ start j, PollResult r k l root ret buf who n (clockSample r) start j)

def sys_poll_net : Rule := fun r k P =>
  ∃ (root ret buf : Word) (n : Nat),
    NicSys.Runtime r root ∧ Entering r k root 0x208680 ret 6 ∧
    R r k 7 = Roles.procAddr 0 ∧ R r k 6 = buf ∧ R r k 2 = num n ∧ n ≤ 32 ∧
    Space (M r k) (pollSp r k) 12 ∧ NicSys.Room (pollSp r k - 8) ∧
    StackCopy.LocalBuffer (M r k) (pollSp r k) 296 ∧ LiveTables (M r k) ∧
    PollLinks (M r k) ∧ PollAccess r k root 0 buf n ∧ ClockReady r k ∧
    canNet (M r k) 0 ≠ 0 ∧
    P = (fun l => PollNetResult r k l root ret buf n)

def sys_getpid : Rule := fun r k P =>
  ∃ (root ret tf : Word) (slot : Fin 16),
    DispatchInput r k root ret tf slot 31 ∧
    P = (fun l => CleanDispatch r k l root ret tf slot ((D r k (Roles.procAddr slot + 0x2b4) 32).setWidth 64))

def sys_clock_gettime : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Sched.Here r k root 0x206da0 ∧ R r k 4 = sp ∧ Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧ Sched.Room sp 152 ∧ R r k 7 = Roles.procAddr slot ∧
    Sched.IsRoot root ∧ VmClock.Covered r k root slot 0x206da0 ∧
    P = (fun l => ∃ v rt, VmClock.Returned r k l rt ret sp v (VmClock.allowed slot sp) ∧
      VmClock.Preserved r k l slot)

def sys_getrandom : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Sched.Here r k root 0x206bc0 ∧ R r k 4 = sp ∧ Contains (M r k) sp ret ∧
    ret.toNat < 2^32 ∧ Sched.Room sp 136 ∧ R r k 7 = Roles.procAddr slot ∧
    Sched.IsRoot root ∧ VmClock.Covered r k root slot 0x206bc0 ∧
    P = (fun l => ∃ v rt, VmClock.Returned r k l rt ret sp v (VmClock.allowed slot sp) ∧
      VmClock.Preserved r k l slot)

def sys_net_tx : Rule := fun r k P =>
  ∃ (root ret sp buf len : Word) (slot : Fin 16) (cfg : FilterConfig),
    NicSys.Runtime r root ∧
    Reached r k root 0x2094b0 ∧
    NicSys.Caller r k sp ret ∧
    stackFloor + 0x100 ≤ sp.toNat ∧
    NicSys.Args r k (Roles.procAddr slot) buf len ∧
    ∃ cp : NicSys.CopyDmaCb r root,
    NetworkAccess r root cfg ∧
    P = (fun l => NicSys.Returned r k l root sp ret (R r l 0) (NicSys.All sp) ∧
        NicSys.TxAnswer r k l root sp ret slot buf len cp cfg)

def sys_net_rx : Rule := fun r k P =>
  ∃ (root ret sp buf len : Word) (slot : Fin 16) (cfg : FilterConfig),
    NicSys.Runtime r root ∧
    Reached r k root 0x2096d0 ∧
    NicSys.Caller r k sp ret ∧
    stackFloor + 0x100 ≤ sp.toNat ∧
    NicSys.Args r k (Roles.procAddr slot) buf len ∧
    ∃ cp : NicSys.CopyDmaCb r root,
    NetworkAccess r root cfg ∧
    P = (fun l => NicSys.Returned r k l root sp ret (R r l 0) (NicSys.All sp) ∧
        NicSys.RxAnswer r k l root sp slot buf len cp cfg)

def proc_exit : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16),
    Sched.Hardware r ∧
    Reached r k root 0x200f70 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp 15 ∧
    ret.toNat < 2^32 ∧
    R r k 7 = Roles.procAddr slot ∧
    ExitReady r k root slot ∧
    P = (fun l => ProcExited r k l root ret sp slot)

def fault_dispatch : Rule := fun r k P =>
  ∃ (root ret sp : Word) (slot : Fin 16) (tf : Word),
    Sched.Hardware r ∧
    Reached r k root 0x200d00 ∧
    R r k 4 = sp ∧
    Contains (M r k) sp ret ∧
    Space (M r k) sp 19 ∧
    R r k 7 = tf ∧
    Cell (M r k) (tf+120) ∧
    sp.toNat ≤ (tf+120).toNat ∧
    D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val ∧
    ExitReady r k root slot ∧
    P = (fun l => FaultDispatched r k l root sp tf slot)

def dispatchNetDeny (nr : Word) : Rule := fun r k P =>
  ∃ (root ret tf : Word) (slot : Fin 16),
    DispatchInput r k root ret tf slot nr ∧
    ServiceNr nr ∧
    NetDenied (M r k) (Roles.procAddr slot) ∧
    P = (fun l => CleanDispatch r k l root ret tf slot 0xffffffffffffffff)

def dispatchApiToken : Rule := fun r k P =>
  ∃ (root ret tf : Word),
    DispatchInput r k root ret tf 0 36 ∧
    Dispatch.NetAllowed (M r k) (Roles.procAddr 0) ∧
    P = (fun l => l = k+170 ∧ Dispatch.ApiTokenEntry r k l root tf)

def dispatchFsDeny (nr : Word) : Rule := fun r k P =>
  ∃ (root ret tf : Word) (slot : Fin 16),
    DispatchInput r k root ret tf slot nr ∧
    FsNr nr ∧
    D r k (Roles.procAddr slot + 0x2c4) 32 = 0 ∧
    P = (fun l => CleanDispatch r k l root ret tf slot 0xfffffffffffffff3)

def dispatchEnosys (nr : Word) : Rule := fun r k P =>
  ∃ (root ret tf : Word) (slot : Fin 16),
    DispatchInput r k root ret tf slot nr ∧
    37 ≤ nr.toNat ∧
    P = (fun l => CleanDispatch r k l root ret tf slot 0xffffffffffffffda)

def syscall_entry : Rule := fun r k P =>
  ∃ root, Reached r k root 0x207070 ∧ Writable (M r k) Trap.userRspAddr 8 ∧
    StackBacked (M r k) ∧
    P = (fun l => l = k+27 ∧ Entering r l root 0x200c70 0x2070b2 23 ∧
      Flow r k l Trap.TrapEntryMask ∧ R r l 7 = kstackTf ∧ R r l 4 = 0x123ff48 ∧
      Words (M r l) kstackTf (Trap.entryTf r k) ∧ StackBacked (M r l))

def trap_exit : Rule := fun r k P =>
  ∃ (next : Fin 16), ExcEntry.ReturnHardware r next ∧
    Reached r k (Sched.rootOf (some next)) 0x2070b7 ∧ R r k 4 = kstackTf ∧ StackBacked (M r k) ∧
    ExcEntry.frameWord r k 18 = 0x2b ∧ ExcEntry.frameWord r k 21 = 0x23 ∧
    (ExcEntry.frameWord r k 17).toNat < 2^47 ∧
    (R r k 0 ≠ 0 → (ExcEntry.frameWord r k 20).toNat < 2^47) ∧
    P = (fun l => ExcEntry.Returned r k l next)

def isr_db_ist1 : Rule := fun r k P =>
  ∃ root, Reached r k root 0x2071f0 ∧ R r k 4 = 0x121ffd8 ∧
    StackBacked (M r k) ∧ ExcEntry.UserCS (D r k 0x121ffe0 64) ∧
    P = (fun l => l = k+19 ∧ ExcEntry.DebugEntry r k root)

def trap_bad_resume : Rule := fun r k P =>
  ∃ (root sp ret tf : Word) (slot : Fin 16), Sched.Hardware r ∧
    Reached r k root 0x200d90 ∧ R r k 4 = sp ∧ Contains (M r k) sp ret ∧
    Space (M r k) sp 19 ∧ R r k 7 = tf ∧ D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val ∧
    ExitReady r k root slot ∧
    P = (fun l => ExcEntry.BadResume r k l root sp tf slot)

def badResumeToRing3 : Rule := fun r k P =>
  ∃ (root : Word) (slot nxt : Fin 16), Sched.Hardware r ∧ Reached r k root 0x200d90 ∧
    R r k 4 = 0x123ff48 ∧ Contains (M r k) 0x123ff48 0x2071d0 ∧ R r k 7 = kstackTf ∧
    D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val ∧ ExitReady r k root slot ∧
    (∀ m, ExcEntry.BadResume r k m root 0x123ff48 kstackTf slot →
      ∃ old stop ans, ExcEntry.Selection r m slot nxt old stop ans) ∧ ExcEntry.ReturnHardware r nxt ∧
    P = (fun l => ∃ m, ExcEntry.BadResume r k m root 0x123ff48 kstackTf slot ∧
      ∃ ans, ExcEntry.Resumed r m l nxt ans ∧ nxt ≠ slot ∧ D r l (field slot 720) 32 = 11)

def isr_fault_common : Rule := fun r k P =>
  ∃ (root : Word) (slot nxt : Fin 16), Sched.Hardware r ∧ Reached r k root 0x207470 ∧
    R r k 4 = 0x123ffc8 ∧ ExcEntry.UserCS (D r k 0x123ffe0 64) ∧
    D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val ∧ ExitReady r k root slot ∧
    ExcEntry.Available r k root slot nxt ∧ ExcEntry.ReturnHardware r nxt ∧
    P = (fun l => ExcEntry.FaultReturn r k l root slot nxt)

def debugToRing3 : Rule := fun r k P =>
  ∃ (root : Word) (slot nxt : Fin 16), Sched.Hardware r ∧ Reached r k root 0x2071f0 ∧
    R r k 4 = 0x121ffd8 ∧ ExcEntry.UserCS (D r k 0x121ffe0 64) ∧
    D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val ∧ ExitReady r k root slot ∧
    ExcEntry.Available r (k+19) root slot nxt ∧ ExcEntry.ReturnHardware r nxt ∧
    P = (fun l => ExcEntry.DebugEntry r k root ∧ ExcEntry.FaultReturn r (k+19) l root slot nxt ∧
      D r l (field slot 720) 32 = 5)

def schedule_and_load : Rule := fun r k P =>
  ∃ (sp ret tf : Word) (cur old : Option (Fin 16)) (rounds stop : Nat) (nxt : Fin 16)
      (ans : Option Word) (post : Nat → Nat → Prop),
    Sched.Hardware r ∧ Sched.Here r k (Sched.rootOf cur) 0x201f30 ∧ R r k 4 = sp ∧
    Sched.Room sp 312 ∧ Contains (M r k) sp ret ∧ ret.toNat < 2^32 ∧
    R r k 7 = tf ∧ Sched.Dest sp tf ∧ Sched.Roots r k cur ∧
    D r k 0x20d1f8 32 = Sched.key old ∧ D r k (field nxt 728) 64 = Sched.rootOf (some nxt) ∧
    Sched.FullPlan r k cur rounds stop nxt ans post ∧
    P = (fun l => Sched.Loaded r k l sp tf ret cur old nxt ans post)

def idle_poll_head : Rule := fun r k P =>
  ∃ (sp ret : Word) (cur : Option (Fin 16)) (rounds stop : Nat) (nxt : Fin 16)
      (ans : Option Word) (post : Nat → Nat → Prop),
    Sched.Hardware r ∧ Sched.Here r k (Sched.rootOf cur) 0x201f00 ∧ R r k 4 = sp ∧
    Sched.Room sp 264 ∧ Contains (M r k) sp ret ∧ ret.toNat < 2^32 ∧
    Sched.Roots r k cur ∧
    Sched.IdleHeadPlan r k cur rounds stop nxt ans post ∧
    P = (fun l => Sched.Picked r k l (Sched.rootOf cur) sp ret nxt ans post)

end Input

inductive KernelTransition (r : KernelRun) (k : Nat) : KernelEntry → (Nat → Prop) → Prop where
  | sys_read_pipe {P : Nat → Prop} : Input.sys_read_pipe r k P →
      KernelTransition r k (.syscall 0) P
  | sys_read_file {P : Nat → Prop} : Input.sys_read_file r k P →
      KernelTransition r k (.syscall 0) P
  | sys_write_pipe {P : Nat → Prop} : Input.sys_write_pipe r k P →
      KernelTransition r k (.syscall 1) P
  | sys_write_file {P : Nat → Prop} : Input.sys_write_file r k P →
      KernelTransition r k (.syscall 1) P
  | sys_read_pipe_hybrid {P : Nat → Prop} : Input.sys_read_pipe_hybrid r k P →
      KernelTransition r k (.syscall 0) P
  | sys_read_file_hybrid {P : Nat → Prop} : Input.sys_read_file_hybrid r k P →
      KernelTransition r k (.syscall 0) P
  | sys_write_pipe_hybrid {P : Nat → Prop} : Input.sys_write_pipe_hybrid r k P →
      KernelTransition r k (.syscall 1) P
  | sys_write_file_hybrid {P : Nat → Prop} : Input.sys_write_file_hybrid r k P →
      KernelTransition r k (.syscall 1) P
  | sys_readv {P : Nat → Prop} : Input.sys_readv r k P →
      KernelTransition r k (.syscall 2) P
  | sysReadv_einval {P : Nat → Prop} : Input.sysReadv_einval r k P →
      KernelTransition r k (.syscall 2) P
  | sysReadv_efault {P : Nat → Prop} : Input.sysReadv_efault r k P →
      KernelTransition r k (.syscall 2) P
  | sysReadv_zero {P : Nat → Prop} : Input.sysReadv_zero r k P →
      KernelTransition r k (.syscall 2) P
  | sys_writev {P : Nat → Prop} : Input.sys_writev r k P →
      KernelTransition r k (.syscall 3) P
  | sysWritev_einval {P : Nat → Prop} : Input.sysWritev_einval r k P →
      KernelTransition r k (.syscall 3) P
  | sysWritev_efault {P : Nat → Prop} : Input.sysWritev_efault r k P →
      KernelTransition r k (.syscall 3) P
  | sysWritev_zero {P : Nat → Prop} : Input.sysWritev_zero r k P →
      KernelTransition r k (.syscall 3) P
  | sys_open {P : Nat → Prop} : Input.sys_open r k P →
      KernelTransition r k (.syscall 4) P
  | sys_close {P : Nat → Prop} : Input.sys_close r k P →
      KernelTransition r k (.syscall 5) P
  | sys_close_ebadf {P : Nat → Prop} : Input.sys_close_ebadf r k P →
      KernelTransition r k (.syscall 5) P
  | sys_lseek {P : Nat → Prop} : Input.sys_lseek r k P →
      KernelTransition r k (.syscall 6) P
  | sys_fstat {P : Nat → Prop} : Input.sys_fstat r k P →
      KernelTransition r k (.syscall 7) P
  | sys_stat {P : Nat → Prop} : Input.sys_stat r k P →
      KernelTransition r k (.syscall 8) P
  | sys_lstat {P : Nat → Prop} : Input.sys_lstat r k P →
      KernelTransition r k (.syscall 9) P
  | sys_chmod {P : Nat → Prop} : Input.sys_chmod r k P →
      KernelTransition r k (.syscall 10) P
  | sys_getdents64 {P : Nat → Prop} : Input.sys_getdents64 r k P →
      KernelTransition r k (.syscall 11) P
  | sys_mkdir {P : Nat → Prop} : Input.sys_mkdir r k P →
      KernelTransition r k (.syscall 12) P
  | sys_rmdir {P : Nat → Prop} : Input.sys_rmdir r k P →
      KernelTransition r k (.syscall 13) P
  | sys_unlink {P : Nat → Prop} : Input.sys_unlink r k P →
      KernelTransition r k (.syscall 14) P
  | sys_rename {P : Nat → Prop} : Input.sys_rename r k P →
      KernelTransition r k (.syscall 15) P
  | sys_chdir {P : Nat → Prop} : Input.sys_chdir r k P →
      KernelTransition r k (.syscall 16) P
  | sys_getcwd {P : Nat → Prop} : Input.sys_getcwd r k P →
      KernelTransition r k (.syscall 17) P
  | sys_brk {P : Nat → Prop} : Input.sys_brk r k P →
      KernelTransition r k (.syscall 18) P
  | sys_mmap {P : Nat → Prop} : Input.sys_mmap r k P →
      KernelTransition r k (.syscall 19) P
  | sys_munmap {P : Nat → Prop} : Input.sys_munmap r k P →
      KernelTransition r k (.syscall 20) P
  | sys_arch_prctl {P : Nat → Prop} : Input.sys_arch_prctl r k P →
      KernelTransition r k (.syscall 21) P
  | sys_fork {P : Nat → Prop} : Input.sys_fork r k P →
      KernelTransition r k (.syscall 22) P
  | dispatchForkDeny {P : Nat → Prop} : Input.dispatchForkDeny r k P →
      KernelTransition r k (.syscall 22) P
  | sys_execve {P : Nat → Prop} : Input.sys_execve r k P →
      KernelTransition r k (.syscall 23) P
  | sys_execve_memory {P : Nat → Prop} : Input.sys_execve_memory r k P →
      KernelTransition r k (.syscall 23) P
  | sys_wait4 {P : Nat → Prop} : Input.sys_wait4 r k P →
      KernelTransition r k (.syscall 24) P
  | sys_exit_group {P : Nat → Prop} : Input.sys_exit_group r k P →
      KernelTransition r k (.syscall 25) P
  | sys_kill {P : Nat → Prop} : Input.sys_kill r k P →
      KernelTransition r k (.syscall 26) P
  | sys_pipe2 {P : Nat → Prop} : Input.sys_pipe2 r k P →
      KernelTransition r k (.syscall 27) P
  | sys_dup2 {P : Nat → Prop} : Input.sys_dup2 r k P →
      KernelTransition r k (.syscall 28) P
  | sys_dup2_same {P : Nat → Prop} : Input.sys_dup2_same r k P →
      KernelTransition r k (.syscall 28) P
  | sys_dup2_ebadf {P : Nat → Prop} : Input.sys_dup2_ebadf r k P →
      KernelTransition r k (.syscall 28) P
  | sys_fcntl_setfd {P : Nat → Prop} : Input.sys_fcntl_setfd r k P →
      KernelTransition r k (.syscall 29) P
  | sys_fcntl_dupfd {P : Nat → Prop} : Input.sys_fcntl_dupfd r k P →
      KernelTransition r k (.syscall 29) P
  | sys_fcntl_ebadf {P : Nat → Prop} : Input.sys_fcntl_ebadf r k P →
      KernelTransition r k (.syscall 29) P
  | sys_fcntl_einval {P : Nat → Prop} : Input.sys_fcntl_einval r k P →
      KernelTransition r k (.syscall 29) P
  | sys_fcntl {P : Nat → Prop} : Input.sys_fcntl r k P →
      KernelTransition r k (.syscall 29) P
  | sys_fcntl_dupfd_einval {P : Nat → Prop} : Input.sys_fcntl_dupfd_einval r k P →
      KernelTransition r k (.syscall 29) P
  | sys_fcntl_dupfd_emfile {P : Nat → Prop} : Input.sys_fcntl_dupfd_emfile r k P →
      KernelTransition r k (.syscall 29) P
  | sysPoll_einval {P : Nat → Prop} : Input.sysPoll_einval r k P →
      KernelTransition r k (.syscall 30) P
  | sysPoll_efault {P : Nat → Prop} : Input.sysPoll_efault r k P →
      KernelTransition r k (.syscall 30) P
  | sys_poll {P : Nat → Prop} : Input.sys_poll r k P →
      KernelTransition r k (.syscall 30) P
  | sys_poll_net {P : Nat → Prop} : Input.sys_poll_net r k P →
      KernelTransition r k (.syscall 30) P
  | sys_getpid {P : Nat → Prop} : Input.sys_getpid r k P →
      KernelTransition r k (.syscall 31) P
  | sys_clock_gettime {P : Nat → Prop} : Input.sys_clock_gettime r k P →
      KernelTransition r k (.syscall 32) P
  | sys_getrandom {P : Nat → Prop} : Input.sys_getrandom r k P →
      KernelTransition r k (.syscall 33) P
  | sys_net_tx {P : Nat → Prop} : Input.sys_net_tx r k P →
      KernelTransition r k (.syscall 34) P
  | sys_net_rx {P : Nat → Prop} : Input.sys_net_rx r k P →
      KernelTransition r k (.syscall 35) P
  | proc_exit {P : Nat → Prop} : Input.proc_exit r k P →
      KernelTransition r k .proc_exit P
  | fault_dispatch {P : Nat → Prop} : Input.fault_dispatch r k P →
      KernelTransition r k .fault_dispatch P
  | dispatchNetDeny {nr : Word} {P : Nat → Prop} : Input.dispatchNetDeny nr r k P →
      KernelTransition r k (.syscall nr.toNat) P
  | dispatchApiToken {P : Nat → Prop} : Input.dispatchApiToken r k P →
      KernelTransition r k (.syscall 36) P
  | dispatchFsDeny {nr : Word} {P : Nat → Prop} : Input.dispatchFsDeny nr r k P →
      KernelTransition r k (.syscall nr.toNat) P
  | dispatchEnosys {nr : Word} {P : Nat → Prop} : Input.dispatchEnosys nr r k P →
      KernelTransition r k (.syscall nr.toNat) P
  | syscall_entry {P : Nat → Prop} : Input.syscall_entry r k P →
      KernelTransition r k .syscall_entry P
  | trap_exit {P : Nat → Prop} : Input.trap_exit r k P →
      KernelTransition r k .trap_exit P
  | isr_db_ist1 {P : Nat → Prop} : Input.isr_db_ist1 r k P →
      KernelTransition r k .isr_db_ist1 P
  | trap_bad_resume {P : Nat → Prop} : Input.trap_bad_resume r k P →
      KernelTransition r k .trap_bad_resume P
  | badResumeToRing3 {P : Nat → Prop} : Input.badResumeToRing3 r k P →
      KernelTransition r k .trap_bad_resume P
  | isr_fault_common {P : Nat → Prop} : Input.isr_fault_common r k P →
      KernelTransition r k .isr_fault_common P
  | debugToRing3 {P : Nat → Prop} : Input.debugToRing3 r k P →
      KernelTransition r k .isr_db_ist1 P
  | schedule_and_load {P : Nat → Prop} : Input.schedule_and_load r k P →
      KernelTransition r k .schedule_and_load P
  | idle_poll_head {P : Nat → Prop} : Input.idle_poll_head r k P →
      KernelTransition r k .idle_poll_head P

variable {P : Nat → Prop}

def syscallInputs (nr : Nat) (r : KernelRun) (k : Nat) (P : Nat → Prop) : Prop :=
  match nr with
  | 0 => Input.sys_read_pipe r k P ∨
      Input.sys_read_file r k P ∨
      Input.sys_read_pipe_hybrid r k P ∨
      Input.sys_read_file_hybrid r k P
  | 1 => Input.sys_write_pipe r k P ∨
      Input.sys_write_file r k P ∨
      Input.sys_write_pipe_hybrid r k P ∨
      Input.sys_write_file_hybrid r k P
  | 2 => Input.sys_readv r k P ∨
      Input.sysReadv_einval r k P ∨
      Input.sysReadv_efault r k P ∨
      Input.sysReadv_zero r k P
  | 3 => Input.sys_writev r k P ∨
      Input.sysWritev_einval r k P ∨
      Input.sysWritev_efault r k P ∨
      Input.sysWritev_zero r k P
  | 4 => Input.sys_open r k P ∨ Input.dispatchFsDeny 4 r k P
  | 5 => Input.sys_close r k P ∨
      Input.sys_close_ebadf r k P
  | 6 => Input.sys_lseek r k P
  | 7 => Input.sys_fstat r k P
  | 8 => Input.sys_stat r k P ∨ Input.dispatchFsDeny 8 r k P
  | 9 => Input.sys_lstat r k P ∨ Input.dispatchFsDeny 9 r k P
  | 10 => Input.sys_chmod r k P ∨ Input.dispatchFsDeny 10 r k P
  | 11 => Input.sys_getdents64 r k P ∨ Input.dispatchFsDeny 11 r k P
  | 12 => Input.sys_mkdir r k P ∨ Input.dispatchFsDeny 12 r k P
  | 13 => Input.sys_rmdir r k P ∨ Input.dispatchFsDeny 13 r k P
  | 14 => Input.sys_unlink r k P ∨ Input.dispatchFsDeny 14 r k P
  | 15 => Input.sys_rename r k P ∨ Input.dispatchFsDeny 15 r k P
  | 16 => Input.sys_chdir r k P ∨ Input.dispatchFsDeny 16 r k P
  | 17 => Input.sys_getcwd r k P ∨ Input.dispatchFsDeny 17 r k P
  | 18 => Input.sys_brk r k P
  | 19 => Input.sys_mmap r k P
  | 20 => Input.sys_munmap r k P
  | 21 => Input.sys_arch_prctl r k P
  | 22 => Input.sys_fork r k P ∨
      Input.dispatchForkDeny r k P
  | 23 => Input.sys_execve r k P ∨ Input.sys_execve_memory r k P ∨ Input.dispatchFsDeny 23 r k P
  | 24 => Input.sys_wait4 r k P
  | 25 => Input.sys_exit_group r k P
  | 26 => Input.sys_kill r k P
  | 27 => Input.sys_pipe2 r k P
  | 28 => Input.sys_dup2 r k P ∨
      Input.sys_dup2_same r k P ∨
      Input.sys_dup2_ebadf r k P
  | 29 => Input.sys_fcntl_setfd r k P ∨
      Input.sys_fcntl_dupfd r k P ∨
      Input.sys_fcntl_ebadf r k P ∨
      Input.sys_fcntl_einval r k P ∨
      Input.sys_fcntl r k P ∨
      Input.sys_fcntl_dupfd_einval r k P ∨
      Input.sys_fcntl_dupfd_emfile r k P
  | 30 => Input.sysPoll_einval r k P ∨
      Input.sysPoll_efault r k P ∨
      Input.sys_poll r k P ∨ Input.sys_poll_net r k P
  | 31 => Input.sys_getpid r k P
  | 32 => Input.sys_clock_gettime r k P
  | 33 => Input.sys_getrandom r k P
  | 34 => Input.sys_net_tx r k P ∨ Input.dispatchNetDeny 34 r k P
  | 35 => Input.sys_net_rx r k P ∨ Input.dispatchNetDeny 35 r k P
  | 36 => Input.dispatchApiToken r k P ∨ Input.dispatchNetDeny 36 r k P
  | _ => False

theorem syscallNr_covered : ∀ nr : Fin 37, ∀ {r : KernelRun} {k : Nat} {P : Nat → Prop},
    syscallInputs nr.val r k P → KernelTransition r k (.syscall nr.val) P := by
  rintro ⟨n,hn⟩ r k P input
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨
      n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨
      n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases input with a|a|a|a
    · exact .sys_read_pipe a
    · exact .sys_read_file a
    · exact .sys_read_pipe_hybrid a
    · exact .sys_read_file_hybrid a
  · rcases input with a|a|a|a
    · exact .sys_write_pipe a
    · exact .sys_write_file a
    · exact .sys_write_pipe_hybrid a
    · exact .sys_write_file_hybrid a
  · rcases input with a|a|a|a
    · exact .sys_readv a
    · exact .sysReadv_einval a
    · exact .sysReadv_efault a
    · exact .sysReadv_zero a
  · rcases input with a|a|a|a
    · exact .sys_writev a
    · exact .sysWritev_einval a
    · exact .sysWritev_efault a
    · exact .sysWritev_zero a
  · rcases input with a|a
    · exact .sys_open a
    · exact .dispatchFsDeny (nr := 4) a
  · rcases input with a|a
    · exact .sys_close a
    · exact .sys_close_ebadf a
  · exact .sys_lseek input
  · exact .sys_fstat input
  · rcases input with a|a
    · exact .sys_stat a
    · exact .dispatchFsDeny (nr := 8) a
  · rcases input with a|a
    · exact .sys_lstat a
    · exact .dispatchFsDeny (nr := 9) a
  · rcases input with a|a
    · exact .sys_chmod a
    · exact .dispatchFsDeny (nr := 10) a
  · rcases input with a|a
    · exact .sys_getdents64 a
    · exact .dispatchFsDeny (nr := 11) a
  · rcases input with a|a
    · exact .sys_mkdir a
    · exact .dispatchFsDeny (nr := 12) a
  · rcases input with a|a
    · exact .sys_rmdir a
    · exact .dispatchFsDeny (nr := 13) a
  · rcases input with a|a
    · exact .sys_unlink a
    · exact .dispatchFsDeny (nr := 14) a
  · rcases input with a|a
    · exact .sys_rename a
    · exact .dispatchFsDeny (nr := 15) a
  · rcases input with a|a
    · exact .sys_chdir a
    · exact .dispatchFsDeny (nr := 16) a
  · rcases input with a|a
    · exact .sys_getcwd a
    · exact .dispatchFsDeny (nr := 17) a
  · exact .sys_brk input
  · exact .sys_mmap input
  · exact .sys_munmap input
  · exact .sys_arch_prctl input
  · rcases input with a|a
    · exact .sys_fork a
    · exact .dispatchForkDeny a
  · rcases input with a|a|a
    · exact .sys_execve a
    · exact .sys_execve_memory a
    · exact .dispatchFsDeny (nr := 23) a
  · exact .sys_wait4 input
  · exact .sys_exit_group input
  · exact .sys_kill input
  · exact .sys_pipe2 input
  · rcases input with a|a|a
    · exact .sys_dup2 a
    · exact .sys_dup2_same a
    · exact .sys_dup2_ebadf a
  · rcases input with a|a|a|a|a|a|a
    · exact .sys_fcntl_setfd a
    · exact .sys_fcntl_dupfd a
    · exact .sys_fcntl_ebadf a
    · exact .sys_fcntl_einval a
    · exact .sys_fcntl a
    · exact .sys_fcntl_dupfd_einval a
    · exact .sys_fcntl_dupfd_emfile a
  · rcases input with a|a|a|a
    · exact .sysPoll_einval a
    · exact .sysPoll_efault a
    · exact .sys_poll a
    · exact .sys_poll_net a
  · exact .sys_getpid input
  · exact .sys_clock_gettime input
  · exact .sys_getrandom input
  · rcases input with a|a
    · exact .sys_net_tx a
    · exact .dispatchNetDeny (nr := 34) a
  · rcases input with a|a
    · exact .sys_net_rx a
    · exact .dispatchNetDeny (nr := 35) a
  · rcases input with a|a
    · exact .dispatchApiToken a
    · exact .dispatchNetDeny (nr := 36) a

theorem syscallWord_covered (nr : Word)
    (input : if nr.toNat < 37 then syscallInputs nr.toNat r k P else Input.dispatchEnosys nr r k P) :
    KernelTransition r k (.syscall nr.toNat) P := by
  by_cases small : nr.toNat < 37
  · rw [ite_eq_left small] at input
    exact syscallNr_covered ⟨nr.toNat,small⟩ input
  rw [ite_eq_right small] at input
  exact .dispatchEnosys input

inductive KernelTrace (r : KernelRun) : Nat → (Nat → Prop) → Prop where
  | done {k : Nat} : KernelTrace r k (fun j => j = k)
  | step {k : Nat} {entry : KernelEntry} {P : Nat → Prop} : KernelTransition r k entry P → KernelTrace r k P
  | gap {k l : Nat} : k ≤ l → SameFds (M r k) (M r l) → SameAuthority (M r k) (M r l) →
      KernelTrace r k (fun j => j = l)
  | thenDo {k : Nat} {P Q : Nat → Prop} : KernelTrace r k P → (∀ j, P j → KernelTrace r j Q) →
      KernelTrace r k Q

end JobChannel.HTTPS.Agent.Release
