import Harness.Proofs.CallbackWiring
import Harness.Proofs.ForkReturn
import Harness.Proofs.SysPipe2
import Harness.Proofs.ProcLifecycle
import Harness.Proofs.SysPoll
import Harness.Proofs.SysRwv

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.Unified

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Low Low.Loop Low.Channel
open Low.Sched (M D R)
open Low.Direct (Flow StackPart Protected)

variable {r : KernelRun} {k l depth : Nat} {root ret sp tf v : Word} {s : Fin 16}

open Low.Dispatch (CleanDispatch DispatchInput ServiceNr NetDenied FsNr)
open Kernel.Spec.PacketFilter (FilterConfig)
open Low.Transfer (InvalidUserSpan)

def MutationResult (r : KernelRun) (k : Nat) (root ret sp : Word) (s : Fin 16)
    (cwd : Bool) (post : Ram → Prop) (l : Nat) :=
  SyscallResult r k l root ret sp (R r l 0) (RamfsMut.MutMask sp s cwd) ∧
    ((R r l 0).msb = true ∨ R r l 0 = 0 ∧ post (M r l))

namespace Confinement

theorem sameOfPreserved {m m' : Ram} (h : PreservedAuthority m m') : SameAuthority m m' := by
  have atOff (t : Fin 16) (n : Nat) (ok : n = 704 ∨ n = 708 ∨ n = 712) :
      memLoad m' (Roles.procAddr t + num n) 32 = memLoad m (Roles.procAddr t + num n) 32 := by
    rw [procPlus]
    exact h t n ok
  exact fun t => ⟨atOff t 704 (.inl rfl),atOff t 708 (.inr (.inl rfl)),atOff t 712 (.inr (.inr rfl))⟩

theorem sameOfSilent (le : k ≤ l) (h : RamfsMut.Silent r k l) :
    SameAuthority (M r k) (M r l) := by
  have all (j : Nat) (lo : k ≤ j) (hi : j ≤ l) : SameAuthority (M r k) (M r j) := by
    induction j with
    | zero =>
      have eq : k = 0 := by omega
      subst k
      exact fun _ => ⟨rfl,rfl,rfl⟩
    | succ j ih =>
      by_cases lt : k ≤ j
      · have f := h.masks j lt hi
        exact (ih lt (by omega)).trans fun t =>
          ⟨f t 704 (.inl rfl),f t 708 (.inr (.inl rfl)),f t 712 (.inr (.inr rfl))⟩
      · have eq : k = j+1 := by omega
        subst k
        exact fun _ => ⟨rfl,rfl,rfl⟩
  exact all l le (Nat.le_refl _)

theorem sameOfNic (h : NicSys.Confinement r k l) : SameAuthority (M r k) (M r l) :=
  fun t => ⟨h.capabilities t 704 (.inl rfl),h.capabilities t 708 (.inr (.inl rfl)),
    h.capabilities t 712 (.inr (.inr rfl))⟩

theorem sameOfPoll {m m' : Ram} (h : PollTables m m') : SameAuthority m m' := by
  intro t
  have off (n : Nat) (le : n ≤ 712) :
      memLoad m' (Roles.procAddr t + num n) 32 = memLoad m (Roles.procAddr t + num n) 32 := by
    have := procOffset t n (by omega)
    have := Dispatch.procAddr_val t
    unfold num
    exact h.field t (by omega) (by omega) (.inl (by omega))
  exact ⟨off 704 (by decide),off 708 (by decide),off 712 (by decide)⟩

theorem sameOfPipe2 {buf : Word} (h : Pipe2Safe r k l root ret buf s) :
    SameAuthority (M r k) (M r l) := by
  rcases h.2.2 with ⟨_,_,res⟩ | ⟨slot,a,b,rd,wr,ok,_⟩
  · exact sameAuthority_stack res.flow
  obtain ⟨mid,placed,copy⟩ := ok.done
  have front : Flow r k mid (FdLifecycleMask (R r k 4) s) := by
    apply placed.flow.allow
    rintro x ((stack|pipe|reader|writer)|fa|fb)
    · exact .inl stack
    · exact .inr (.inr (.inr (.inl (pipeBytes_toAll slot pipe))))
    · exact .inr (.inr (.inl (ofileBytes_toAll rd reader)))
    · exact .inr (.inr (.inl (ofileBytes_toAll wr writer)))
    · exact .inr (.inl (fdSlotBytes_toProcFd s a fa))
    · exact .inr (.inl (fdSlotBytes_toProcFd s b fb))
  refine (sameAuthority_lifecycle front).trans (sameAuthority_of_flow copy ?_)
  intro t x hx
  unfold ProcRange at hx
  exact ok.low x (by omega)

private theorem masked {P : Word → Prop} (fl : Flow r k l P)
    (off : ∀ t x, ProcRange t 704 904 x → ¬ P x) (conf : GlobalConfinement (M r k)) :
    GlobalConfinement (M r l) :=
  ⟨(sameFds_of_flow fl fun t x h => off t x ⟨Nat.le_trans (by omega) h.1,h.2⟩).preserve conf.1,
   (sameAuthority_of_flow fl fun t x h => off t x ⟨h.1,Nat.lt_of_lt_of_le h.2 (by omega)⟩).preserve conf.2⟩

theorem clean {slot : Fin 16} (h : CleanDispatch r k l root ret tf slot v)
    (conf : GlobalConfinement (M r k)) : GlobalConfinement (M r l) := by
  apply masked h.flow _ conf
  intro t x ht hit
  have := Dispatch.tfBase_val slot
  unfold ProcRange at ht
  unfold Dispatch.DispatchMask StackPart Dispatch.ProcWrite at hit
  omega

theorem apiTokenEntry (h : Dispatch.ApiTokenEntry r k l root tf)
    (conf : GlobalConfinement (M r k)) : GlobalConfinement (M r l) := by
  apply masked h.flow _ conf
  intro t x ht hit
  have := Dispatch.tfBase_val 0
  unfold ProcRange at ht
  unfold Dispatch.DispatchMask StackPart Dispatch.ProcWrite at hit
  omega

theorem vector {d : Harness.Pipe} (fl : Flow r k l (IovWrites sp d))
    (conf : GlobalConfinement (M r k)) : GlobalConfinement (M r l) := by
  apply masked fl _ conf
  intro t x ht hit
  unfold ProcRange at ht
  rcases hit with stack|pipe|user
  · have := stack.1
    omega
  · have := (Dispatch.region_disjoint_low pipe).1
    omega
  · omega

theorem mutation {cwd : Bool} {post : Ram → Prop}
    (h : RamfsMut.Mutation r k root ret sp s cwd post) (c : GlobalConfinement (M r k)) :
    ∃ l, MutationResult r k root ret sp s cwd post l ∧ GlobalConfinement (M r l) := by
  obtain ⟨l,res,safe,value⟩ := h
  exact ⟨l,⟨res,value⟩,safe.confined c.1,(sameOfSilent res.flow.order safe.toSilent).preserve c.2⟩

end Confinement

inductive Operation (r : KernelRun) (k : Nat) : (Nat → Prop) → Prop where
  | sys_fork {root ret sp : Word} {slot : Fin 16} (h : Reached r k root 0x2013f0)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 25) (low : ret.toNat < 2^32)
    (di : R r k 7 = Roles.procAddr slot) (facts : ForkFacts r k root slot) :
      Operation r k (fun l => ∃ v, SyscallResult r k l root ret sp v (ForkWrites (M r k) sp slot) ∧
        ForkOutcome (M r k) (M r l) slot v)
  | sys_execve {root ret sp : Word} {slot : Fin 16} {depth : Nat} (h : Reached r k root 0x201980)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (room : Space (M r k) sp (depth+20)) (low : ret.toNat < 2^32)
    (di : R r k 7 = Roles.procAddr slot) (facts : ExecFacts (M r k) slot)
    (cb : ExecAccess r root depth) :
      Operation r k (fun l => ∃ v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
        ExecOutcome (M r k) (M r l) slot v)
  | proc_exit {root ret sp : Word} {slot : Fin 16} (hw : Sched.Hardware r) (h : Reached r k root 0x200f70)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 15)
    (low : ret.toNat < 2^32) (di : R r k 7 = Roles.procAddr slot) (e : ExitReady r k root slot) :
      Operation r k (fun l => ProcExited r k l root ret sp slot)
  | sys_exit_group {root ret sp : Word} {slot : Fin 16} (hw : Sched.Hardware r) (h : Reached r k root 0x201d60)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 17)
    (low : ret.toNat < 2^32) (di : R r k 7 = Roles.procAddr slot) (e : ExitReady r k root slot) :
      Operation r k (fun l => GroupExited r k l root ret sp slot)
  | sys_kill {root ret sp : Word} {slot : Fin 16} (hw : Sched.Hardware r) (h : Reached r k root 0x201d80)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 23)
    (low : ret.toNat < 2^32) (di : R r k 7 = Roles.procAddr slot) (e : ∀ s, ExitReady r k root s) :
      Operation r k (fun l => ∃ rt target, Killed r k l root ret sp slot rt target)
  | sys_wait4 {root ret sp : Word} {slot : Fin 16} (h : Reached r k root 0x201c50)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 23)
    (low : ret.toNat < 2^32) (di : R r k 7 = Roles.procAddr slot) (live : LiveTables (M r k))
    (mem : R r k 2 ≠ 0 → WaitMemory r k root slot (R r k 2)) :
      Operation r k (fun l => Waited r k l root ret sp slot)
  | fault_dispatch {root ret sp : Word} {slot : Fin 16} {tf : Word} (hw : Sched.Hardware r)
    (h : Reached r k root 0x200d00) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (room : Space (M r k) sp 19) (di : R r k 7 = tf) (vec : Cell (M r k) (tf+120))
    (above : sp.toNat ≤ (tf+120).toNat)
    (cur : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val) (e : ExitReady r k root slot) :
      Operation r k (fun l => FaultDispatched r k l root sp tf slot)
  | sys_close {root ret sp : Word} {depth : Nat} (hdepth : 5 ≤ depth)
    (h : Reached r k root 0x202ac0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hspace : Space (M r k) sp (depth + 2)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (M r k)) {slot : Fin 16} {fd : Fin 32} {idx : Fin 128}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hfd : R r k 6 = num fd.val)
    (hof : fdOfile (M r k) slot fd = idx.val + 1)
    (hpv : PipeIdxValid (M r k))
    (links : ValidRamfsLinks r root) :
      Operation r k (fun l => SyscallResult r k l root ret sp 0 (FdLifecycleMask sp slot))
  | sys_close_ebadf {root ret sp : Word} (h : Reached r k root 0x202ac0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (M r k)) {slot : Fin 16}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hbad : 31 < (R r k 6).toNat ∨
      ∃ fd : Fin 32, R r k 6 = num fd.val ∧
        (fdOfile (M r k) slot fd = 0 ∨ 128 < fdOfile (M r k) slot fd)) :
      Operation r k (fun l => SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False))
  | fd_close_all {root ret sp : Word} {depth : Nat} (hdepth : 5 ≤ depth)
    (h : Reached r k root 0x2022c0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hspace : Space (M r k) sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (M r k)) {slot : Fin 16}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (M r k) slot)
    (hpv : PipeIdxValid (M r k))
    (links : ValidRamfsLinks r root) :
      Operation r k (fun l => OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
        (∀ j : Fin 32, fdOfile (M r l) slot j = 0))
  | fd_close_on_exec {root ret sp : Word} {depth : Nat} (hdepth : 5 ≤ depth)
    (h : Reached r k root 0x202310)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hspace : Space (M r k) sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (M r k)) {slot : Fin 16}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (M r k) slot)
    (hpv : PipeIdxValid (M r k))
    (links : ValidRamfsLinks r root) :
      Operation r k (fun l => OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
        (∀ j : Fin 32, ∀ d : Harness.Pipe, ∀ wr : Bool,
          fdOfile (M r l) slot j ≠ (Pipes.object d wr).val + 1))
  | sys_dup2 {root ret sp : Word} {depth : Nat} (hdepth : 5 ≤ depth)
    (h : Reached r k root 0x202df0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hspace : Space (M r k) sp (depth + 6)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (M r k)) {slot : Fin 16} {oldfd newfd : Fin 32} {oldIdx : Fin 128}
    (hne : oldfd ≠ newfd)
    (hproc : R r k 7 = Roles.procAddr slot)
    (hold : R r k 6 = num oldfd.val)
    (hnew : R r k 2 = num newfd.val)
    (hof : fdOfile (M r k) slot oldfd = oldIdx.val + 1)
    (hvalid : FdValidTable (M r k) slot)
    (hopen : ofileRefs (M r k) oldIdx ≠ 0#32 ∨
      (ofileKind (M r k) oldIdx ≠ 3#32 ∧ ofileKind (M r k) oldIdx ≠ 4#32))
    (hpv : PipeIdxValid (M r k))
    (links : ValidRamfsLinks r root) :
      Operation r k (fun l => SyscallResult r k l root ret sp (num newfd.val) (FdLifecycleMask sp slot) ∧
        (fdFlags (M r l) slot newfd &&& 2#8) =
          (fdFlags (M r k) slot oldfd &&& 2#8))
  | sys_dup2_same {root ret sp : Word} (h : Reached r k root 0x202df0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (M r k)) {slot : Fin 16} {fd : Fin 32}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hold : R r k 6 = num fd.val)
    (hnew : R r k 2 = num fd.val)
    (hof : 1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128) :
      Operation r k (fun l => SyscallResult r k l root ret sp (num fd.val) (fun _ => False))
  | sys_dup2_ebadf {root ret sp : Word} (h : Reached r k root 0x202df0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (M r k)) {slot : Fin 16}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hbad : 31 < (R r k 6).toNat ∨
      ∃ oldfd : Fin 32, R r k 6 = num oldfd.val ∧
        ((fdOfile (M r k) slot oldfd = 0 ∨ 128 < fdOfile (M r k) slot oldfd) ∨
         31 < (R r k 2).toNat)) :
      Operation r k (fun l => SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False))
  | sys_fcntl_setfd {root ret sp : Word} (h : Reached r k root 0x202ec0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (M r k)) {slot : Fin 16} {fd : Fin 32}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hfd : R r k 6 = num fd.val)
    (hcmd : R r k 2 = 2)
    (hof : 1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128) :
      Operation r k (fun l => SyscallResult r k l root ret sp 0 (FdSlotBytes slot fd) ∧
        (fdFlags (M r l) slot fd &&& 2#8) =
        (fdFlags (M r k) slot fd &&& 2#8))
  | sys_fcntl_dupfd {root ret sp : Word} (h : Reached r k root 0x202ec0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hspace : Space (M r k) sp 7) (hlow : ret.toNat < 2^32)
    (live : LiveTables (M r k))
    {slot : Fin 16} {fd minfd : Fin 32} {oldIdx : Fin 128}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hfd : R r k 6 = num fd.val)
    (hof : fdOfile (M r k) slot fd = oldIdx.val + 1)
    (hcmd : R r k 2 = 0 ∨ R r k 2 = 0x406)
    (hmin : R r k 1 = num minfd.val)
    (hfree : ∃ dst : Fin 32, minfd.val ≤ dst.val ∧ fdOfile (M r k) slot dst = 0) :
      Operation r k (fun l => ∃ dst : Fin 32, SyscallResult r k l root ret sp (num dst.val)
          (fun x => StackPart sp x ∨ FdSlotBytes slot dst x ∨ OfileBytes oldIdx x))
  | sys_fcntl_ebadf {root ret sp : Word} (h : Reached r k root 0x202ec0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (M r k)) {slot : Fin 16}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hbad : 31 < (R r k 6).toNat ∨
      ∃ fd : Fin 32, R r k 6 = num fd.val ∧
        (fdOfile (M r k) slot fd = 0 ∨ 128 < fdOfile (M r k) slot fd)) :
      Operation r k (fun l => SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False))
  | sys_fcntl_einval {root ret sp : Word} (h : Reached r k root 0x202ec0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (M r k)) {slot : Fin 16} {fd : Fin 32}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hfd : R r k 6 = num fd.val)
    (hof : 1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128)
    (hcmd : R r k 2 ≠ 0 ∧ R r k 2 ≠ 1 ∧ R r k 2 ≠ 2 ∧ R r k 2 ≠ 0x406) :
      Operation r k (fun l => SyscallResult r k l root ret sp 0xffffffffffffffea (fun _ => False))
  | sys_fcntl_getfd {root ret sp : Word} (h : Reached r k root 0x202ec0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (M r k)) {slot : Fin 16} {fd : Fin 32}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hfd : R r k 6 = num fd.val)
    (hcmd : R r k 2 = 1)
    (hof : 1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128) :
      Operation r k (fun l => SyscallResult r k l root ret sp
        (if (fdFlags (M r k) slot fd &&& 3#8) ≠ 0#8 then 1 else 0) (fun _ => False))
  | sys_fcntl_dupfd_einval {root ret sp : Word} (h : Reached r k root 0x202ec0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (M r k)) {slot : Fin 16} {fd : Fin 32}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hfd : R r k 6 = num fd.val)
    (hof : 1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128)
    (hcmd : R r k 2 = 0 ∨ R r k 2 = 0x406)
    (hgt : 31 < (R r k 1).toNat) :
      Operation r k (fun l => SyscallResult r k l root ret sp 0xffffffffffffffea (fun _ => False))
  | sys_fcntl_dupfd_emfile {root ret sp : Word} (h : Reached r k root 0x202ec0)
    (hsp : R r k 4 = sp) (hret : Contains (M r k) sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (M r k))
    {slot : Fin 16} {fd minfd : Fin 32}
    (hproc : R r k 7 = Roles.procAddr slot)
    (hfd : R r k 6 = num fd.val)
    (hof : 1 ≤ fdOfile (M r k) slot fd ∧ fdOfile (M r k) slot fd ≤ 128)
    (hcmd : R r k 2 = 0 ∨ R r k 2 = 0x406)
    (hmin : R r k 1 = num minfd.val)
    (hfull : ∀ j : Fin 32, minfd.val ≤ j.val → fdOfile (M r k) slot j ≠ 0) :
      Operation r k (fun l => SyscallResult r k l root ret sp 0xffffffffffffffe8 (fun _ => False))
  | dispatchNetDeny {root ret tf nr : Word} {slot : Fin 16} (e : DispatchInput r k root ret tf slot nr)
    (hn : ServiceNr nr) (no : NetDenied (M r k) (Roles.procAddr slot)) :
      Operation r k (fun l => CleanDispatch r k l root ret tf slot 0xffffffffffffffff)
  | dispatchApiToken {root ret tf : Word} (e : DispatchInput r k root ret tf 0 36)
    (ok : Dispatch.NetAllowed (M r k) (Roles.procAddr 0)) :
      Operation r k (fun l => l = k+170 ∧ Dispatch.ApiTokenEntry r k l root tf)
  | dispatchFsDeny {root ret tf nr : Word} {slot : Fin 16} (e : DispatchInput r k root ret tf slot nr)
    (hn : FsNr nr) (no : D r k (Roles.procAddr slot + 0x2c4) 32 = 0) :
      Operation r k (fun l => CleanDispatch r k l root ret tf slot 0xfffffffffffffff3)
  | dispatchForkDeny {root ret tf : Word} {slot : Fin 16} (e : DispatchInput r k root ret tf slot 22)
    (no : D r k (Roles.procAddr slot + 0x2c8) 32 = 0) :
      Operation r k (fun l => CleanDispatch r k l root ret tf slot 0xffffffffffffffff)
  | dispatchEnosys {root ret tf nr : Word} {slot : Fin 16} (e : DispatchInput r k root ret tf slot nr)
    (bad : 37 ≤ nr.toNat) :
      Operation r k (fun l => CleanDispatch r k l root ret tf slot 0xffffffffffffffda)
  | dispatchGetpid {root ret tf : Word} {slot : Fin 16} (e : DispatchInput r k root ret tf slot 31) :
      Operation r k (fun l => CleanDispatch r k l root ret tf slot ((D r k (Roles.procAddr slot + 0x2b4) 32).setWidth 64))
  | sys_pipe2 {root ret buf : Word} {who : Fin 16} (start : Entering r k root 0x202cc0 ret 6)
    (proc : R r k 7 = Roles.procAddr who) (ptr : R r k 6 = buf)
    (area : StackCopy.LocalBuffer (M r k) (pipeArray r k) 16)
    (room : Space (M r k) (pipeSp r k) 12)
    (tables : LiveTables (M r k)) (reserved : BootReserved (M r k))
    (memory : InvalidUserSpan (M r k) who buf 8 true ∨
      ∃ live, Transfer.CopyContext r k root who live buf 8) :
      Operation r k (fun l => Pipe2Safe r k l root ret buf who)
  | sys_rwv {root ret buf : Word} {d : Harness.Pipe} {wr : Bool} {n : Nat}
    {live : Startup.Window.Present} (a : Entering r k root (iovEntry wr) ret 7)
    (di : R r k 7 = Pipes.process d wr)
    (si : R r k 6 = num (Pipes.fd d wr).val) (dx : R r k 2 = buf)
    (cnt : R r k 1 = num n) (pos : 0 < n) (cap : n ≤ 16)
    (room : Space (M r k) (iovSp r k) (12+pushes wr+1))
    (ctx : Transfer.CopyContext r k root (Pipes.actor d wr) live buf (n*16))
    (area : StackCopy.LocalBuffer (M r k) (iovSp r k) (n*16))
    (wire : Mapped (M r k) d wr) (win : Pipes.Window r k 0 d)
    (access : IovAccess r k root d wr buf n) :
      Operation r k (fun l => ∃ u v log, l = k+u ∧ SyscallResult r k (k+u) root ret (R r k 4) v (IovWrites (R r k 4) d) ∧
        IovRun r k root d wr 0 (iovItems r k (Pipes.actor d wr) buf 0 n) 0 u v log ∧
        IovExact r k 0 u log ∧ log.length ≤ n)
  | sysReadv_einval {root ret : Word} (a : Entering r k root 0x2028c0 ret 7)
    (many : 16 < (R r k 1).toNat) :
      Operation r k (fun l => SyscallResult r k l root ret (R r k 4) 0xffffffffffffffea (StackPart (R r k 4)))
  | sysReadv_efault {root ret buf : Word} {who : Fin 16} {n : Nat} (a : Entering r k root 0x2028c0 ret 7)
    (di : R r k 7 = Roles.procAddr who) (dx : R r k 2 = buf)
    (cnt : R r k 1 = num n) (pos : 0 < n) (cap : n ≤ 16)
    (room : Space (M r k) (iovSp r k) 12)
    (bad : InvalidUserSpan (M r k) who buf (n*16) false) :
      Operation r k (fun l => SyscallResult r k l root ret (R r k 4) 0xfffffffffffffff2 (StackPart (R r k 4)))
  | sysReadv_zero {root ret : Word} {who : Fin 16} (a : Entering r k root 0x2028c0 ret 7)
    (di : R r k 7 = Roles.procAddr who) (cnt : R r k 1 = 0)
    (room : Space (M r k) (iovSp r k) 12) :
      Operation r k (fun l => SyscallResult r k l root ret (R r k 4) 0 (StackPart (R r k 4)))
  | sysWritev_einval {root ret : Word} (a : Entering r k root 0x2029c0 ret 7)
    (many : 16 < (R r k 1).toNat) :
      Operation r k (fun l => SyscallResult r k l root ret (R r k 4) 0xffffffffffffffea (StackPart (R r k 4)))
  | sysWritev_efault {root ret buf : Word} {who : Fin 16} {n : Nat} (a : Entering r k root 0x2029c0 ret 7)
    (di : R r k 7 = Roles.procAddr who) (dx : R r k 2 = buf)
    (cnt : R r k 1 = num n) (pos : 0 < n) (cap : n ≤ 16)
    (room : Space (M r k) (iovSp r k) 12)
    (bad : InvalidUserSpan (M r k) who buf (n*16) false) :
      Operation r k (fun l => SyscallResult r k l root ret (R r k 4) 0xfffffffffffffff2 (StackPart (R r k 4)))
  | sysWritev_zero {root ret : Word} {who : Fin 16} (a : Entering r k root 0x2029c0 ret 7)
    (di : R r k 7 = Roles.procAddr who) (cnt : R r k 1 = 0)
    (room : Space (M r k) (iovSp r k) 12) :
      Operation r k (fun l => SyscallResult r k l root ret (R r k 4) 0 (StackPart (R r k 4)))
  | sysPoll_einval {root ret : Word} (a : Entering r k root 0x208680 ret 1)
    (many : 32 < (R r k 2).toNat) :
      Operation r k (fun l => SyscallResult r k l root ret (R r k 4) 0xffffffffffffffea (StackPart (R r k 4)))
  | sysPoll_efault {root ret buf : Word} {who : Fin 16} {n : Nat} (a : Entering r k root 0x208680 ret 6)
    (di : R r k 7 = Roles.procAddr who) (si : R r k 6 = buf)
    (cnt : R r k 2 = num n) (pos : 0 < n) (cap : n ≤ 32)
    (room : Space (M r k) (pollSp r k) 12)
    (bad : Transfer.InvalidUserSpan (M r k) who buf (n*8) false) :
      Operation r k (fun l => SyscallResult r k l root ret (R r k 4) 0xfffffffffffffff2 (StackPart (R r k 4)))
  | sys_poll {root ret buf : Word} {who : Fin 16} {n : Nat} (a : Entering r k root 0x208680 ret 6)
    (di : R r k 7 = Roles.procAddr who) (si : R r k 6 = buf)
    (cnt : R r k 2 = num n) (cap : n ≤ 32)
    (room : Space (M r k) (pollSp r k) 12)
    (area : StackCopy.LocalBuffer (M r k) (pollSp r k) 296)
    (live : LiveTables (M r k)) (links : PollLinks (M r k))
    (access : PollAccess r k root who buf n) (clock : ClockReady r k)
    (deny : PollAllowed (M r k) who (Transfer.userAt (Transfer.homeOf who) buf) n) :
      Operation r k (fun l => ∃ start j, PollResult r k l root ret buf who n (clockSample r) start j)
  | poll_fd_net {root : Word} (h : Reached r k root 0x20877c)
    (slot : Cell (M r k) (pollRecord (stage r k)))
    (fd : memLoad (M r k) (pollRecord (stage r k)) 32 = 0x400)
    (deny : R r k 14 ≠ 0x20d210 ∨
      memLoad (M r k) (R r k 14 + 0x2c0) 32 = 0)
    (live : LiveTables (M r k)) :
      Operation r k (fun l => (l = k+10 ∨ l = k+12) ∧ PollDenied r k l root ∧
        ∀ i, k ≤ i → i < l → NoIssue r i)
  | sys_open {root ret sp : Word} (room : RamfsMut.Room (M r k) sp)
    (entry : RamfsMut.Entry r k root 0x203c70 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : R r k 7 = Roles.procAddr slot)
    (cb : RamfsMut.ResolveABI r root) (alloc : RamfsMut.AllocABI r root) (put : PutAccess r root) (ends : RamfsMut.LiveEnds (M r k)) :
      Operation r k (fun l => RamfsMut.OpenResult r k l root ret sp slot)
  | sys_unlink {root ret sp : Word} (room : RamfsMut.Room (M r k) sp)
    (entry : RamfsMut.Entry r k root 0x204960 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : R r k 7 = Roles.procAddr slot)
    (cb : RamfsMut.ResolveABI r root) (bd : RamfsMut.BlockBounds (M r k)) :
      Operation r k (fun l => MutationResult r k root ret sp slot false (RamfsMut.Unlinked (M r k)) l)
  | sys_rmdir {root ret sp : Word} (room : RamfsMut.Room (M r k) sp)
    (entry : RamfsMut.Entry r k root 0x2047c0 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : R r k 7 = Roles.procAddr slot)
    (cb : RamfsMut.ResolveABI r root) (put : PutAccess r root) :
      Operation r k (fun l => MutationResult r k root ret sp slot false (RamfsMut.RmdirPost r k root sp) l)
  | sys_chdir {root ret sp : Word} (room : RamfsMut.Room (M r k) sp)
    (entry : RamfsMut.Entry r k root 0x204d20 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : R r k 7 = Roles.procAddr slot)
    (cb : RamfsMut.ResolveABI r root) (bd : RamfsMut.BlockBounds (M r k))
    (valid : (RamfsMut.cwdVal (M r k) slot).toNat < 256) :
      Operation r k (fun l => MutationResult r k root ret sp slot true (RamfsMut.ChangedDir (M r k) slot) l)
  | sys_rename {root ret sp : Word} (room : RamfsMut.Room (M r k) sp)
    (entry : RamfsMut.Entry r k root 0x204ab0 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : R r k 7 = Roles.procAddr slot)
    (cb : RamfsMut.ResolveABI r root) (put : PutAccess r root) (children : RamfsMut.ChildrenABI r root)
    (parents : RamfsMut.ParentBounds (M r k)) :
      Operation r k (fun l => MutationResult r k root ret sp slot false (RamfsMut.Renamed r k root sp) l)
  | sys_net_tx {root ret sp buf len : Word} {slot : Fin 16} {cfg : FilterConfig}
    (env : NicSys.Runtime r root)
    (h : Reached r k root 0x2094b0) (caller : NicSys.Caller r k sp ret)
    (deep : stackFloor + 0x100 ≤ sp.toNat) (args : NicSys.Args r k (Roles.procAddr slot) buf len)
    (cp : NicSys.CopyDmaCb r root) (filter : FilterAccess r root cfg)
    (budget : BudgetAccess r root) (complete : NicSys.CompleteTxCb r root) :
      Operation r k (fun l => NicSys.Returned r k l root sp ret (R r l 0) (NicSys.All sp) ∧
        NicSys.TxAnswer r k l root sp ret slot buf len cp cfg)
  | sys_net_rx {root ret sp buf len : Word} {slot : Fin 16} {cfg : FilterConfig}
    (env : NicSys.Runtime r root)
    (h : Reached r k root 0x2096d0) (caller : NicSys.Caller r k sp ret)
    (deep : stackFloor + 0x100 ≤ sp.toNat) (args : NicSys.Args r k (Roles.procAddr slot) buf len)
    (cp : NicSys.CopyDmaCb r root) (ingress : IngressAccess r root cfg) :
      Operation r k (fun l => NicSys.Returned r k l root sp ret (R r l 0) (NicSys.All sp) ∧
        NicSys.RxAnswer r k l root sp slot buf len cp cfg)

end JobChannel.HTTPS.Agent.Unified
