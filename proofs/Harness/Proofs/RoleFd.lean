import Harness.Proofs.RoleAuthority

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}

theorem globalConfinement_preserved_sys_dup2 {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202df0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 6)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {oldfd newfd : Fin 32} {oldIdx : Fin 128}
    (hne : oldfd ≠ newfd)
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hold : reg (stage r k) 6 = num oldfd.val)
    (hnew : reg (stage r k) 2 = num newfd.val)
    (hof : fdOfile (r.state k).cpu.external slot oldfd = oldIdx.val + 1)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hopen : ofileRefs (r.state k).cpu.external oldIdx ≠ 0#32 ∨
      (ofileKind (r.state k).cpu.external oldIdx ≠ 3#32 ∧ ofileKind (r.state k).cpu.external oldIdx ≠ 4#32))
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l,
      SyscallResult r k l root ret sp (num newfd.val) (FdLifecycleMask sp slot) ∧
      (fdFlags (r.state l).cpu.external slot newfd &&& 2#8) =
        (fdFlags (r.state k).cpu.external slot oldfd &&& 2#8) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, res, spec, cf⟩ :=
    sys_dup2_preserves_confined hdepth o h hsp hret hspace hlow live hne hproc hold hnew hof hvalid hopen hpv hnonPipe hconf.1
  exact ⟨l, res, spec, cf, (sameAuthority_lifecycle res.flow).preserve hconf.2⟩

theorem globalConfinement_preserved_sys_fcntl_setfd (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hcmd : reg (stage r k) 2 = 2)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    SyscallResult r k (k + 24) root ret sp 0 (FdSlotBytes slot fd) ∧
    (fdFlags (r.state (k + 24)).cpu.external slot fd &&& 2#8) =
      (fdFlags (r.state k).cpu.external slot fd &&& 2#8) ∧
    GlobalConfinement (r.state (k + 24)).cpu.external := by
  obtain ⟨res, bit, cf⟩ := sys_fcntl_setfd_preserves_confined o h hsp hret hlow live hproc hfd hcmd hof hconf.1
  refine ⟨res, bit, cf, ?_⟩
  apply SameAuthority.preserve _ hconf.2
  apply sameAuthority_lifecycle (sp := sp) (slot := slot)
  exact res.flow.allow fun _ hf => .inr (.inl (fdSlotBytes_toProcFd slot fd hf))

theorem globalConfinement_preserved_sys_fcntl_dupfd (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 7) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external)
    {slot : Fin 16} {fd minfd : Fin 32} {oldIdx : Fin 128}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = oldIdx.val + 1)
    (hcmd : reg (stage r k) 2 = 0 ∨ reg (stage r k) 2 = 0x406)
    (hmin : reg (stage r k) 1 = num minfd.val)
    (hfree : ∃ dst : Fin 32, minfd.val ≤ dst.val ∧ fdOfile (r.state k).cpu.external slot dst = 0)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ (l : Nat) (dst : Fin 32),
      SyscallResult r k l root ret sp (num dst.val)
        (fun x => StackPart sp x ∨ FdSlotBytes slot dst x ∨ OfileBytes oldIdx x) ∧
      (fdFlags (r.state l).cpu.external slot dst &&& 2#8) =
        (fdFlags (r.state k).cpu.external slot fd &&& 2#8) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, dst, res, bit, cf⟩ := sys_fcntl_dupfd_preserves_confined o h hsp hret hspace hlow live hproc hfd hof hcmd hmin hfree hconf.1
  refine ⟨l, dst, res, bit, cf, ?_⟩
  apply SameAuthority.preserve _ hconf.2
  apply sameAuthority_lifecycle (sp := sp) (slot := slot)
  apply res.flow.allow
  rintro x (hs | hf | ho)
  · exact .inl hs
  · exact .inr (.inl (fdSlotBytes_toProcFd slot dst hf))
  · exact .inr (.inr (.inl (ofileBytes_toAll oldIdx ho)))

theorem globalConfinement_preserved_sys_close {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 2)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32} {idx : Fin 128}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = idx.val + 1)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l,
      SyscallResult r k l root ret sp 0 (FdLifecycleMask sp slot) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, res, cf⟩ :=
    sys_close_preserves_confined hdepth o h hsp hret hspace hlow live hproc hfd hof hpv hnonPipe hconf.1
  exact ⟨l, res, cf, (sameAuthority_lifecycle res.flow).preserve hconf.2⟩

theorem globalConfinement_preserved_fd_close_all {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x2022c0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32, fdOfile (r.state l).cpu.external slot j = 0) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, res, spec, cf⟩ :=
    fd_close_all_preserves_confined hdepth o h hsp hret hspace hlow live hproc hvalid hpv hnonPipe hconf.1
  exact ⟨l, res, spec, cf, (sameAuthority_lifecycle res.flow).preserve hconf.2⟩

theorem globalConfinement_preserved_fd_close_on_exec {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202310)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32, ∀ d : Harness.Pipe, ∀ wr : Bool,
        fdOfile (r.state l).cpu.external slot j ≠ (Pipes.object d wr).val + 1) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, res, spec, cf⟩ :=
    fd_close_on_exec_clears_boot_pipes_and_preserves_confined hdepth o h hsp hret hspace hlow live hproc hvalid hpv hnonPipe hconf.1
  exact ⟨l, res, spec, cf, (sameAuthority_lifecycle res.flow).preserve hconf.2⟩

theorem globalConfinement_preserved_sys_dup2_ebadf (o : Ordinary r) (h : Reached r k root 0x202df0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hbad : 31 < (reg (stage r k) 6).toNat ∨
      ∃ oldfd : Fin 32, reg (stage r k) 6 = num oldfd.val ∧
        ((fdOfile (r.state k).cpu.external slot oldfd = 0 ∨ 128 < fdOfile (r.state k).cpu.external slot oldfd) ∨
         31 < (reg (stage r k) 2).toNat))
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l, SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, res⟩ := sys_dup2_ebadf o h hsp hret hlow live hproc hbad
  exact ⟨l, res, globalConfinement_readonly res.flow hconf⟩

theorem globalConfinement_preserved_sys_dup2_same (o : Ordinary r) (h : Reached r k root 0x202df0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hold : reg (stage r k) 6 = num fd.val)
    (hnew : reg (stage r k) 2 = num fd.val)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    SyscallResult r k (k + 19) root ret sp (num fd.val) (fun _ => False) ∧
      GlobalConfinement (r.state (k + 19)).cpu.external := by
  have res := sys_dup2_same o h hsp hret hlow live hproc hold hnew hof
  exact ⟨res, globalConfinement_readonly res.flow hconf⟩

theorem globalConfinement_preserved_sys_fcntl_ebadf (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hbad : 31 < (reg (stage r k) 6).toNat ∨
      ∃ fd : Fin 32, reg (stage r k) 6 = num fd.val ∧
        (fdOfile (r.state k).cpu.external slot fd = 0 ∨ 128 < fdOfile (r.state k).cpu.external slot fd))
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l, SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, res⟩ := sys_fcntl_ebadf o h hsp hret hlow live hproc hbad
  exact ⟨l, res, globalConfinement_readonly res.flow hconf⟩

theorem globalConfinement_preserved_sys_fcntl_einval (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hcmd : reg (stage r k) 2 ≠ 0 ∧ reg (stage r k) 2 ≠ 1 ∧ reg (stage r k) 2 ≠ 2 ∧ reg (stage r k) 2 ≠ 0x406)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l, SyscallResult r k l root ret sp 0xffffffffffffffea (fun _ => False) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, res⟩ := sys_fcntl_einval o h hsp hret hlow live hproc hfd hof hcmd
  exact ⟨l, res, globalConfinement_readonly res.flow hconf⟩

theorem globalConfinement_preserved_sys_fcntl_getfd (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hcmd : reg (stage r k) 2 = 1)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    SyscallResult r k (k + 23) root ret sp
      (if (fdFlags (r.state k).cpu.external slot fd &&& 3#8) ≠ 0#8 then 1 else 0) (fun _ => False) ∧
      GlobalConfinement (r.state (k + 23)).cpu.external := by
  have res := sys_fcntl_getfd o h hsp hret hlow live hproc hfd hcmd hof
  exact ⟨res, globalConfinement_readonly res.flow hconf⟩

theorem globalConfinement_preserved_sys_fcntl_dupfd_einval (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hcmd : reg (stage r k) 2 = 0 ∨ reg (stage r k) 2 = 0x406)
    (hgt : 31 < (reg (stage r k) 1).toNat)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l, SyscallResult r k l root ret sp 0xffffffffffffffea (fun _ => False) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, res⟩ := sys_fcntl_dupfd_einval o h hsp hret hlow live hproc hfd hof hcmd hgt
  exact ⟨l, res, globalConfinement_readonly res.flow hconf⟩

theorem globalConfinement_preserved_sys_fcntl_dupfd_emfile (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external)
    {slot : Fin 16} {fd minfd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hcmd : reg (stage r k) 2 = 0 ∨ reg (stage r k) 2 = 0x406)
    (hmin : reg (stage r k) 1 = num minfd.val)
    (hfull : ∀ j : Fin 32, minfd.val ≤ j.val → fdOfile (r.state k).cpu.external slot j ≠ 0)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l, SyscallResult r k l root ret sp 0xffffffffffffffe8 (fun _ => False) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, res⟩ := sys_fcntl_dupfd_emfile o h hsp hret hlow live hproc hfd hof hcmd hmin hfull
  exact ⟨l, res, globalConfinement_readonly res.flow hconf⟩

theorem globalConfinement_preserved_sys_close_ebadf (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hbad : 31 < (reg (stage r k) 6).toNat ∨
      ∃ fd : Fin 32, reg (stage r k) 6 = num fd.val ∧
        (fdOfile (r.state k).cpu.external slot fd = 0 ∨ 128 < fdOfile (r.state k).cpu.external slot fd))
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l, SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l, res⟩ := sys_close_ebadf o h hsp hret hlow live hproc hbad
  exact ⟨l, res, globalConfinement_readonly res.flow hconf⟩

end Channel
end JobChannel.HTTPS.Agent.Low
