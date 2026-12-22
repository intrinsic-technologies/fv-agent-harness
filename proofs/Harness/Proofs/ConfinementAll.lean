import Harness.Proofs.GlobalConfinement
import Harness.Proofs.ProcLifecycle
import Harness.Proofs.BootBridge
import Harness.Proofs.ConfinementFrames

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

open Confinement in
theorem Operation.run {P : Nat → Prop} (op : Operation r k P) (o : Ordinary r)
    (c : GlobalConfinement (M r k)) : ∃ l, P l ∧ GlobalConfinement (M r l) := by
  cases op with
  | sys_fork h ptr top space low di facts =>
    obtain ⟨l,v,res,out⟩ := Channel.sys_fork o h ptr top space low di facts
    exact ⟨l,⟨v,res,out⟩,out.confined c.1,out.authority c.2⟩
  | sys_execve h ptr top room low di facts cb =>
    obtain ⟨l,v,res,out⟩ := Channel.sys_execve o h ptr top room
      (Nat.le_trans (by decide) cb.deep) low di facts (execCallbacks o cb)
    exact ⟨l,⟨v,res,out⟩,out.confined c.1,out.authority.preserve c.2⟩
  | proc_exit hw h ptr top room low di e =>
    obtain ⟨l,z⟩ := Channel.proc_exit o hw h ptr top room low di e
    exact ⟨l,z,procExit_preserves_confinedFds z c.1,
      (sameOfPreserved (procExit_preserves_authority z)).preserve c.2⟩
  | sys_exit_group hw h ptr top room low di e =>
    obtain ⟨l,z⟩ := Channel.sys_exit_group o hw h ptr top room low di e
    exact ⟨l,z,sysExitGroup_preserves_confinedFds z c.1,
      (sameOfPreserved (sysExitGroup_preserves_authority z)).preserve c.2⟩
  | sys_kill hw h ptr top room low di e =>
    obtain ⟨l,rt,target,z⟩ := Channel.sys_kill o hw h ptr top room low di e
    exact ⟨l,⟨rt,target,z⟩,sysKill_preserves_confinedFds z c.1,
      (sameOfPreserved (sysKill_preserves_authority z)).preserve c.2⟩
  | sys_wait4 h ptr top room low di live mem =>
    obtain ⟨l,z⟩ := Channel.sys_wait4 o h ptr top room low di live mem
    exact ⟨l,z,sysWait4_preserves_confinedFds z c.1,
      (sameOfPreserved (sysWait4_preserves_authority z)).preserve c.2⟩
  | fault_dispatch hw h ptr top room di vec above cur e =>
    obtain ⟨l,z⟩ := Channel.fault_dispatch o hw h ptr top room di vec above cur e
    exact ⟨l,z,faultDispatch_preserves_confinedFds z c.1,
      (sameOfPreserved (faultDispatch_preserves_authority z)).preserve c.2⟩
  | sys_close hdepth h hsp hret hspace hlow live hproc hfd hof hpv links =>
    obtain ⟨l,res,conf⟩ := Unified.globalConfinement_preserved_sys_close
      hdepth o h hsp hret hspace hlow live hproc hfd hof hpv links c
    exact ⟨_,res,conf⟩
  | sys_close_ebadf h hsp hret hlow live hproc hbad =>
    obtain ⟨l,res,conf⟩ := Channel.globalConfinement_preserved_sys_close_ebadf
      o h hsp hret hlow live hproc hbad c
    exact ⟨_,res,conf⟩
  | fd_close_all hdepth h hsp hret hspace hlow live hproc hvalid hpv links =>
    obtain ⟨l,res,spec,conf⟩ := Unified.globalConfinement_preserved_fd_close_all
      hdepth o h hsp hret hspace hlow live hproc hvalid hpv links c
    exact ⟨_,⟨res,spec⟩,conf⟩
  | fd_close_on_exec hdepth h hsp hret hspace hlow live hproc hvalid hpv links =>
    obtain ⟨l,res,spec,conf⟩ := Unified.globalConfinement_preserved_fd_close_on_exec
      hdepth o h hsp hret hspace hlow live hproc hvalid hpv links c
    exact ⟨_,⟨res,spec⟩,conf⟩
  | sys_dup2 hdepth h hsp hret hspace hlow live hne hproc hold hnew hof hvalid hopen hpv links =>
    obtain ⟨l,res,spec,conf⟩ := Unified.globalConfinement_preserved_sys_dup2
      hdepth o h hsp hret hspace hlow live hne hproc hold hnew hof hvalid hopen hpv links c
    exact ⟨_,⟨res,spec⟩,conf⟩
  | sys_dup2_same h hsp hret hlow live hproc hold hnew hof =>
    obtain ⟨res,conf⟩ := Channel.globalConfinement_preserved_sys_dup2_same
      o h hsp hret hlow live hproc hold hnew hof c
    exact ⟨_,res,conf⟩
  | sys_dup2_ebadf h hsp hret hlow live hproc hbad =>
    obtain ⟨l,res,conf⟩ := Channel.globalConfinement_preserved_sys_dup2_ebadf
      o h hsp hret hlow live hproc hbad c
    exact ⟨_,res,conf⟩
  | sys_fcntl_setfd h hsp hret hlow live hproc hfd hcmd hof =>
    obtain ⟨res,spec,conf⟩ := Channel.globalConfinement_preserved_sys_fcntl_setfd
      o h hsp hret hlow live hproc hfd hcmd hof c
    exact ⟨_,⟨res,spec⟩,conf⟩
  | sys_fcntl_dupfd h hsp hret hspace hlow live hproc hfd hof hcmd hmin hfree =>
    obtain ⟨l,d,res,_,conf⟩ := Channel.globalConfinement_preserved_sys_fcntl_dupfd
      o h hsp hret hspace hlow live hproc hfd hof hcmd hmin hfree c
    exact ⟨l,⟨d,res⟩,conf⟩
  | sys_fcntl_ebadf h hsp hret hlow live hproc hbad =>
    obtain ⟨l,res,conf⟩ := Channel.globalConfinement_preserved_sys_fcntl_ebadf
      o h hsp hret hlow live hproc hbad c
    exact ⟨_,res,conf⟩
  | sys_fcntl_einval h hsp hret hlow live hproc hfd hof hcmd =>
    obtain ⟨l,res,conf⟩ := Channel.globalConfinement_preserved_sys_fcntl_einval
      o h hsp hret hlow live hproc hfd hof hcmd c
    exact ⟨_,res,conf⟩
  | sys_fcntl_getfd h hsp hret hlow live hproc hfd hcmd hof =>
    obtain ⟨res,conf⟩ := Channel.globalConfinement_preserved_sys_fcntl_getfd
      o h hsp hret hlow live hproc hfd hcmd hof c
    exact ⟨_,res,conf⟩
  | sys_fcntl_dupfd_einval h hsp hret hlow live hproc hfd hof hcmd hgt =>
    obtain ⟨l,res,conf⟩ := Channel.globalConfinement_preserved_sys_fcntl_dupfd_einval
      o h hsp hret hlow live hproc hfd hof hcmd hgt c
    exact ⟨_,res,conf⟩
  | sys_fcntl_dupfd_emfile h hsp hret hlow live hproc hfd hof hcmd hmin hfull =>
    obtain ⟨l,res,conf⟩ := Channel.globalConfinement_preserved_sys_fcntl_dupfd_emfile
      o h hsp hret hlow live hproc hfd hof hcmd hmin hfull c
    exact ⟨_,res,conf⟩
  | dispatchNetDeny e hn no =>
    obtain ⟨l,res⟩ := Dispatch.dispatchNetDeny o e hn no
    exact ⟨_,res,clean res c⟩
  | dispatchApiToken e ok =>
    have res := Dispatch.dispatchApiToken o e ok
    exact ⟨_,⟨rfl,res⟩,apiTokenEntry res c⟩
  | dispatchFsDeny e hn no =>
    obtain ⟨l,res⟩ := Dispatch.dispatchFsDeny o e hn no
    exact ⟨_,res,clean res c⟩
  | dispatchForkDeny e no =>
    have res := Dispatch.dispatchForkDeny o e no
    exact ⟨_,res,clean res c⟩
  | dispatchEnosys e bad =>
    have res := Dispatch.dispatchEnosys o e bad
    exact ⟨_,res,clean res c⟩
  | dispatchGetpid e =>
    have res := Dispatch.dispatchGetpid o e
    exact ⟨_,res,clean res c⟩
  | sys_pipe2 start proc ptr area room tables reserved memory =>
    obtain ⟨l,z⟩ := sysPipe2_preserves_confinedFds o start proc ptr area room tables reserved c.1 memory
    exact ⟨l,z,z.1,(sameOfPipe2 z).preserve c.2⟩
  | sys_rwv a di si dx cnt pos cap room ctx area wire win access =>
    obtain ⟨u,v,log,res,run,journal,limit⟩ := sysRwv o a di si dx cnt pos cap room ctx area wire win access
    exact ⟨_,⟨u,v,log,rfl,res,run,journal,limit⟩,vector res.flow c⟩
  | sysReadv_einval a many =>
    have res := Low.sysReadv_einval o a many
    exact ⟨_,res,globalConfinement_stack res.flow c⟩
  | sysReadv_efault a di dx cnt pos cap room bad =>
    obtain ⟨l,res⟩ := Low.sysReadv_efault o a di dx cnt pos cap room bad
    exact ⟨_,res,globalConfinement_stack res.flow c⟩
  | sysReadv_zero a di cnt room =>
    have res := Low.sysReadv_zero o a di cnt room
    exact ⟨_,res,globalConfinement_stack res.flow c⟩
  | sysWritev_einval a many =>
    have res := Low.sysWritev_einval o a many
    exact ⟨_,res,globalConfinement_stack res.flow c⟩
  | sysWritev_efault a di dx cnt pos cap room bad =>
    obtain ⟨l,res⟩ := Low.sysWritev_efault o a di dx cnt pos cap room bad
    exact ⟨_,res,globalConfinement_stack res.flow c⟩
  | sysWritev_zero a di cnt room =>
    have res := Low.sysWritev_zero o a di cnt room
    exact ⟨_,res,globalConfinement_stack res.flow c⟩
  | sysPoll_einval a many =>
    have res := Low.sysPoll_einval o a many
    exact ⟨_,res,globalConfinement_stack res.flow c⟩
  | sysPoll_efault a di si cnt pos cap room bad =>
    obtain ⟨l,res⟩ := Low.sysPoll_efault o a di si cnt pos cap room bad
    exact ⟨_,res,globalConfinement_stack res.flow c⟩
  | sys_poll a di si cnt cap room area live links access clock deny =>
    obtain ⟨start,j,l,z⟩ := sysPoll o a di si cnt cap room area live links access clock deny
    exact ⟨l,⟨start,j,z⟩,z.tables.confined c.1,(sameOfPoll z.tables).preserve c.2⟩
  | poll_fd_net h slot fd deny live =>
    obtain ⟨l,len,z,quiet⟩ := pollOne_net_deny o h slot fd deny live
    exact ⟨l,⟨len,z,quiet⟩,globalConfinement_readonly (.plain z.still) c⟩
  | sys_open room entry map slot di cb alloc put ends =>
    obtain ⟨l,res,safe⟩ := RamfsMut.sys_open o room entry map slot di
      ⟨cb,alloc,ramfsInodePutCb o put,ramfsTruncateCb o put⟩ ends
    have ⟨_,back,_⟩ := res
    exact ⟨l,res,safe.confined c.1,(sameOfSilent back.flow.order safe.toSilent).preserve c.2⟩
  | sys_unlink room entry map slot di cb bd =>
    exact mutation (RamfsMut.sys_unlink o room entry map slot di cb bd) c
  | sys_rmdir room entry map slot di cb put =>
    exact mutation (RamfsMut.sys_rmdir o room entry map slot di cb (ramfsInodePutCb o put)) c
  | sys_chdir room entry map slot di cb bd valid =>
    exact mutation (RamfsMut.sys_chdir o room entry map slot di cb bd valid) c
  | sys_rename room entry map slot di cb put children parents =>
    exact mutation (RamfsMut.sys_rename o room entry map slot di cb (ramfsInodePutCb o put) children parents) c
  | sys_net_tx env h caller deep args cp filter budget complete =>
    obtain ⟨l,res,ans⟩ := NicSys.sys_net_tx o env h caller deep args cp
      ⟨ethFilterCb o filter,txBudgetCb o budget,complete⟩
    have safe := NicSys.allConfinement o res.trace
    exact ⟨l,⟨res,ans⟩,safe.confined c.1,(sameOfNic safe).preserve c.2⟩
  | sys_net_rx env h caller deep args cp ingress =>
    obtain ⟨l,res,ans⟩ := NicSys.sys_net_rx o env h caller deep args cp
      (ethIngressCb o ingress)
    have safe := NicSys.allConfinement o res.trace
    exact ⟨l,⟨res,ans⟩,safe.confined c.1,(sameOfNic safe).preserve c.2⟩

inductive Lifecycle (r : KernelRun) : Nat → (Nat → Prop) → Prop where
  | call {k : Nat} {P : Nat → Prop} : Operation r k P → Lifecycle r k P
  | gap {k l : Nat} : k ≤ l → SameFds (M r k) (M r l) → SameAuthority (M r k) (M r l) →
      Lifecycle r k (fun j => j = l)
  | thenDo {k : Nat} {P Q : Nat → Prop} : Lifecycle r k P → (∀ j, P j → Lifecycle r j Q) → Lifecycle r k Q

theorem Lifecycle.run {P : Nat → Prop} (path : Lifecycle r k P)
    (o : Ordinary r) (c : GlobalConfinement (M r k)) :
    ∃ l, P l ∧ GlobalConfinement (M r l) := by
  induction path with
  | call op => exact op.run o c
  | gap _ fd auth => exact ⟨_,rfl,fd.preserve c.1,auth.preserve c.2⟩
  | thenDo _ _ before after =>
    obtain ⟨j,post,mid⟩ := before c
    exact after j post mid

structure LifecycleSafety (r : KernelRun) (k : Nat) (out : NicResult) : Prop where
  boot : FirstCutBundle r k out
  initial : GlobalConfinement (M r k)
  preserve : ∀ {j : Nat} {P : Nat → Prop}, Lifecycle r j P → GlobalConfinement (M r j) →
    ∃ l, P l ∧ GlobalConfinement (M r l)
  fromBoot : ∀ {P : Nat → Prop}, Lifecycle r k P → ∃ l, P l ∧ GlobalConfinement (M r l)

theorem LifecycleSafety.atCut {out : NicResult} (h : LifecycleSafety r k out)
    (path : Lifecycle r k (fun j => j = l)) : GlobalConfinement (M r l) := by
  obtain ⟨j,eq,conf⟩ := h.fromBoot path
  exact eq ▸ conf

theorem globalConfinement_preserved_allLifecycle {out : NicResult}
    (o : Ordinary r) (first : First cuts r k out) : LifecycleSafety r k out := by
  have init := globalConfinement_atFirst first
  exact ⟨firstCutBundle_of_first first,init,fun path => path.run o,fun path => path.run o init⟩

end JobChannel.HTTPS.Agent.Unified
