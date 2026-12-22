import Harness.Proofs.ToolsSharedAbi

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open Low (Word)
open Low.Irq.Low.Sched (M R)
open Low.Irq.Low.Dispatch (CleanDispatch)

variable {v : Low.Irq.View} {j h k t n : Nat} {p q : Fin 16} {wire : Bool}
  {P : Nat → Prop} {root pc : Word}

theorem DispatchAbi.served (a : DispatchAbi wire v j h p n P)
    (atPc : Low.Irq.Low.Reached v h root pc) (off : pc ≠ 0x200c70)
    (proc : R v h 7 = Roles.procAddr q) : p = q := by
  have inj : ∀ p q, Roles.procAddr p = Roles.procAddr q → p = q := by decide
  letI : Bindings := Low.Irq.Low.binding v h
  have ip : (v.state h).cpu.RIP = pc := atPc.pc
  exact inj _ _ ((a.proc (ip ▸ off)).symm.trans proc)

structure Lifecycle (v : Low.Irq.View) (h t : Nat) (p : Fin 16) (n : Nat) : Prop where
  fork : n = 22 →
    (∃ ret, Low.Channel.ForkOutcome (M v h) (M v t) p ret) ∨
    ∃ root ret tf slot, CleanDispatch v h t root ret tf slot 0xffffffffffffffff
  exec : n = 23 →
    (∃ ret, Low.Channel.ExecOutcome (M v h) (M v t) p ret) ∨
    ∃ root ret tf slot, CleanDispatch v h t root ret tf slot 0xfffffffffffffff3
  wait4 : n = 24 → ∃ root ret sp, Low.Irq.Low.Channel.Waited v h t root ret sp p
  pipe2 : n = 27 → ∃ root ret buf, Low.Irq.Low.Pipe2Safe v h t root ret buf p

theorem Body.lifecycle (b : Body v j k h t p n P) (a : DispatchAbi wire v j h p n P) :
    Lifecycle v h t p n := by
  have input := b.start.input
  have out := b.post
  constructor <;> intro num <;> subst n
  · change Low.Irq.Release.Input.sys_fork v h P ∨ Low.Irq.Release.Input.dispatchForkDeny v h P at input
    rcases input with call | denied
    · obtain ⟨_,_,_,slot,atPc,_,_,_,_,proc,_,rfl⟩ := call
      obtain rfl := a.served atPc (by decide) proc
      obtain ⟨ret,_,result⟩ := out
      exact .inl ⟨ret,result⟩
    · obtain ⟨root,ret,tf,slot,_,_,rfl⟩ := denied
      exact .inr ⟨root,ret,tf,slot,out⟩
  · have route := a.route
    change Low.Irq.Release.Input.sys_execve_memory v h P ∨
      Low.Irq.Release.Input.dispatchFsDeny 23 v h P at route
    rcases route with memory | denied
    · obtain ⟨_,_,_,slot,_,atPc,_,_,_,_,proc,_,_,_,rfl⟩ := memory
      obtain rfl := a.served atPc (by decide) proc
      obtain ⟨ret,_,result⟩ := out
      exact .inl ⟨ret,result⟩
    · obtain ⟨root,ret,tf,slot,_,_,_,rfl⟩ := denied
      exact .inr ⟨root,ret,tf,slot,out⟩
  · change Low.Irq.Release.Input.sys_wait4 v h P at input
    obtain ⟨root,ret,sp,slot,atPc,_,_,_,_,proc,_,_,rfl⟩ := input
    obtain rfl := a.served atPc (by decide) proc
    exact ⟨root,ret,sp,out⟩
  · change Low.Irq.Release.Input.sys_pipe2 v h P at input
    obtain ⟨root,ret,buf,slot,entry,proc,_,_,_,_,_,_,rfl⟩ := input
    obtain rfl := a.served entry.dest (by decide) proc
    exact ⟨root,ret,buf,out⟩

end JobChannel.HTTPS.Agent.ToolsShared
