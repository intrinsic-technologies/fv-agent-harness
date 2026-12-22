import Harness.Proofs.ToolsKernelCalls

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open Low (Word)

variable {r : KernelRun} {k l j h z n x : Nat} {p : Fin 16} {wire : Bool} {val : Word}
  {v : Low.Irq.View} {P : Nat → Prop}

def IoBranch (wire : Bool) (n : Nat) (v : Low.Irq.View) (h : Nat) (P : Nat → Prop) :=
  match n, wire with
  | 0, true => Low.Irq.Release.Input.sys_read_pipe v h P ∨
      Low.Irq.Release.Input.sys_read_pipe_hybrid v h P
  | 0, false => Low.Irq.Release.Input.sys_read_file v h P ∨
      Low.Irq.Release.Input.sys_read_file_hybrid v h P
  | 1, true => Low.Irq.Release.Input.sys_write_pipe v h P ∨
      Low.Irq.Release.Input.sys_write_pipe_hybrid v h P
  | 1, false => Low.Irq.Release.Input.sys_write_file v h P ∨
      Low.Irq.Release.Input.sys_write_file_hybrid v h P
  | 23, _ => Low.Irq.Release.Input.sys_execve_memory v h P ∨
      Low.Irq.Release.Input.dispatchFsDeny 23 v h P
  | _, _ => True

structure DispatchAbi (wire : Bool) (v : Low.Irq.View) (j h : Nat)
    (p : Fin 16) (n : Nat) (P : Nat → Prop) : Prop where
  route : IoBranch wire n v h P
  proc : (v.state h).cpu.RIP ≠ 0x200c70 → (v.state h).cpu.GPR[7] = Roles.procAddr p
  pipe : n = 27 → (v.state h).cpu.GPR[6] = (v.real.state j).cpu.GPR[7]
  args : n ∈ [0,1,23,24] → (v.state h).cpu.RIP ≠ 0x200c70 →
    (v.state h).cpu.GPR[6] = (v.real.state j).cpu.GPR[7] ∧
    (v.state h).cpu.GPR[2] = (v.real.state j).cpu.GPR[6] ∧
    (v.state h).cpu.GPR[1] = (v.real.state j).cpu.GPR[2]

inductive Routed (wire : Bool) : KernelRun → Nat → Nat → Fin 16 → Nat → Word → Prop where
  | returned {v : Low.Irq.View} {j k h l x z n : Nat} {p : Fin 16} {P : Nat → Prop} :
      Body v j k h l p n P → DispatchAbi wire v j h p n P → h ≤ l → l ≤ x →
      Low.Irq.Low.ExcEntry.Returned v x z p →
      Routed wire v.real j (v.cut z) p n (Low.Irq.Low.ExcEntry.frameWord v x 14)

theorem Routed.kernel (call : Routed wire r j z p n val) : KernelReturn r j z p n val := by
  cases call with
  | @returned v j k h l x z n p P b _ order next ret =>
    have land := Low.Irq.Low.ExcEntry.Returned.user ret
    have le := Low.Irq.Low.Trap.UserLanded.order land
    have user := Low.Irq.Low.Trap.UserLanded.cpl3 land
    have root := Low.Irq.Low.Trap.UserLanded.cr3 land
    have covered := Low.Irq.Low.Trap.UserLanded.covered land
    have s := b.start.sim.prefixAt covered
    have start := b.start.dispatch
    have first := b.start.first
    have later := s.mono (show k ≤ z by omega)
    obtain ⟨ring,_,regs,_,_,_,_,_,_,_,_,ctrl⟩ := s.resume z (Nat.le_refl _)
    refine ⟨b.entered,b.start.number,?_,⟨ring.trans user,ctrl.2.1.trans root⟩,
      by omega,.checked b order next ret,fun j _ hj => s.kernel.journal ((s.covered z covered).mono hj)⟩
    rw [regs]
    exact Low.Irq.Low.ExcEntry.Returned.rax ret

end JobChannel.HTTPS.Agent.ToolsShared
