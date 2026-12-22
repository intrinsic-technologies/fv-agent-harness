import Harness.Proofs.ToolsFrame
import Harness.Proofs.IrqPhysical
import Harness.Proofs.IrqReleaseErased

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 32768
set_option backward.isDefEq.lazyWhnfCore true

set_option Elab.async false
namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open JobChannel.HTTPS.Agent.Low
open JobChannel.HTTPS.Agent.Low.Channel
open JobChannel.HTTPS.Agent.Low.Sched (M)
open JobChannel.HTTPS.Agent.Low.Trap (kstackTf)

derive_irq Low.Trap.UserLanded.covered

variable {v : Irq.View} {entry k h l x z : Nat} {p : Fin 16} {nr : Nat} {P : Nat → Prop}

structure CallInput (v : Irq.View) (entry k h : Nat) (p : Fin 16) (nr : Nat)
    (P : Nat → Prop) : Prop where
  sim : Release.PrefixView v
  user : (v.real.state entry).cpu.CPL = 3
  active : (v.real.state entry).cpu.CR3 = c6iMetalLayout.slotPml4 p
  number : (v.real.state entry).cpu.GPR[0].toNat = nr
  first : v.cut k = entry+1
  start : Irq.Low.Reached v k (c6iMetalLayout.slotPml4 p) 0x207070
  writable : Writable (v.state k).cpu.external Trap.userRspAddr 8
  stack : Irq.Low.Trap.StackBacked (v.state k).cpu.external
  dispatch : k+27 ≤ h
  range : nr < 37
  input : Irq.Release.syscallInputs nr v h P
  policy : GlobalConfinement (M v.real (v.cut h))

structure Body (v : Irq.View) (entry k h l : Nat) (p : Fin 16) (nr : Nat)
    (P : Nat → Prop) : Prop where
  start : CallInput v entry k h p nr P
  entered : KernelRamfs.Entered v.real entry p
  entryFlow : IrqFlow v.real (entry+1) (v.cut (k+27)) Trap.TrapEntryMask
  trap : Words (v.state (k+27)).cpu.external kstackTf (Irq.Low.Trap.entryTf v k)
  transition : Irq.Release.KernelTransition v h (.syscall nr) P
  post : P l
  covered : v.Covered l
  policy : GlobalConfinement (M v.real (v.cut l))

theorem atReached {i : Nat} {root ip : Word} (s : Release.PrefixView v)
    (reached : Irq.Low.Reached v i root ip) : Irq.FiniteSimulation v i := by
  letI := Irq.Low.binding v i
  exact s.prefixAt reached.covered

theorem handlerCovered (step : Irq.Release.KernelTransition v h (.syscall nr) P) :
    v.Covered h := by
  letI := Irq.Low.binding v h
  cases step with
  | sys_read_pipe input | sys_write_pipe input | sys_read_pipe_hybrid input
  | sys_write_pipe_hybrid input =>
    obtain ⟨_,_,_,_,_,_,_,a,_⟩ := input
    exact a.toEntering.dest.covered
  | sys_read_file input | sys_write_file input | sys_read_file_hybrid input
  | sys_write_file_hybrid input =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,a,_⟩ := input
    exact a.toEntering.dest.covered
  | sys_readv input | sys_writev input | sys_lseek input =>
    obtain ⟨_,_,_,_,_,_,a,_⟩ := input
    exact a.dest.covered
  | sysReadv_einval input | sysWritev_einval input | sysPoll_einval input =>
    obtain ⟨_,_,a,_⟩ := input
    exact a.dest.covered
  | sysReadv_efault input | sysWritev_efault input | sysPoll_efault input | sys_poll input
  | sys_poll_net input =>
    obtain ⟨_,_,_,_,_,a,_⟩ := input
    exact a.dest.covered
  | sysReadv_zero input | sysWritev_zero input =>
    obtain ⟨_,_,_,a,_⟩ := input
    exact a.dest.covered
  | sys_open input | sys_rmdir input | sys_unlink input | sys_rename input | sys_chdir input =>
    obtain ⟨_,_,_,_,_,a,_⟩ := input
    exact a.reach.covered
  | sys_close input | sys_net_tx input | sys_net_rx input =>
    obtain ⟨_,_,_,_,_,_,_,_,a,_⟩ := input
    exact a.covered
  | sys_close_ebadf input | sys_chmod input | sys_mkdir input | sys_getcwd input
  | sys_fork input | sys_wait4 input | sys_dup2_ebadf input | sys_fcntl_ebadf input =>
    obtain ⟨_,_,_,_,a,_⟩ := input
    exact a.covered
  | sys_fstat input =>
    obtain ⟨_,_,_,_,_,_,_,a,_⟩ := input
    exact a.dest.covered
  | sys_stat input | sys_lstat input | sys_execve input | sys_execve_memory input
  | sys_exit_group input | sys_kill input | sys_dup2_same input | sys_fcntl_setfd input
  | sys_fcntl_einval input | sys_fcntl input | sys_fcntl_dupfd_einval input =>
    obtain ⟨_,_,_,_,_,a,_⟩ := input
    exact a.covered
  | sys_getdents64 input | sys_fcntl_dupfd_emfile input =>
    obtain ⟨_,_,_,_,_,_,a,_⟩ := input
    exact a.covered
  | sys_brk input | sys_mmap input | sys_munmap input | sys_arch_prctl input
  | sys_pipe2 input | sys_clock_gettime input | sys_getrandom input =>
    obtain ⟨_,_,_,_,a,_⟩ := input
    exact a.dest.covered
  | dispatchApiToken input =>
    obtain ⟨_,_,_,a,_⟩ := input
    exact a.entry.dest.covered
  | dispatchForkDeny input | sys_getpid input | dispatchNetDeny input | dispatchFsDeny input
  | dispatchEnosys input =>
    obtain ⟨_,_,_,_,a,_⟩ := input
    exact a.entry.dest.covered
  | sys_dup2 input =>
    obtain ⟨_,_,_,_,_,_,_,_,_,a,_⟩ := input
    exact a.covered
  | sys_fcntl_dupfd input =>
    obtain ⟨_,_,_,_,_,_,_,a,_⟩ := input
    exact a.covered

structure ExitInput (v : Irq.View) (x : Nat) (p : Fin 16) : Prop where
  hardware : Irq.Low.ExcEntry.ReturnHardware v p
  here : Irq.Low.Reached v x (Sched.rootOf (some p)) 0x2070b7
  ptr : irqReg v.real (v.cut x) 4 = kstackTf
  stack : Irq.Low.Trap.StackBacked (v.state x).cpu.external
  cs : Irq.Low.ExcEntry.frameWord v x 18 = 0x2b
  ss : Irq.Low.ExcEntry.frameWord v x 21 = 0x23
  ip : (Irq.Low.ExcEntry.frameWord v x 17).toNat < 2^47
  sp : irqReg v.real (v.cut x) 0 ≠ 0 → (Irq.Low.ExcEntry.frameWord v x 20).toNat < 2^47

inductive CheckedTrip : KernelRun → Nat → Nat → Fin 16 → Nat → Prop where
  | checked {v : Irq.View} {k h l x z entry : Nat} {p : Fin 16} {nr : Nat} {P : Nat → Prop} :
      Body v entry k h l p nr P → h ≤ l → l ≤ x →
      Irq.Low.ExcEntry.Returned v x z p → CheckedTrip v.real entry (v.cut z) p nr

structure KernelReturn (r : KernelRun) (entry finish : Nat) (p : Fin 16)
    (nr : Nat) (result : Word) : Prop where
  entered : KernelRamfs.Entered r entry p
  number : (r.state entry).cpu.GPR[0].toNat = nr
  out : (r.state finish).cpu.GPR[0] = result
  returned : (r.state finish).cpu.CPL = 3 ∧ (r.state finish).cpu.CR3 = c6iMetalLayout.slotPml4 p
  order : entry < finish
  trip : CheckedTrip r entry finish p nr
  journal : ∀ j, entry ≤ j → j < finish → JournalStep r j

theorem Body.finish (body : Body v entry k h l p nr P) (order : h ≤ l)
    (next : l ≤ x) (e : ExitInput v x p) :
    ∃ z, KernelReturn v.real entry (v.cut z) p nr (ExcEntry.frameWord v.real (v.cut x) 14) := by
  have sx := atReached body.start.sim e.here
  obtain ⟨z,ret⟩ := Irq.Low.ExcEntry.returnUser ⟨sx.kernel.booted⟩ e.hardware e.here
    ((sx.registers x (Nat.le_refl _) 4).symm.trans e.ptr) e.stack e.cs e.ss e.ip
    (fun ne => e.sp (fun zero => ne ((sx.registers x (Nat.le_refl _) 0).symm.trans zero)))
  have land := Irq.Low.ExcEntry.Returned.user ret
  have le := Irq.Low.Trap.UserLanded.order land
  have user := Irq.Low.Trap.UserLanded.cpl3 land
  have root := Irq.Low.Trap.UserLanded.cr3 land
  have covered := Irq.Low.Trap.UserLanded.covered land
  have s := body.start.sim.prefixAt covered
  have start := body.start.dispatch
  have first := body.start.first
  have later := s.mono (show k ≤ z by omega)
  have saved : ExcEntry.frameWord v.real (v.cut x) 14 = Irq.Low.ExcEntry.frameWord v x 14 := by
    apply Sched.loadEq
    intro j hj
    apply sx.ram x (Nat.le_refl _)
    · left
      have pos : (kstackTf + num (8*14)).toNat = 0x123ffc0 := by decide
      rw [Pipes.small_add (by omega)]
      omega
    · have pos : (kstackTf + num (8*14)).toNat = 0x123ffc0 := by decide
      unfold Ist2Frame
      rw [Pipes.small_add (by omega)]
      omega
  obtain ⟨ring,_,regs,_,_,_,_,_,_,_,_,ctrl⟩ := s.resume z (Nat.le_refl _)
  refine ⟨z,body.entered,body.start.number,?_,⟨ring.trans user,ctrl.2.1.trans root⟩,
    by omega,.checked body order next ret,fun j _ hj => s.kernel.journal ((s.covered z covered).mono hj)⟩
  rw [saved,regs]
  exact Irq.Low.ExcEntry.Returned.rax ret

end JobChannel.HTTPS.Agent.ToolsShared
