import Kernel.Proofs.FamilyForkTamePid
import Kernel.Proofs.AssemblyClockCuts
import Kernel.Proofs.NetRunProtection

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (BudgetBytes pidCounter)
open Kernel.Proofs.Direct.SlotModel.ForkTame (Passive ServiceByte)
open Direct.Schedule (stackTF)
open Direct.UserImage (acceptable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {k n initial : Nat} {b a d model : PlatformState} {o : StepObs} {rs : Regs} {q : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem forkKept.passive (h : Passive q) : forkKept c q := by
  have := h.zone
  refine ⟨.inl (.inr (.inr h)),?_,?_,?_⟩
  · rintro (bad | bad | bad) <;> (try unfold Window at bad) <;> omega
  · unfold ForkTame.stateWord Window
    omega
  · unfold Window
    omega

theorem ForkLog.passive (h : ForkLog (forkKept c) w e sig p c k a d o) (hw : valid w) :
    Frame Passive a.cpu.external d.cpu.external := by
  have avoid : SysTransition.StoresAvoid Passive e sig k a :=
    fun q v mem u => h.1.2.1.2 q v mem (forkKept.passive u)
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame h.1.1.replays avoid
  refine fr.trans (device_frame_on h.1.1.edge ret h.1.1.trace.dma
    (SysTransition.trace_bar h.1.1.trace) fun q u => ?_)
  intro nic
  apply SlotModel.Workspace.device hw nic
  have := u.zone
  exact .inl (by omega)

theorem ForkLog.io (h : ForkLog (forkKept c) w e sig p c k a d o) (hw : valid w)
    (s : TraceStates) :
    Transport.ioStores FsRun.lm pin s k (storesAt e (raiseSignal (sig k) a)) := by
  intro q v mem
  have notNic : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q := fun nic => journal_nic (c := c) hw q v
    (h.1.1.trace.journal mem (SlotModel.Workspace.device hw nic)
      fun hn => InterruptFrame.off_nic hw hn nic) nic
  unfold NicMemory at notNic
  rw [nic_addr hw] at notNic
  change ¬ ((0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ q.toNat ∧ q.toNat < 0xa8002000)) at notNic
  change (0x1604000 ≤ q.toNat → q.toNat < 0x1605000 → _) ∧
    (0x1620000 ≤ q.toNat → q.toNat < 0x1630000 → _) ∧
    (0x1606000 ≤ q.toNat → q.toNat < 0x1607000 → _)
  exact ⟨fun lo hi => by omega,fun lo hi => by omega,fun lo hi => by omega⟩

theorem ForkLog.protectedStep (h : ForkLog (forkKept c) w e sig p c k a d o)
    (hb : Booted pin w e model) (actual : traceWith e sig model k = a)
    (pn : p ≠ 0) (dz : c ≠ 0) : Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) := by
  have avoid : ∀ q v, (q,v) ∈ storesAt e (raiseSignal (sig k) a) → ¬ ServiceByte q := by
    intro q v mem hit
    have lo := (UserState.slot_high (s := 0) hit).1
    have dst := h.1.1.trace.journal mem (fun ws => by have := ws.bounds; omega)
      (by rw [InterruptFrame.inside]; omega)
    exact ForkTame.offService dz dst hit
  refine ⟨avoid,?_,?_⟩
  · intro y r edge
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans h.1.1.edge)
    obtain ⟨m,ret,fr⟩ := RunService.cpu_frame h.1.1.replays avoid
    rw [(raised_fields (sig k) a).2.2.2.2.1]
    exact fr.trans (device_frame_on h.1.1.edge ret h.1.1.trace.dma
      (SysTransition.trace_bar h.1.1.trace) fun _ hit nic => RunSecurity.nic_outside_slot hb.1 nic 0 hit)
  · intro m _ same
    obtain ⟨t,u,step,alt,rel⟩ := h.2.2.2 pn m same
    have loc : RunSecurity.LocalService w e (raiseSignal (sig k) a) t.external.ram := by
      rw [← actual]
      exact DmaRun.locality_at hb sig k _
    obtain ⟨obs,agree⟩ := RunSecurity.complete_local (RunSecurity.replacement same) rel
      (fun _ hit nic => RunSecurity.nic_outside_slot hb.1 nic 0 hit) loc
    refine ⟨?_,_,_,step.ram,alt.ram,rel.ram⟩
    change StepResultAgreesOutside (c6iMetalLayout.slotRange 0).contains
      (Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig k) a))
      (Kernel.Proofs.Checked.Platform.step e (RunSecurity.replaceRam (raiseSignal (sig k) a) m))
    rw [step.retire,alt.retire]
    exact ⟨obs,agree⟩

structure ForkPassive (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (k : Nat) (a d : PlatformState) : Prop where
  other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  independent : GapIndependent e (raiseSignal (sig k) a) ServiceByte
  protectedStep : Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a)
  stores : Transport.ioStores FsRun.lm pin (traceWith e sig model) k (storesAt e (raiseSignal (sig k) a))
  frame : Frame (fun u => BudgetBytes u ∨ Window 0x62a9e0 2 u) a.cpu.external d.cpu.external
  clock : Frame NanoTime.Sys.clockBytes a.cpu.external d.cpu.external
  current : Frame (Window 0x20d1f0 4) a.cpu.external d.cpu.external

theorem SuccessTameTick.passive (h : SuccessTameTick w e sig model p c initial k a d o)
    (hb : Booted pin w e model) (actual : traceWith e sig model k = a)
    (pn : p ≠ 0) (dz : c ≠ 0) : ForkPassive e sig model k a d := by
  have keep := h.log.passive hb.1
  exact ⟨h.log.2.2.1,Direct.NetRun.kernel_gap h.secure.kernel.priv.1,
    h.log.protectedStep hb actual pn dz,h.log.io hb.1 _,
    keep.mono fun _ hp => .inr (.inr hp),
    keep.mono fun _ hp => .inr (.inl hp),keep.mono fun _ hp => .inl hp⟩

theorem CopyTameTick.chosen (h : CopyTameTick w e sig model p c k a d o) (hw : valid w)
    (initial : Nat) : SuccessTameTick w e sig model p c initial k a d o := by
  have done := finishOrdinary hw initial h.1
  exact ⟨done.1,h.2.2.2.2.1,done.2.1,done.1.guarded hw,done.1.channel hw,done.2.2.1,done.2.2.2⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
