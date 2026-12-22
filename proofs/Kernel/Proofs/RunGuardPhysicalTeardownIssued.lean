import Kernel.Proofs.RunGuardPhysicalTeardownTrack
import Kernel.Proofs.DmaRunBoot
import Kernel.Proofs.DmaRunDestroy
import Kernel.Proofs.DmaRunPolling
import Kernel.Proofs.DmaRunPollCheck
import Kernel.Proofs.NicBarSlotKernel

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

def PastSq (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (j k : Nat) : Prop :=
  ∃ l, j < l ∧ l < k ∧ Tx.destroyCommand KernelLinkMap.pinned
    (traceWith e sig b) (obsWith e sig b) l 11

theorem PastSq.later {l : Nat} (h : PastSq e sig b j k) (le : k ≤ l) :
    PastSq e sig b j l := by
  obtain ⟨t,before,after,cmd⟩ := h
  exact ⟨t,before,Nat.lt_of_lt_of_le after le,cmd⟩

variable {A : Prop} {cmd : DestroyCommand} {l : Nat}

variable [Kernel.Proofs.NetworkConfig]

theorem flagAfter (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (edge : Edge e sig k x y o)
    (slot : NicBar.SlotRetirement w e sig 0x209e16 Reg.aqDb 0 k x y o)
    (down : Tx.nicOffline KernelLinkMap.pinned x) : Tx.nicOffline KernelLinkMap.pinned y := by
  obtain ⟨t,bus,rfl,_⟩ := retired_iff.mp edge
  have cfg : (raiseSignal (sig k) x).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [(raised_fields _ _).1,dma]
  apply (DmaRun.online_flag cfg e t).trans
  rw [Option.some.inj (bus.ram.symm.trans slot.ram)]
  exact (DmaRun.bar_flag (by decide : Reg.aqDb + 4 ≤ 0x2000) _).trans down

theorem Track.issued (old : Track A w e sig b j p f k x)
    (previous : cmd = .cq → PastSq e sig b j k)
    (hb : Booted pin w e b) (idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k)
    (pending : Direct.NetRun.Destroy.Pending cmd (DmaRun.post x.nic.dev cmd))
    (data : Direct.NetRun.Destroy.Bytes cmd x.cpu.external)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (cmd.index+1))
    (result : NicBar.KernelResult w e sig 0x209e16 Reg.aqDb 0 k x l y)
    (command : ∃ i, k ≤ i ∧ l = i+1 ∧ Tx.destroyCommand KernelLinkMap.pinned
      (traceWith e sig b) (obsWith e sig b) i cmd.index) :
    Track True w e sig b j p f l y ∧ Tx.nicOffline KernelLinkMap.pinned y ∧
      PastSq e sig b j l := by
  obtain ⟨_,active⟩ := old.receiver
  obtain ⟨i,z,obs,rfl,path,mt,_,edge,slot⟩ := result.last
  obtain ⟨t,le,idx,issued⟩ := command
  obtain rfl := Nat.succ.inj idx
  obtain ⟨pre,before,same⟩ := old.through hb idle
    (path.map fun _ _ _ _ _ pause => SetupStep.kernel (.inl pause))
  have checks := path.map (Q := DmaRun.AcqCheck e sig) fun _ _ _ _ _ s =>
    DmaRun.AcqCheck.replayed (w := w) ⟨s.interruption,s.replays⟩
  have dma := active.scheduled.dma
  have empty : x.nic.dev.ctrl.adminTail = none := by rw [← old.actual]; exact idle.empty
  have current := DmaRun.LivePoll.idle empty active.programmed
    active.rxReady.toProgrammed active.rxReady.cqId
  have inputs := (DmaRun.acq_through dma empty checks (.live current)).2.2
  have value : (NicBar.Source.reg 0).value (view z) = BitVec.ofNat 32 (cmd.index+1) := by
    simp only [NicBar.Source.value,View.reg,mt.regs]
    exact tail
  have read : z.nic.dev.ctrl.readRequest = none := by
    rw [← pre.actual]
    exact before.history.read
  have viewEq := congrArg (fun d => DmaRun.adminView (DmaRun.post d cmd)) same
  have progress : DmaRun.Progress (DmaRun.post x.nic.dev cmd) (DmaRun.post z.nic.dev cmd) :=
    ⟨read,fun _ _ => viewEq⟩
  have now := DmaRun.progress_pending progress pending (tail := cmd.index + 1) rfl
  have next := pre.issue hb before now (data.frame inputs) value edge slot
  obtain ⟨_,receiver⟩ := pre.receiver
  have down := flagAfter receiver.scheduled.dma edge slot (by rw [← pre.actual]; exact issued.2.2.1)
  refine ⟨next,down,?_⟩
  cases cmd with
  | sq => exact ⟨i,pre.earlier,Nat.lt_succ_self _,issued⟩
  | cq => exact (previous rfl).later (Nat.le.step le)

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
