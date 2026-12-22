import Kernel.Proofs.DmaRunPolling
import Kernel.Proofs.DmaRunPollCheck
import Kernel.Proofs.DmaRunPollIssue
import Kernel.Proofs.DmaRunPollSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {k j : Nat} {c : DestroyCommand}

theorem Bell.admin_cut (run : Bell w e sig 0x209e16 Reg.aqDb 0 k x j y)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (c.index + 1))
    (empty : x.nic.dev.ctrl.adminTail = none) (ready : NetRun.Destroy.Pending c (post x.nic.dev c))
    (data : NetRun.Destroy.Bytes c x.cpu.external)
    (current : LivePoll x.nic.cfg x.nic.dev x.cpu.external) :
    y.nic.cfg.dma = c6iMetalLayout.nicDma ∧ ∃ (m : Ram) (a : Ena.Device),
      Frame AcqArea x.cpu.external m ∧ Frame InputByte x.cpu.external m ∧
      a.adminHead = c.index ∧ a.ctrl.failed = false ∧ LivePoll y.nic.cfg a m ∧
      AcqStep a m y.nic.dev y.cpu.external ∧ Frame InputByte m y.cpu.external ∧
      LivePoll y.nic.cfg y.nic.dev y.cpu.external := by
  obtain ⟨l,z,o,rfl,path,mt,edge,slot⟩ := run.last
  have pre := path.map (Q := AcqCheck e sig) fun _ _ _ _ _ q => AcqCheck.replayed q.1
  obtain ⟨same,acq,inputs⟩ := acq_through dma empty pre (.live current)
  obtain ⟨pin',now⟩ := current.through dma pre
  have val : (NicBar.Source.reg 0).value (view z) = BitVec.ofNat 32 (c.index + 1) := by
    simp only [NicBar.Source.value,View.reg,mt.regs]
    exact tail
  have events : o.mmioWrites = [bell c] := by
    rw [slot.trigger (by decide),val]
    cases c <;> rfl
  have eq := congrArg (fun d => d.ctrl.adminTail) same
  have reset := congrArg Ena.Device.resetting same
  have head := congrArg Ena.Device.adminHead same
  have clean := congrArg (fun d => d.ctrl.failed) same
  have bound : Reg.aqDb + 4 ≤ 0x2000 := by decide
  let v := (NicBar.Source.reg 0).value (view z)
  have written := NetRun.bar_preserves (m := z.cpu.external) bound v
  have config := NicBar.control_store z.cpu.external v
    (EgressRun.trigger_other (by decide : Reg.aqDb ∈ triggers))
  have prior := now.frame written (config.mono fun _ hp => .inl hp)
  have keep := inputs.trans written
  obtain ⟨a,index,ok,issued,st,fr,post⟩ :=
    acq_admin_edge pin' edge slot.ram events (reset.trans ready.idle) (eq.trans empty)
      (head.trans ready.head) (data.frame keep) prior
  exact ⟨by rw [edge.timing.2.2.1,pin'],_,a,acq.trans (bar_acq _ bound v),keep,
    index,ok.trans (clean.trans ready.clean),by rw [edge.timing.2.2.1]; exact issued,st,fr,post⟩

theorem Bell.poll (run : Bell w e sig 0x209e16 Reg.aqDb 0 k x j y)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (c.index + 1))
    (empty : x.nic.dev.ctrl.adminTail = none) (ready : NetRun.Destroy.Pending c (post x.nic.dev c))
    (data : NetRun.Destroy.Bytes c x.cpu.external) (clear : Marker c.index x.cpu.external)
    (current : LivePoll x.nic.cfg x.nic.dev x.cpu.external) :
    Polling c.index y := by
  obtain ⟨pin',m,a,acq,inputs,head,clean,issued,step,fr,after⟩ :=
    run.admin_cut dma tail empty ready data current
  have start : Poll c.index a m := .inl ⟨head,clean,clear.frame acq⟩
  have req := read_destroy (data.frame inputs)
  have small : c.index < 13 := by cases c <;> decide
  exact ⟨pin',small,req.frame fr,
    start.step step small req issued.program.admin issued.single,.live after⟩

end Kernel.Proofs.Direct.DmaRun
