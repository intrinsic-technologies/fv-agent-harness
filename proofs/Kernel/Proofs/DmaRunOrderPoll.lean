import Kernel.Proofs.DmaRunOrderStep
import Kernel.Proofs.DmaRunPollBell

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open NetRun.Destroy (Bytes Pending)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {o : StepObs} {k j : Nat} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
private theorem order_issue (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (edge : Edge e sig k x y o) (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (events : o.mmioWrites = [bell .sq]) (idle : x.nic.dev.resetting = false)
    (empty : x.nic.dev.ctrl.adminTail = none) (head : x.nic.dev.adminHead = 11)
    (data : NetRun.Destroy.Bytes .sq m) (current : LivePoll x.nic.cfg x.nic.dev m) (old : Ordered x.nic.dev) :
    Ordered y.nic.dev ∧ NetRun.Destroy.Bytes .sq y.cpu.external := by
  obtain ⟨observed,_,dev,mem⟩ := poll_result edge ret
  have captured := observed.trans events
  have safe : ∀ u ∈ barEvents x.nic.cfg m, u.offset ≠ Reg.devCtl := by
    rw [captured]
    intro u hit
    rw [List.mem_singleton.mp hit]
    exact show Reg.aqDb ≠ Reg.devCtl by decide
  let a := captureStep x.nic.cfg x.nic.dev m
  have issued : Ordered a.nic ∧ a.nic.adminHead = 11 ∧ LivePoll x.nic.cfg a.nic m := by
    simp only [a,captureStep,captured,List.foldl_cons,List.foldl_nil]
    cases condition : x.nic.dev.ctrl.wedged with
    | false =>
      rw [admin_handle (beginStep x.nic.cfg x.nic.dev m) .sq idle empty condition]
      exact ⟨old,head,current.issued head data⟩
    | true =>
      rw [admin_wedged (beginStep x.nic.cfg x.nic.dev m) .sq condition]
      exact ⟨old,head,current⟩
  have active : LivePoll x.nic.cfg a.nic a.ram :=
    issued.2.2.frame (capture_inputs x.nic.cfg x.nic.dev m).2 (EgressRun.capture_config _ safe)
  let i := e.nicInput x.stepNum
  let f := e.rxFrames x.stepNum
  have targets := (active.service (d := x.nic.dev) dma i f safe).1
  have st : AcqStep a.nic m y.nic.dev y.cpu.external := by
    rw [dev,mem]
    exact AcqStep.captured dma i f rfl safe targets
  exact ⟨st.ordered issued.1 (fun _ => issued.2.1) issued.2.2.single data current.program.admin,
    data.frame (inputs_edge dma edge ret targets)⟩

theorem Bell.ordered (run : Bell w e sig 0x209e16 Reg.aqDb 0 k x j y)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (DestroyCommand.sq.index + 1))
    (empty : x.nic.dev.ctrl.adminTail = none) (ready : Pending .sq (post x.nic.dev .sq))
    (data : NetRun.Destroy.Bytes .sq x.cpu.external)
    (current : LivePoll x.nic.cfg x.nic.dev x.cpu.external) (old : Ordered x.nic.dev) :
    Ordered y.nic.dev ∧ NetRun.Destroy.Bytes .sq y.cpu.external := by
  obtain ⟨l,z,o,rfl,path,mt,edge,slot⟩ := run.last
  have pre := path.map (Q := AcqCheck e sig) fun _ _ _ _ _ q => AcqCheck.replayed q.1
  obtain ⟨same,_,inputs⟩ := acq_through dma empty pre (.live current)
  obtain ⟨pin',now⟩ := current.through dma pre
  have val : (NicBar.Source.reg 0).value (view z) = BitVec.ofNat 32 (DestroyCommand.sq.index + 1) := by
    simp only [NicBar.Source.value,View.reg,mt.regs]
    exact tail
  have events : o.mmioWrites = [bell .sq] := by
    rw [slot.trigger (by decide),val]
    rfl
  let v := (NicBar.Source.reg 0).value (view z)
  have written := NetRun.bar_preserves (m := z.cpu.external)
    (by decide : Reg.aqDb + 4 ≤ 0x2000) v
  have config := NicBar.control_store z.cpu.external v
    (EgressRun.trigger_other (by decide : Reg.aqDb ∈ triggers))
  have prior := now.frame written (config.mono fun _ hp => .inl hp)
  have reset := congrArg Ena.Device.resetting same
  have head := congrArg Ena.Device.adminHead same
  have eq := congrArg (fun d => d.ctrl.adminTail) same
  exact order_issue pin' edge slot.ram events (reset.trans ready.idle) (eq.trans empty)
    (head.trans ready.head) (data.frame (inputs.trans written)) prior (old.view same)

omit [Kernel.Proofs.NetworkConfig] in
theorem Polling.ordered (p : Polling 11 x)
    (old : Ordered x.nic.dev ∧ NetRun.Destroy.Bytes .sq x.cpu.external)
    (path : Span e sig (AcqCheck e sig) k x j y) : Ordered y.nic.dev := by
  have next := path.fold (fun _ a => Polling 11 a ∧ Ordered a.nic.dev ∧ NetRun.Destroy.Bytes .sq a.cpu.external)
    ⟨p,old⟩ (by
      rintro l a z obs ⟨cur,before,data⟩ edge chk
      obtain ⟨_,ret,_⟩ := chk.2
      obtain ⟨fr,regs⟩ := chk.cpu ret
      obtain ⟨st,inputs,_⟩ := cur.ready.step cur.dma edge chk ret
      have bytes := data.frame (fr.mono input_dma)
      have head : a.nic.dev.ctrl.adminTail ≠ none → a.nic.dev.adminHead = 11 := by
        intro pending
        rcases cur.poll with ⟨head,_⟩ | ⟨_,answer⟩
        · exact head
        · exact (pending answer.tail).elim
      exact ⟨cur.edge edge chk,
        st.ordered before head cur.ready.single bytes (cur.ready.admin.keep regs),
        bytes.frame inputs⟩)
  exact next.2.1

end Kernel.Proofs.Direct.DmaRun
