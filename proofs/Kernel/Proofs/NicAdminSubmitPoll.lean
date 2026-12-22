import Kernel.Proofs.NicAdminSubmitLaunch
import Kernel.Proofs.DmaRunPollBell
import Kernel.Proofs.NetRunRxPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions FlowCert Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i k j h : Nat} {o : StepObs} {cmd : ByteArray} {m : Ram}

def PollEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t a c obs => NicExec.Guarded w e sig t a c obs ∨ LoadCheck w e sig t a c obs

theorem PollEdge.pre (chk : PollEdge w e sig k x y o) : PreAq w e sig k x y o :=
  chk.imp id Or.inr

theorem PollEdge.cpu (chk : PollEdge w e sig k x y o) :
    ∃ r, retiredMemory e (raiseSignal (sig k) x) = some r ∧
      Frame x.nic.cfg.writable x.cpu.external r := by
  rcases chk with g | pause | ⟨_,_,hit⟩
  · exact g.1.retired
  · exact pause.quiet.retired
  · exact ⟨_,hit.retired,.refl _⟩

theorem PollEdge.acq (chk : PollEdge w e sig k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) : DmaRun.AcqCheck e sig k x y o := by
  obtain ⟨r,ret,fr⟩ := chk.cpu
  refine ⟨by simp [chk.pre.live.quiet.2.2],r,ret,fr.mono ?_⟩
  rintro p (hp | hp)
  · left
    rwa [dma]
  · exact .inr (hp.bar x.nic.cfg)

theorem pollSpan (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (PollEdge w e sig) k x j y) :
    Span e sig (DmaRun.AcqCheck e sig) k x j y := by
  refine (path.fold (fun l a => a.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    Span e sig (DmaRun.AcqCheck e sig) k x l a) ⟨dma,.zero _ _⟩ ?_).2
  rintro l a c obs ⟨pinning,rest⟩ edge chk
  exact ⟨by rw [edge.timing.2.2.1,pinning],rest.snoc edge (chk.acq pinning)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem wireRequest (hh : h < 13) (bytes : AqBytes m h (wire h cmd)) :
    DmaRun.ReadId h m := by
  intro data read
  have bound : h < 32 := by omega
  rw [bytes.read bound] at read
  cases Option.some.inj read
  exact wire_id bound cmd

omit [Kernel.Proofs.NetworkConfig] in
private theorem bellCapture {cfg : Ena.Config} {d : Ena.Device} {m : Ram} {v : UInt32}
    (bar : barEvents cfg m = [⟨Reg.aqDb,v⟩]) :
    (DmaRun.captureStep cfg d m).nic.adminHead = d.adminHead ∧
    (DmaRun.captureStep cfg d m).nic.ctrl.failed = d.ctrl.failed := by
  simp only [DmaRun.captureStep,bar,List.foldl_cons,List.foldl_nil]
  let a := setReg (beginStep cfg d m) Reg.aqDb sentinel.toNat
  have same : a.nic = d := (Service.Shadow.write (beginStep cfg d m) (off := Reg.aqDb) (by decide) _).1
  have cases : handle (beginStep cfg d m) ⟨Reg.aqDb,v⟩ = a ∨
      handle (beginStep cfg d m) ⟨Reg.aqDb,v⟩ =
        withCtrl a {a.nic.ctrl with adminTail := some v.toNat} := by
    simp only [handle,show (Reg.aqDb == Reg.devCtl) = false by decide,
      show (Reg.aqDb == Reg.mmioRead) = false by decide,beq_self_eq_true,
      Bool.false_eq_true,ite_false,ite_true]
    repeat' split
    all_goals first | exact .inl rfl | exact .inr rfl
  have hd : a.nic.adminHead = d.adminHead := congrArg Ena.Device.adminHead same
  have fd : a.nic.ctrl.failed = d.ctrl.failed := congrArg (fun d => d.ctrl.failed) same
  rcases cases with eq | eq <;> rw [eq]
  · exact ⟨hd,fd⟩
  · exact ⟨hd,fd⟩

theorem Fired.polling (f : Fired w e sig h cmd i b k x y o)
    (small : h < 13) (head : b.nic.dev.adminHead = h) (clean : b.nic.dev.ctrl.failed = false)
    (free : b.nic.dev.ctrl.adminTail = none)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (marker : DmaRun.Marker h b.cpu.external)
    (pre : DmaRun.PollReady b.nic.cfg b.nic.dev b.cpu.external)
    (capture : DmaRun.PollReady x.nic.cfg
      (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).nic
      (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).ram) : DmaRun.Polling h y := by
  have dma := f.issued.before.dma
  have old : b.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [← f.cfg,dma]
  have pauses := pollSpan (w := w) old (f.pauses.map fun _ _ _ _ _ g => .inl g)
  obtain ⟨same,acq,_⟩ := DmaRun.acq_through old free pauses pre
  have ar : NicBar.AdminRegs x.nic.cfg (sentRam x h) := by
    rw [f.cfg]
    exact (regs.frame f.bar).keep (sentRam.config x h)
  obtain ⟨ev,config,devEq,mem⟩ := DmaRun.poll_result f.issued.edge f.retired
  have bar : barEvents x.nic.cfg (sentRam x h) = [⟨Reg.aqDb,(h+1).toUInt32⟩] := ev.trans f.event
  have safe : ∀ u ∈ barEvents x.nic.cfg (sentRam x h), u.offset ≠ Reg.devCtl := by
    rw [bar]
    intro u hit
    rw [List.mem_singleton.mp hit]
    exact show Reg.aqDb ≠ Reg.devCtl by decide
  obtain ⟨targets,ready⟩ := capture.service dma (e.nicInput x.stepNum) (e.rxFrames x.stepNum) safe
  have door : DmaRun.Doors x.nic.cfg x.nic.dev (sentRam x h)
      (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).nic := rfl
  have step := DmaRun.acq_service dma (e.nicInput x.stepNum) (e.rxFrames x.stepNum) door safe targets
  dsimp only at step ready
  rw [← devEq,← mem] at step ready
  rw [← config] at ready
  obtain ⟨capHead,capFailed⟩ := bellCapture (d := x.nic.dev) bar
  have req := wireRequest small f.wireBytes
  have start : DmaRun.Poll h (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).nic (sentRam x h) :=
    .inl ⟨capHead.trans ((congrArg Ena.Device.adminHead same).trans head),
      capFailed.trans ((congrArg (fun d => d.ctrl.failed) same).trans clean),
      marker.frame (acq.trans (DmaRun.bar_acq x.cpu.external (off := Reg.aqDb) (by decide) (BitVec.ofNat 32 (h+1))))⟩
  exact ⟨by rw [f.issued.edge.timing.2.2.1,dma],small,
    req.frame (DmaRun.inputs_edge dma f.issued.edge f.retired targets),
    start.step step small req ar capture.single,ready⟩

theorem sampleOwner (p : DmaRun.Polling h x)
    (out : LoadResult w e sig 0x209e50 (read8X 0x41 0 (.sib 12 none 0 .none)) k x j y)
    (addr : (view x).ea (.sib 12 none 0 .none) 5 = bump (slot h) + 3) :
    DmaRun.Polling h y ∧ ((view y).regs[0] ≠ 0 → DmaRun.Answer h y.nic.dev y.cpu.external) := by
  obtain ⟨l,a,obs,_,path,mt,_,wit⟩ := out.last
  have prior := p.through (pollSpan (w := w) p.dma
    (path.map fun _ _ _ _ _ irq => .inr (.inl irq)))
  have hit : PollEdge w e sig l a y obs := .inr (.inr ⟨_,_,wit⟩)
  have chk := hit.acq prior.dma
  refine ⟨prior.edge wit.edge chk,?_⟩
  intro nonzero
  have regs : (view y).regs = Vector.set (view a).regs 0
      ((memLoad a.cpu.external ((view a).ea (.sib 12 none 0 .none) 5) 8).setWidth 64) :=
    wit.result.regs
  rw [SlotModel.NetRun.Rx.sameAddress mt,addr] at regs
  have ans := prior.poll.hit (by
    intro zero
    rw [regs,Vector.getElem_set_self,zero] at nonzero
    exact nonzero rfl)
  exact (ans.step (prior.ready.step prior.dma wit.edge chk wit.retired).1).1

end Kernel.Proofs.Direct.NicAdmin.Submit
