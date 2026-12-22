import Kernel.Proofs.FlowCertAdminQuiet
import Kernel.Proofs.RunServiceAsync
import Kernel.Proofs.RunServiceRxEmpty
import Kernel.Proofs.Device

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {cfg : Ena.Config} {d : Ena.Device} {m : Ram} {x : PlatformState}

theorem quietAdminAsync (cfg : Ena.Config) (d : Ena.Device) (m : Ram)
    (f : Option ByteArray) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (idle : DmaRun.BootIdle d) (rx : AdminRx d) :
    let out := deliverAsyncRx cfg d m f i
    DmaRun.BootIdle out.nic ∧ AdminRx out.nic ∧ Frame AdminMemory m out.ram := by
  rcases rx with empty | posted
  · rw [rx_empty_async empty.1]
    exact ⟨idle,.inl empty,.refl _⟩
  let out := deliverAsyncRx cfg d m f i
  have same := (RunService.async cfg d m f i).other
  have next : DmaRun.BootIdle out.nic :=
    ⟨(congrArg (fun a => a.ctrl.readRequest) same).trans idle.read,
     (congrArg (fun a => a.ctrl.adminTail) same).trans idle.admin,
     (congrArg (fun a => a.ctrl.txTail) same).trans idle.tail,
     (congrArg (fun a => a.ctrl.txPending) same).trans idle.pending⟩
  refine ⟨next,.inr (posted.async cfg m f i),?_⟩
  apply DmaRun.JournalAway.step (s := out)
  intro w hw hp
  have bounds := DmaRun.async_writes (m := m) (f := f) (i := i) dma (posted.targets dma) hw
  unfold AdminMemory AdminInput NicBar.ConfigBytes Window enaAcqBase enaDmaBase at hp
  omega

theorem AdminQuiet.raise (pre : AdminQuiet x) (s : Option AsyncSignal) :
    AdminQuiet (raiseSignal s x) := by
  rcases s with _ | (_ | _) <;> exact ⟨pre.dma,pre.idle,pre.aenq,pre.rx⟩

theorem AdminQuiet.service (pre : AdminQuiet x) (e : PlatformEnv) (t : BusCpu)
    (quiet : barEvents x.nic.cfg t.external.ram = [])
    (bar : Frame NicBar.ConfigBytes x.cpu.external t.external.ram) :
    let y := (complete e x t).1
    AdminQuiet y ∧ Frame AdminMemory t.external.ram y.cpu.external := by
  let i := e.nicInput x.stepNum
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram i
  have regs := pre.aenq.keep bar
  obtain ⟨idle,rx,front⟩ := quietAdminIo x.nic.cfg x.nic.dev t.external.ram i
    pre.dma quiet pre.idle regs pre.rx
  obtain ⟨post,after,last⟩ := quietAdminAsync x.nic.cfg io.nic io.ram (e.rxFrames x.stepNum)
    i pre.dma idle rx
  have kept := front.trans last
  exact ⟨⟨pre.dma,post,regs.keep (kept.mono (fun _ hp => .inr (.inr hp))),after⟩,kept⟩

end Kernel.Proofs.Direct.FlowCert
