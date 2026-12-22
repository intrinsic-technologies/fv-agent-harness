import Kernel.Proofs.FlowCertEventControl
import Kernel.Proofs.DmaRunServiceTargets

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def AdminInput (p : Addr) : Prop :=
  Window 0x1601000 2048 p ∨ Window 0x1609000 512 p ∨ Window 0x1608000 196 p

def AdminMemory (p : Addr) : Prop :=
  AdminInput p ∨ Window enaAcqBase 2048 p ∨ NicBar.ConfigBytes p

abbrev AdminRx (d : Ena.Device) : Prop :=
  (d.ctrl.rxPool = [] ∧ d.ctrl.pendingRx = none) ∨ RxPost.Programmed d

structure AdminQuiet (x : PlatformState) : Prop where
  dma : x.nic.cfg.dma = c6iMetalLayout.nicDma
  idle : DmaRun.BootIdle x.nic.dev
  aenq : NicBar.AenqRegs x.nic.cfg x.cpu.external
  rx : AdminRx x.nic.dev

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device}

private theorem adminRepair (s : Kernel.Proofs.Checked.Ena.Step cfg m) (off : Nat)
    (allowed : off + 4 ≤ 0x10 ∨ (off = 0x30 ∨ off = 0x58)) :
    Frame AdminMemory s.ram (Service.Shadow.repair s off).ram := by
  have bound : off + 4 ≤ barSize := by
    change off + 4 ≤ 0x2000
    omega
  unfold Service.Shadow.repair
  split
  · exact .refl _
  rw [(Service.Shadow.write _ bound _).2,Service.bar_base]
  change Frame AdminMemory _ (put _ (0xa8000000 + off) 4 _)
  apply Frame.block _ _ _ _ (by omega)
  intro p hp
  unfold AdminMemory AdminInput NicBar.ConfigBytes Window enaAcqBase enaDmaBase at hp
  omega

private theorem adminFinish (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (rx : AdminRx s.nic) :
    AdminRx (finishRx s i).nic ∧ Frame AdminMemory s.ram (finishRx s i).ram := by
  rcases rx with empty | posted
  · have same : finishRx s i = s := by simp only [finishRx,empty.2]
    rw [same]
    exact ⟨.inl empty,.refl _⟩
  refine ⟨.inr (RxPost.Programmed.finish s posted i),?_⟩
  apply (DmaRun.deferred_writes s i (fun _ q _ h => posted.queue q h)).frame
  intro p hit hp
  unfold AdminMemory AdminInput NicBar.ConfigBytes Window enaAcqBase enaDmaBase at hp
  omega

theorem quietAdminIo (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (quiet : barEvents cfg m = [])
    (idle : DmaRun.BootIdle d) (aenq : NicBar.AenqRegs cfg m) (rx : AdminRx d) :
    let io := applyBar0Writes cfg d m i
    DmaRun.BootIdle io.nic ∧ AdminRx io.nic ∧ Frame AdminMemory m io.ram := by
  let s := beginStep cfg d m
  let ctl := serviceControl s i
  let received := finishRx ctl i
  let offs := [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]
  let fixed := offs.foldl Service.Shadow.repair received
  obtain ⟨same,fr⟩ := idleControl s i dma idle aenq
  have ctlIdle : DmaRun.BootIdle ctl.nic := by
    rw [show ctl.nic = _ from same]
    exact ⟨idle.read,idle.admin,idle.tail,idle.pending⟩
  have ctlRx : AdminRx ctl.nic := by
    rw [show ctl.nic = _ from same]
    exact rx.elim (fun empty => .inl empty) (fun posted => .inr (posted.keep rfl rfl))
  have front : Frame AdminMemory m ctl.ram := by
    apply fr.mono
    intro p hp hit
    unfold AdminMemory AdminInput NicBar.ConfigBytes Window enaAcqBase enaDmaBase at hp
    unfold NicBar.EventPage Window at hit
    omega
  obtain ⟨recv,next⟩ := adminFinish ctl i ctlRx
  have repairs : Frame AdminMemory received.ram fixed.ram := by
    let a := Service.Shadow.repair received Reg.ver
    let b := Service.Shadow.repair a Reg.ctrlVer
    let c := Service.Shadow.repair b Reg.caps
    let f := Service.Shadow.repair c Reg.devSts
    exact ((((adminRepair received Reg.ver (by decide)).trans
      (adminRepair a Reg.ctrlVer (by decide))).trans (adminRepair b Reg.caps (by decide))).trans
      (adminRepair c Reg.devSts (by decide))).trans (adminRepair f Reg.acqTail (by decide))
  have nic : fixed.nic = received.nic := (DmaRun.repaired received offs).1
  have ready : DmaRun.BootIdle fixed.nic := by
    rw [nic]
    exact ctlIdle.frame (DmaRun.finish_receive ctl i).dev
  have tx : serviceTx fixed i = fixed := by
    simp only [serviceTx,ready.tail,completeTx,ready.pending]
  dsimp only [applyBar0Writes]
  rw [quiet]
  change DmaRun.BootIdle (serviceTx fixed i).nic ∧ AdminRx (serviceTx fixed i).nic ∧
    Frame AdminMemory m (serviceTx fixed i).ram
  rw [tx,nic]
  exact ⟨ctlIdle.frame (DmaRun.finish_receive ctl i).dev,recv,(front.trans next).trans repairs⟩

end Kernel.Proofs.Direct.FlowCert
