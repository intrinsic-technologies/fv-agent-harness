import Kernel.Proofs.PortCodecPrivileged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c d : PlatformState} {o r : StepObs}

private theorem returnControl (trip : Nmi.LiveRoundTrip w e sig k b d c o r) :
    RunControl d := by
  refine ⟨?_,trip.paused.masked⟩
  intro _
  have ip : d.cpu.RIP = 0x207290 := trip.paused.rip
  rw [ip]
  unfold inText
  decide

theorem NicExec.Quiet.control (h : NicExec.Quiet w e sig k b c o) : RunControl b := by
  cases h with
  | issue site wit => exact ⟨fun _ => wit.ip.symm ▸ site.bytes.1,wit.ready.cpu.masked⟩
  | enter pre trip => exact ⟨fun _ => trip.paused.restore.text,pre.cpu.masked⟩
  | leave trip => exact returnControl trip

theorem NicBar.Checked.control (h : NicBar.Checked w e sig k b c o) : RunControl b := by
  rcases h with irq | ⟨_,_,_,store⟩
  · exact irq.quiet.control
  · obtain ⟨_,_,_,site,ip,_⟩ := store.site
    exact ⟨fun _ => ip.symm ▸ site.text,store.before.cpu.masked⟩

theorem FlowCert.Tracked.control (h : FlowCert.Tracked w e sig k b c o) : RunControl b := by
  cases h.evidence with
  | enter trip =>
    refine ⟨fun _ => trip.paused.restore.text,?_⟩
    have mask := trip.raised.masked
    cases eq : sig k with
    | none => rw [eq] at mask; exact mask
    | some s => rw [eq] at mask; cases s <;> exact mask
  | leave trip => exact returnControl trip
  | ordinary ready _ _ cert mt =>
    cases cert with
    | @issue _ _ _ pc _ site ip _ _ =>
      have atPc : b.cpu.RIP = pc := mt.pc.trans ip
      refine ⟨?_,ready.cpu.masked⟩
      intro _
      rw [atPc]
      exact site.elim (fun s => s.bytes.1) (fun s => s.bytes.1)

theorem NicExec.InitCheck.control (h : NicExec.InitCheck w e sig k b c o) : RunControl b :=
  h.elim (fun q => q.1.control) NicBar.Checked.control

theorem NicAdmin.ReadCheck.control (h : NicAdmin.ReadCheck w e sig k b c o) : RunControl b := by
  rcases h with cpu | dma | (irq | ⟨_,_,load⟩) | bar
  · exact cpu.1.control
  · exact dma.1.control
  · exact irq.quiet.control
  · exact ⟨fun _ => load.ip.symm ▸ load.site.bytes.1,load.before.cpu.masked⟩
  · exact bar.control

theorem NicExec.AdminCheck.control (h : NicExec.AdminCheck w e sig k b c o) : RunControl b :=
  h.elim (fun q => q.1.control) fun rest =>
    rest.elim NicBar.Checked.control fun q => q.1.control

theorem NicExec.StopStep.control (h : NicExec.StopStep w e sig k b c o) : RunControl b :=
  h.elim (fun q => q.1.control) NicBar.Checked.control

theorem NicExec.ShutdownStep.control (h : NicExec.ShutdownStep w e sig k b c o) : RunControl b :=
  h.elim NicExec.StopStep.control NicAdmin.ReadCheck.control

end Kernel.Proofs.Direct
