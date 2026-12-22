import Kernel.Proofs.ProcessLaunchLoader
import Kernel.Proofs.ProcessLaunchFirstWindows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold KeyHandoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

namespace Program
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j k : Nat}

theorem offline (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y) :
    AdminReported w e sig b i x false j y := by
  obtain ⟨_,_,_,_,_,_,_,exit⟩ := out.caller
  obtain ⟨mac,hist,_⟩ := reportMac hb out
  have cur := out.reset.post.2.2.2.2.1
  have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
    (cur.beforeTx hb) out.device
  have dev := (DmaRun.BootDevice.offline init).report hb exit.done
  have cpu := out.path.fold (fun _ v => WipeCpu b.cpu v.cpu) (resetCpu hb out.reset)
    (fun _ _ _ _ prev _ step => prev.trans (LoaderBoundary.reportCpu step.1))
  exact ⟨out.caller,out.path,out.strings.ready out.reset.post.strings,out.before,out.tables,
    mac,hist,dev,cpu,offlineStage hb out⟩

theorem bootPlan (hb : Booted pin w e b) (sig : SignalSchedule) :
    Resume.Plan e sig (Assembly.Tick w e sig b) 0 b (AtFirst w e sig b) := by
  apply (BootPair.resetPlan hb sig).bind
  intro i x reset
  rcases reset.cases with ⟨_,_,start⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · apply (reset.armedTick hb start).plan.bind
    intro j y armed
    apply (adminPath hb sig armed).bind
    rintro _ _ ⟨up,entry,cpu,stage⟩
    exact (entry.run hb cpu stage).bind (fromReport hb)
  · apply (reset.offline hb report.pc).bind
    exact fun out => fromReport hb (offline hb out)

theorem checkedFirst (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    Images w (traceWith e sig b k).cpu.external := by
  obtain ⟨_,_,path,_,atUser,images⟩ := before_user (b := b) (bootPlan hb sig).toPrefix
    rfl covered_zero (fun step => step.kernel) (Nat.zero_le k) first.1
  obtain rfl := atUser.unique first
  rw [(path.traced (b₀ := b) rfl covered_zero).2.1]
  exact images

end Program

theorem firstImages : FirstImages := by
  intro w e sig b k boot first
  obtain ⟨checked,_,same⟩ := chosen boot first
  rw [same k (Nat.le_refl k)]
  exact Program.checkedFirst boot checked

theorem firstWindows : FirstWindows := windowsOfImages firstImages

theorem firstLoaded : FirstLoaded := loadedOfImages firstImages

end Kernel.Proofs.Direct.ProcessLaunch
