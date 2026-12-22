import Harness.Proofs.ConsoleBootMetadata
import Harness.Spec.Platform.BootDevice
import Harness.Spec.Channel.HTTPS.Privacy
import Harness.Spec.Agent.Device

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

open Disclosure
variable {σ : Type} {r : KernelRun} {n k : Nat}
variable {d : Driver σ} {m : Monitor σ} {p : Pulse} {ps : List Pulse}

theorem Driver.length (d : Driver σ) (m : Monitor σ) (ps : List Pulse) :
    (d.play m ps).length = ps.length := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih => exact congrArg Nat.succ (ih _)

theorem quiet {a : Action σ} (sync : Synced m r n)
    (env : a.input = environment r.env m.bus.index)
    (cpu : ∀ mem, memory r.env (before r n) = some mem →
      Nic.Agree m.bus.cfg (r.state n).cpu.external mem)
    (empty : a.writes = []) (count : a.count = prints r.env (before r n)) :
    Driven a m.bus r n := by
  refine ⟨env,?_,count⟩
  intro u h x hit
  rw [empty,← sync.device.ram]
  exact (Nic.mask_agree _ _ x hit).trans (cpu u h x hit)

private theorem paint (o : StepObs) (ports : o.portReads = [] ∧ o.portWrites = []) :
    { visible o with uartWrites := o.uartWrites } = o := by
  cases o
  simp only at ports
  simp [visible,ports.1,ports.2]

theorem stepOK (kernel : Kernel) (r : KernelRun) (n : Nat) (covered : r.Covered (n+1)) :
    StepOK r n :=
  ⟨scheduled kernel r n covered, (kernel.step r n covered).ports, readsConfined kernel r n covered⟩

theorem Driven.tick {a : Action σ} (ok : StepOK r n) (mac : d.mac = r.world.deviceMac)
    (pref : d.report.Fits r (n+1)) (sync : Synced m r n)
    (h : Driven a m.bus r n) :
    Synced (d.update m a).1 r (n+1) ∧ (d.update m a).2 = r.obs n := by
  obtain ⟨bus,output⟩ := sync.device.raised.replay ok.retired ok.reads h.cpu
  have size := h.count.trans (prints_eq ok.retired)
  unfold Driver.update
  dsimp only
  rw [h.environment]
  refine ⟨⟨bus,?_⟩,?_⟩
  · simp only [sync.used,size,serial_next,List.length_append]
  · simp only [output,sync.used,size,mac,pref.next]
    exact paint _ ok.ports

end JobChannel.HTTPS.Agent.Device
