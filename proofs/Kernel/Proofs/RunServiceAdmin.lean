import Kernel.Proofs.RunServiceControlSafe

namespace Kernel.Proofs.Direct.RunService.Stable
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}

private def Reply (s : Kernel.Proofs.Checked.Ena.Step cfg m) (result : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) :=
  Stable s result.1

private theorem reply (a : Stable s t) (code : Nat) : Reply s (t,code) := a

private theorem effect {u : Kernel.Proofs.Checked.Ena.Step cfg m} (a : Stable s t)
    (h : CommandEffect t.nic u.nic) (mem : Frame RxRegion t.ram u.ram) : Stable s u :=
  a.trans ⟨fun _ eq _ => h.queue.trans eq,h.pool,h.pending,h.backlog,h.enabled,mem⟩

theorem command (a : Stable s t) (cmd : ByteArray) {out : Nat}
    (legal : Allowed cmd) (ids : RxId t.nic) : Stable s (adminCommand t cmd out).1 := by
  obtain ⟨post,ram⟩ := CommandEffect.command t out legal ids
  exact a.effect post (by rw [ram]; exact .refl _)

theorem control (a : Stable s t) (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (safe : ControlSafe t i) : Stable s (serviceControl t i) := by
  have h := safe.post.effect
  refine a.trans ⟨fun _ eq _ => h.queue.trans eq,h.pool,h.pending,h.backlog,h.enabled,?_⟩
  apply (DmaRun.control_writes t i dma safe.targets).frame
  intro p hit rx
  unfold DmaRun.ControlStore at hit
  unfold RxRegion at rx
  omega

end Kernel.Proofs.Direct.RunService.Stable
