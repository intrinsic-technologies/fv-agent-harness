import Harness.Proofs.WorkRename.GuardSpec
import Harness.Proofs.ProcessToolsFirstPath

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkRename
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ProcessTools Harness.Spec.Headline

theorem guards : Guards := by
  constructor
  · intro s t h
    obtain ⟨b,a,setup,call,run⟩ := h.path
    have off : OffGate b := by
      rw [OffGate,setup.rip]
      decide
    exact ⟨(Path.late setup.route).join (.cons off call.trace (.late run.path)),
      by rw [OffGate,h.ip]; decide⟩
  · intro v u path
    exact Path.late path

end JobChannel.HTTPS.Agent.WorkRename
