import Harness.Proofs.WorkRename.Spec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkRename

theorem sampleBuffer : SampleBuffer := by
  intro r j p s a bs here area
  exact ProcessTools.buffer_iff (s := {s with GPR := (r.state j).cpu.GPR})
    here.project here.maps area

end JobChannel.HTTPS.Agent.WorkRename
