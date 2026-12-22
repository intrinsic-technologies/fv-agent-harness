import Harness.Proofs.Controller.Owner
import Harness.Spec.Agent.ControllerConfig

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
namespace JobChannel.Controller

open _root_.JobChannel.Harness

theorem fixed (ed : Edition) : Provider.Fixed (owner ed) schema := by
  refine ⟨?_,⟨_,rfl⟩,?_,?_⟩
  · change (owner .primeCounting).tools = schema.encode
    simp only [schema,Provider.Value.encode,tool,Provider.Value.render,
      List.map_cons,List.map_nil]
    decide +kernel
  · simp only [schema,Provider.Value.simple,tool,Provider.Value.render,List.map_cons,List.map_nil]
    decide +kernel
  · simp only [schema,tool,Provider.Value.checked,List.all_cons,List.all_nil,
      List.map_cons,List.map_nil]
    decide +kernel

end JobChannel.Controller
