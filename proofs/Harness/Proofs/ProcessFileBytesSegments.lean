import Harness.Proofs.ProcessFileBytesVector
import Harness.Spec.Channel.Harness.Workspace.Versions

namespace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessFileBytes
open Harness.Spec.Headline.ToolIO JobChannel.HTTPS.Agent
open JobChannel.Harness.Workspace (splice splice_byte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure VectorPrefix (x : PlatformState) (p : Slot) (o : Files.Description)
    (u : Files.Inode) (n : Nat) (out : List UInt8) : Prop where
  empty : n = 0 → out = Files.contents x.cpu.external u
  size : 0 < n → out.length = max (Files.size x.cpu.external u) (start x o u + n)
  copied : ∀ d, d < n → ∃ b, out[start x o u + d]? = some b ∧ VectorByte x p d b
  gap : 0 < n → ∀ k, Files.size x.cpu.external u ≤ k → k < start x o u → out[k]? = some 0

def VectorPayload : Prop :=
  ∀ (r : KernelRun) {i t p o u}, r.Covered t → nr r.state i = 3 →
    Call Kernel.Proofs.Direct.pin r.state p i → Files.Applied r.state i t →
    Files.File (r.state i) p (r.state i).cpu.GPR[7].toNat o u →
    0 < (r.state t).cpu.GPR[0].toInt →
    VectorPrefix (r.state i) p o u (r.state t).cpu.GPR[0].toNat (Files.contents (fsRam r t) u)

end Harness.Proofs.ProcessToolFiles
