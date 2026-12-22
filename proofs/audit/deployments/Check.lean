import Harness.Proofs.DeploymentCheck

/-! Run the proved image recognizer on the complete files read from stdin. -/
namespace DeploymentAudit
open Harness.Proofs.DeploymentCheck Kernel.Spec.Guarantees JobChannel.HTTPS.Agent JobChannel.Controller
set_option autoImplicit false
set_option maxRecDepth 16384

private def flip (b : ByteArray) (i : Nat) : ByteArray := b.set! i (b[i]! ^^^ 1)

private def controls (b : Images) : IO Unit := do
  for bad in [
      { b with kernel := flip b.kernel (filterOffset + 6) },
      { b with kernel := flip b.kernel (filterOffset + 12) },
      { b with kernel := flip b.kernel (filterOffset + 22) },
      { b with service := flip b.service 0x2e47f },
      { b with service := flip b.service 0x2e480 },
      { b with service := flip b.service 0x2e486 },
      { b with service := flip b.service 0x2e48c },
      { b with service := flip b.service 0x2e490 },
      { b with service := flip b.service 0x2e494 },
      { b with service := flip b.service 0x2e496 },
      { b with service := flip b.service 0x2e498 },
      { b with service := flip b.service 0x28156 },
      { b with service := flip b.service 0x28800 },
      { b with service := flip b.service 0x2906d },
      { b with tools := flip b.tools 0 },
      { b with tools := flip b.tools 0xe000 }, -- first byte of the embedded compiler
      { b with tools := flip b.tools (0xe000 + 0x68320 - 1) },
      { b with controller := flip b.controller (b.controller.size - 1) }] do
    if accepts bad then throw (IO.userError "accepted a modified or inconsistent file")

/-- Python checks each file size before concatenation. The measured four-file
mode also checks independent hashes. For a prospective pair, complete the input
with the fixed tools and stock compact controller, then use the same recognizer. -/
def run (pair test : Bool) (layout : Option TaskLayout := none) : IO UInt32 := do
  let input ← (← IO.getStdin).readBinToEnd
  let k := Kernel.Spec.PinnedKernel.pinnedKernelBytes.size
  let s := k + Harness.Spec.Images.Service.count
  let t := s + ToolsElf.count
  let expected := if pair then s else t + Built.count .primeCounting
  -- For a custom deployment the task file follows the four complete images.
  if layout.isSome then
    if input.size ≤ expected ∨ input.size > expected + 682 then return 1
  else
    unless input.size == expected do return 1
  let tools := if pair then ToolsElf.image else input.extract s t
  let controller := if pair then Built.image .primeCounting else input.extract t expected
  let task := layout.map fun shape => (shape, input.extract expected input.size)
  let b : Images := ⟨input.extract 0 k, input.extract k s, tools, controller, task⟩
  unless accepts b do return 1
  if test then controls b
  return 0

end DeploymentAudit

def main (args : List String) : IO UInt32 :=
  match args with
  | [] => DeploymentAudit.run false false
  | ["--pair"] => DeploymentAudit.run true false
  | ["--self-test"] => DeploymentAudit.run false true
  | ["--task", "compact"] => DeploymentAudit.run false false (some .compact)
  | ["--task", "extended"] => DeploymentAudit.run false false (some .extended)
  | _ => pure 2
