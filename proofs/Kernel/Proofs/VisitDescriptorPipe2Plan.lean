import Kernel.Proofs.VisitDescriptorPipe2Seg

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (Pipe2Keep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Lean Meta Elab Command Term

private def freshNs := `Kernel.Proofs.Direct.RunGuardCold.Fresh
private def dstNs := `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh
private def pipeNs := `Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
private def pipeDst := `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2
private def xLocal := `Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2

private def table : List (Name × Name) := [
  (``SlotModel.StackCopy.SCert, ``SlotModel.StackCopy.SCertX),
  (``SlotModel.HighCert.ATrackTP, ``SlotModel.HighCert.ATrackS),
  (``SlotModel.SysTransition.ParkKeep, ``SlotModel.SysTransition.PhysKeep),
  (pipeNs ++ `accessK, xLocal ++ `accessK),
  (pipeNs ++ `accessFailK, xLocal ++ `accessFailK),
  (pipeNs ++ `epilogueK, xLocal ++ `epilogueK),
  (pipeNs ++ `copyReturnP, pipeDst ++ `copyReturnS)]

private def auxiliary (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof" || s.startsWith "_simp" || s.startsWith "_aux"
  | _ => false

private def target (env : Environment) (n : Name) : Option Name := Id.run do
  if auxiliary n then return none
  for (a, b) in table do
    if a == n && env.contains b then return some b
  let cands : List Name :=
    if freshNs.isPrefixOf n then [n.replacePrefix freshNs dstNs]
    else if pipeNs.isPrefixOf n then [n.replacePrefix pipeNs pipeDst]
    else []
  for c in cands do
    if env.contains c then return some c
  return none

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh
