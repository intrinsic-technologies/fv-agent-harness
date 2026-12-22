import Harness.Proofs.ProcessResultsFileLoop
import Harness.Proofs.ProcessWorkspaceSpec

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Harness.Proofs.ProcessWorkspace.WorkList

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent
open ToolsShared (CPU)
open ToolsEffects (body19ce)

def flag (s : CPU) : Word := gpr s 5 + 0xffffffffffffffc8

structure Traces : Prop where
  opening : ∀ {s : CPU}, Binary.Site body19ce s 0x1a2f →
    ∃ t, ToolsTrace.Cursor body19ce s t 0x1a42 ∧
      gpr t = setReg (setReg (setReg (setReg (setReg (gpr s)
        7 0x10002c0d0) 15 0) 0 4) 6 0) 2 0
  opened : ∀ {s : CPU}, Binary.Site body19ce s 0x1a44 → (gpr s 0).msb = false →
    ∃ t, ToolsTrace.Cursor body19ce s t 0x1a55 ∧
      gpr t = setReg (setReg (gpr s) 14 (gpr s 0)) 0 1
  denied : ∀ {s : CPU}, Binary.Site body19ce s 0x1a44 → (gpr s 0).msb = true →
    ∃ t, ToolsTrace.Cursor body19ce s t 0x1ec2 ∧ gpr t = setReg (gpr s) 14 (gpr s 0)
  save : ∀ {s : CPU}, Binary.Site body19ce s 0x1a55 → DataWritable s (flag s) 8 →
    ∃ t, ToolsTrace.PutBlock s t 0x1a59 (flag s) (gpr s 0)
  first : ∀ {s : CPU}, Binary.Site body19ce s 0x1a59 →
    ∃ t, ToolsTrace.Cursor body19ce s t 0x1a7a ∧
      gpr t = setReg (setReg (gpr s) 15 0x100040350) 13 0x10000c000
  again : ∀ {s : CPU}, Binary.Site body19ce s 0x1a70 →
    ∃ t, ToolsTrace.Cursor body19ce s t 0x1a7a ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 1 (gpr s 0))
  request : ∀ {s : CPU}, Binary.Site body19ce s 0x1a7a →
    ∃ t, ToolsTrace.Cursor body19ce s t 0x1a8a ∧
      gpr t = setReg (setReg (setReg (setReg (gpr s) 2 8192) 0 11) 7 (gpr s 14)) 6 (gpr s 15)
  failed : ∀ {s : CPU}, Binary.Site body19ce s 0x1a8c → (gpr s 0).msb = true →
    ∃ t, ToolsTrace.Cursor body19ce s t 0x1af0 ∧ gpr t = setReg (gpr s) 12 (gpr s 0)
  eof : ∀ {s : CPU}, Binary.Site body19ce s 0x1a8c → gpr s 0 = 0 →
    ∃ t, ToolsTrace.Cursor body19ce s t 0x1b05 ∧ gpr t = setReg (gpr s) 12 (gpr s 0)
  entries : ∀ {s : CPU}, Binary.Site body19ce s 0x1a8c →
    (gpr s 0).msb = false → gpr s 0 ≠ 0 →
    ∃ t, ToolsTrace.Cursor body19ce s t 0x1abb ∧
      gpr t = setReg (setReg (gpr s) 12 (gpr s 0)) 3 0
  clear : ∀ {s : CPU}, Binary.Site body19ce s 0x1aff → DataWritable s (flag s) 8 →
    ∃ u t, ToolsTrace.Cursor body19ce s u 0x1b01 ∧ gpr u = setReg (gpr s) 0 0 ∧
      ToolsTrace.PutBlock u t 0x1b05 (flag s) (0 : Word)
  close : ∀ {s : CPU}, Binary.Site body19ce s 0x1b05 →
    ∃ t, ToolsTrace.Cursor body19ce s t 0x1b17 ∧
      gpr t = setReg (setReg (gpr s) 0 5) 7 (gpr s 14)

def Listings (r : KernelRun) (k n : Nat) : Prop :=
  Command r k n .listDir

end Harness.Proofs.ProcessWorkspace.WorkList
