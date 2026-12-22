import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessToolsJumps
import Harness.Proofs.ProcessSlotJump

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Execution
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Spec.Runtime
open Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def jumpTarget (i : Nat) : ToolsTrace.Jump → BitVec 64
  | .jcc8 _ disp => branchTarget (pcAt i) 2 (disp.signExtend 64)
  | .jcc32 _ disp => branchTarget (pcAt i) 6 (disp.signExtend 64)
  | .jmp8 disp => branchTarget (pcAt i) 2 (disp.signExtend 64)
  | .jmp32 disp => branchTarget (pcAt i) 5 (disp.signExtend 64)

theorem jumpSite_encoding {i : Nat} {op : ToolsTrace.Jump} {s : CPU}
    (site : ToolsTrace.JumpSite i op) (ip : s.RIP = pcAt i)
    (target : (jumpTarget i op).toNat < Virtual.ceiling) :
    JumpEncoding (liveIn i).getLsbD s (rawAt i) := by
  rw [site.raw]
  cases op with
  | jcc8 cc disp =>
    exact .jcc8 cc disp (site.tracked cc rfl) (fun _ => by rw [ip]; exact target)
  | jcc32 cc disp =>
    exact .jcc32 cc disp (site.tracked cc rfl) (fun _ => by rw [ip]; exact target)
  | jmp8 disp =>
    exact .jmp8 disp (by rw [ip]; exact target)
  | jmp32 disp =>
    exact .jmp32 disp (by rw [ip]; exact target)

theorem CertAt.jump {i : Nat} {op : ToolsTrace.Jump} (site : ToolsTrace.JumpSite i op)
    (target : (jumpTarget i op).toNat < Virtual.ceiling) : CertAt i :=
  CertAt.of (forms := jumpForm) jumpTransport fun _ _ ip _ =>
    ⟨(liveIn i).getLsbD, ⟨jumpSite_encoding site ip target, fun _ bit => bit⟩, site.keep⟩

def jumpEntries : List (Nat × ToolsTrace.Jump) :=
  ToolsTrace.jcc32Sites ++ (ToolsTrace.jcc8Sites ++ (ToolsTrace.jmp32Sites ++ ToolsTrace.jmp8Sites))

theorem jumpEntries_site {i : Nat} {op : ToolsTrace.Jump} (h : (i, op) ∈ jumpEntries) :
    ToolsTrace.JumpSite i op := by
  unfold jumpEntries at h
  rcases List.mem_append.mp h with h | h
  · exact ToolsTrace.jcc32_site h
  rcases List.mem_append.mp h with h | h
  · exact ToolsTrace.jcc8_site h
  rcases List.mem_append.mp h with h | h
  · exact ToolsTrace.jmp32_site h
  · exact ToolsTrace.jmp8_site h

theorem jumpEntries_target :
    jumpEntries.all (fun x => decide ((jumpTarget x.1 x.2).toNat < Virtual.ceiling)) = true := by
  kernel_rfl

theorem jumpEntries_cert {i : Nat} {op : ToolsTrace.Jump} (h : (i, op) ∈ jumpEntries) :
    CertAt i :=
  CertAt.jump (jumpEntries_site h)
    (of_decide_eq_true (List.all_eq_true.mp jumpEntries_target (i, op) h))

def jumpOffsets : List Nat := jumpEntries.map Prod.fst

theorem jumpOffsets_cert {i : Nat} (h : i ∈ jumpOffsets) : CertAt i := by
  unfold jumpOffsets at h
  obtain ⟨⟨j, op⟩, mem, eq⟩ := List.mem_map.mp h
  subst eq
  exact jumpEntries_cert mem

end JobChannel.HTTPS.Agent.ProcessTools.Certified
