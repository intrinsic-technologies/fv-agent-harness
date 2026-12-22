import Harness.Proofs.ProcessToolsMov
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Program.ReadWrite.Store

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ToolsTrace
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked.Binary
open Kernel.Spec.Layout
open Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {a : Window.Home} {live : Window.Present} {s : Virtual.Cpu a live}
  {i n : Nat} {x : BitVec 64} {am : AddrMode} {d : BitVec 4}

theorem AccessibleBytes.read (h : AccessibleBytes s x n) : DataReadable s x n :=
  ⟨h.1,h.span,h.2⟩

theorem AccessibleBytes.write (h : AccessibleBytes s x n) : DataWritable s x n :=
  ⟨h.1,⟨h.span,h.2⟩,h.span⟩

private def matchesMove (z : Nat × Move) : Bool :=
  match z.2, operandAt z.1 with
  | .load _ am, .data m len n | .store _ am, .data m len n =>
    decide (m = am ∧ len = movLoadLen am ∧ n = 8)
  | _, _ => false

private theorem loadOperand (site : (i,Move.load d am) ∈ loadSites) :
    operandAt i = .data am (movLoadLen am) 8 := by
  have all : loadSites.all matchesMove = true := by kernel_rfl
  have h := List.all_eq_true.mp all _ site
  cases e : operandAt i <;> simp [matchesMove,e] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

private theorem storeOperand (site : (i,Move.store d am) ∈ storeSites) :
    operandAt i = .data am (movLoadLen am) 8 := by
  have all : storeSites.all matchesMove = true := by kernel_rfl
  have h := List.all_eq_true.mp all _ site
  cases e : operandAt i <;> simp [matchesMove,e] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

theorem loadPre (site : (i,Move.load d am) ∈ loadSites)
    (ip : s.RIP = pcAt i) (access : Access i s) :
    DataLoadPre s.RIP (fun t => am.addr t (offsetBy s.RIP (movLoadLen am))) 8 s := by
  rw [Access,loadOperand site] at access
  refine ⟨rfl,?_⟩
  rw [ip]
  exact AccessibleBytes.read access

theorem storePre (site : (i,Move.store d am) ∈ storeSites)
    (ip : s.RIP = pcAt i) (access : Access i s) :
    DataStorePre s.RIP (fun t => am.addr t (offsetBy s.RIP (movLoadLen am))) 8 s := by
  rw [Access,storeOperand site] at access
  refine ⟨rfl,?_⟩
  rw [ip]
  exact AccessibleBytes.write access

end JobChannel.HTTPS.Agent.ToolsTrace
