import Harness.Proofs.ProcessDisclosureFirst
import Harness.Proofs.ProcessToolsChild

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ProcessTools Harness.Spec.Runtime
open Kernel.Spec.Guarantees.ProcessView (User Registers)
open Kernel.Spec.Guarantees.ProcessView.Images (CopiedWindow)

variable {r : KernelRun} {k n j l : Nat} {p : Fin 16} {s u : CPU}

def ForkView (r : KernelRun) (i : Nat) (q : Fin 16) (a : Nat) : Prop :=
  Registers r.state i a ∧ (r.state a).cpu.GPR[0] = 0 ∧
    CopiedWindow (r.state i) (r.state a) 1 q

structure ParentAtFork (r : KernelRun) (j : Nat) (s : CPU) : Prop where
  here : At r j 1 s
  maps : Mappings (r.state j) 1
  ready : ReadyToStep s
  code : Loaded s.external
  returnPC : (r.state (j+1)).cpu.GPR[1] = pcAt 0x1c58
  stack : Area (gpr s 5 + (-0x30#64)) 4
  reader : memLoad s.external (gpr s 5 + (-0x30#64)) 32 = 2

theorem ParentAtFork.first (parent : ParentAtFork r j s)
    (pv : ToolsView r k n)
    (lo : k ≤ j) (before : User r.state j 1) (lt : j < l) (hi : l ≤ k+n)
    (user : User r.state l p) (child : ForkView r j p l) :
    Mappings (r.state l) p ∧ At r l p (childGuest s r l) ∧
      ForkReturn (childGuest s r l) ∧ gpr (childGuest s r l) 5 = gpr s 5 := by
  obtain ⟨regs,zero,copy⟩ := child
  have backed := pv.backed 1 j lo (by omega) before
  obtain ⟨maps,ram⟩ := ProcessTools.copied parent.here parent.maps backed copy
  have atChild : At r l p (childGuest s r l) :=
    ⟨user.1,pv.root p l (by omega) hi user,rfl,rfl,ram⟩
  have bp : gpr (childGuest s r l) 5 = gpr s 5 := by
    change (r.state l).cpu.GPR[5] = s.GPR[5]
    rw [regs.gpr 5 (by decide) (by decide),parent.here.regs]
    rfl
  have ready : ReadyToStep (childGuest s r l) := parent.ready.of_fixedPart rfl rfl
  refine ⟨maps,atChild,⟨ready,parent.code,regs.ip.trans parent.returnPC,zero,?_,?_⟩,bp⟩
  · rw [bp]
    exact parent.stack
  · rw [bp]
    exact parent.reader

theorem ForkReturn.replace (start : ForkReturn s) (ready : ReadyToStep u)
    (mem : u.external = s.external) (ip : u.RIP = s.RIP) (regs : u.GPR = s.GPR) :
    ForkReturn u := by
  have bp : gpr u 5 = gpr s 5 := by change u.GPR[5] = s.GPR[5]; rw [regs]
  have zero : gpr u 0 = gpr s 0 := by change u.GPR[0] = s.GPR[0]; rw [regs]
  refine ⟨ready,mem.symm ▸ start.code,ip.trans start.ip,zero.trans start.child,?_,?_⟩
  · rw [bp]
    exact start.stack
  · rw [mem,bp]
    exact start.reader

end Harness.Proofs.ProcessDisclosure.Capture
