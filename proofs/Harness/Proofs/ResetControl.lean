import Harness.Proofs.ResetData

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

variable {entry : Nat}

def ownerWord (m : Ram) := memLoad m 0x20d1f8 32
def currentWord (m : Ram) := memLoad m 0x20d1f0 32
def slotWord (s : Fin 16) := (num s.val).setWidth 32

def resetOwner (v : BitVec 32) (s : Fin 16) :=
  if v = slotWord s then 0xffffffff else v

def ResetControlMask (s : Fin 16) (x : Word) :=
  RangeMask (fieldAt s 716) 4 x ∨ RangeMask 0x20d1f8 4 x

theorem cmpDifferent {n : Nat} (x y : BitVec n) :
    condHolds 5 (cmpSpec x y) = decide (x ≠ y) := by
  rw [condHolds_5,cmpSpec_ZF,Bool.eq_iff_iff,Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]

end Channel
end JobChannel.HTTPS.Agent.Low
