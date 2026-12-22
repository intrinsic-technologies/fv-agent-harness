import Harness.Proofs.ForkFields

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

def fieldAt (s : Fin 16) (i : Nat) := Roles.procAddr s + num i

theorem fieldNat (s : Fin 16) (hi : i ≤ 912) :
    (fieldAt s i).toNat = 0x20d210 + s.val * 912 + i := procOffset s i hi

theorem fieldWr (h : LiveTables m) (s : Fin 16) (i n : Nat) (hi : i+n ≤ 912) :
    Writable m (fieldAt s i) n := by
  have := fieldNat (i := i) s (by omega); exact h.writable (by omega) (by omega)

theorem fieldLow (s : Fin 16) (i n : Nat) (hi : i+n ≤ 912) :
    (fieldAt s i).toNat + n ≤ 0x1200000 := by
  have := fieldNat (i := i) s (by omega); omega

theorem addrTF (s : Fin 16) (i : Nat) : tfBase s + num i = fieldAt s (512+i) := by
  unfold tfBase fieldAt; rw [BitVec.add_assoc]; exact congrArg _ (num_add 512 i)

theorem eqTop {z : Word} (fl : Flow r k l P)
    (off : ∀ x, z.toNat ≤ x.toNat → x.toNat < 0x1600000 → ¬ P x) :
    Pipes.Above (M r l) (M r k) z := fun x lo hi => fl.frame x (.inl hi) (off x lo hi)

def ResetFields (s : Fin 16) (x : Word) :=
  ProcRange s 648 688 x ∨ ProcRange s 736 744 x

variable {ip stack : Word}

end Channel
end JobChannel.HTTPS.Agent.Low
