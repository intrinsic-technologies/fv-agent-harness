import Kernel.Proofs.SysTransitionAnswer

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Execution
namespace Secure

open Kernel.Proofs.Direct.Schedule (procTF cell procTF_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition
  (AnswerWords stateCell raxCell state_nat rax_nat trapWord afterReply)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

def procBytes (q : Addr) := 0x20d210 ≤ q.toNat ∧ q.toNat < 0x211d60

variable {w : InitialWorld} {e : PlatformEnv} {a b c d : PlatformState}
  {i : Fin 16} {x y : View} {m t : Ram} {result : Addr}

theorem process_words (f : SysTransition.Fresh i x y) (fr : Frame procBytes y.ram m) :
    ∀ k, k < 22 → WordAt m (cell (procTF i) k) (trapWord x.regs k) := by
  have area : Inside procBytes (procTF i) 176 := by
    unfold Inside procBytes
    rw [procTF_nat]
    exact ⟨by omega,by omega,by intro p lo hi; omega⟩
  exact fun k hk => (f.words k hk).frame fr (area.sub (8*k) 8 (by omega)).byte

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead
