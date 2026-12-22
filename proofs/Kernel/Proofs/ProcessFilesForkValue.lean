import Kernel.Proofs.ProcessFilesForkFields
import Kernel.Proofs.ProcessFilesForkTail

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView ProcessView.Files
open SlotModel.ProcessRun (cwd tailRam)
open Direct.FsRecovery (Bounded)
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {p c : Fin 16} {x y : PlatformState}
  {s : TraceStates} {j t : Nat}

theorem surviveTables (f : Frame FsRun.TableBytes m n) : Survive m n := by
  refine Survive.of_frame (f.mono ?_)
  intro _ hp
  exact .inl (.inr ⟨hp.1,by unfold Window at hp; omega⟩)

def ForkValue (p : Fin 16) (x y : PlatformState) : Prop :=
  Survive x.cpu.external y.cpu.external ∧
    (y.cpu.GPR[0].toInt < 0 ∨
      (0 < y.cpu.GPR[0].toInt ∧ ∃ c : Fin 16, 3 ≤ c.val ∧
        (Transport.procField link y c link.procPidOff).toNat = y.cpu.GPR[0].toNat ∧
        Transport.procField link y c link.procStateOff = 1 ∧
        ∀ fd o u, File x p fd o u → File y c fd o u))

theorem forkValueOfTail (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) (initial : Frame FsRun.TableBytes x.cpu.external m)
    (final : Frame FsRun.TableBytes (tailRam m bp p c) y.cpu.external)
    (copy : Copyable x.cpu.external) (bal : FsRun.Balanced y.cpu.external)
    (slot : 3 ≤ c.val) (state : Transport.procField link y c link.procStateOff = 1)
    (result : 0 < y.cpu.GPR[0].toInt)
    (pid : (Transport.procField link y c link.procPidOff).toNat = y.cpu.GPR[0].toNat) :
    ForkValue p x y ∧ Copyable y.cpu.external := by
  obtain ⟨after,files⟩ := forkCopies diff small bound bp initial final copy bal
  have same := (surviveTables initial).trans
    ((Survive.forkTail diff small bound bp).trans (surviveTables final))
  exact ⟨⟨same,.inr ⟨result,c,slot,pid,state,files⟩⟩,after⟩

theorem ForkValue.effect (h : ForkValue p (s j) (s t))
    (nr : (s j).cpu.GPR[0].toNat = 22)
    (fs : RamfsInv FsRun.poolWords (s j).cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains (s j).cpu.external (s t).cpu.external) :
    ProcessView.Files.Effect s p j t := by
  refine ⟨h.1.delta fs pool,?_,?_⟩
  · rcases h.2 with neg | ⟨pos,child⟩
    · exact .inl neg
    right
    simp only [ProcessView.Files.Success,nr]
    refine ⟨?_,child⟩
    rw [BitVec.toInt_eq_toNat_cond] at pos
    split at pos <;> omega
  · intro mkdir
    exact absurd (nr.symm.trans mkdir) (by decide)

end Kernel.Proofs.Direct.ProcessFiles
