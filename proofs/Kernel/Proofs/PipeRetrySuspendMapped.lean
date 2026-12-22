import Kernel.Proofs.PipeRetrySuspendBody
import Kernel.Proofs.UserMapRunAccess

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable Kernel.Spec.Elf
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open RunGuardCold (ParkHandler ParkReturn)
open SlotModel.SysTransition (RetryWords procWord)
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b z a : PlatformState} {u : Option (Fin 16)} {ret x : Addr}
  {idle flag : Bool} {first n k t i j : Nat}

theorem Suspended.uniqueByte {l r : Ram} {p q : Addr} {v : Nat}
    (left : UserState.Tree l 0) (right : UserState.Tree r 0)
    (hp : userByteAddress l 0 v true p) (hq : userByteAddress r 0 v true q) : p = q := by
  have bound : v < 2^64 := by
    unfold userByteAddress at hp
    split at hp
    · have hi := hp.2.2.1
      unfold USER_VA_BASE userWindowSize at hi
      omega
    · have hi := hp.2.1.2
      have cap : hugeBytes 0 ≤ 32 * 2^30 := Nat.min_le_left _ _
      unfold hugeVaBase at hi
      omega
    · contradiction
  have same := addr_nat bound
  rw [← same] at hp hq
  obtain ⟨_,lp,nzp⟩ := (UserMap.translate_iff left).mp hp
  obtain ⟨_,rq,nzq⟩ := (UserMap.translate_iff right).mp hq
  unfold UserMap.translatePA at lp rq
  have nz {a b : Addr} {test : Prop} [Decidable test]
      (hit : a = if test then 0 else b) (ne : a ≠ 0) : a = b := by
    split at hit
    · exact (ne hit).elim
    exact hit
  by_cases small : UserMap.Small (BitVec.ofNat 64 v)
  · rw [ite_eq_left small] at lp rq
    exact (nz lp nzp).trans (nz rq nzq).symm
  rw [ite_eq_right small] at lp rq
  by_cases large : UserMap.Large 0 (BitVec.ofNat 64 v)
  · rw [ite_eq_left large] at lp rq
    exact (nz lp nzp).trans (nz rq nzq).symm
  rw [ite_eq_right large] at lp
  exact (nzp lp).elim

variable [Kernel.Proofs.NetworkConfig]

theorem retryServiceBodyMapped
    (h : ParkHandler w e sig b u ret idle first n flag k z t a)
    (eq : roundSlot first n = 0)
    (saved : RetryWords (roundSlot first n) (traceWith e sig b i) z.cpu.external)
    (num : ProcessView.nr (traceWith e sig b) i ∈ [0,1])
    (tj : t ≤ j) (cov : CoveredPrefix e sig b (j+1))
    (reg : (c6iMetalLayout.slotRange 0).contains x)
    (out : ¬ ProcessView.output (traceWith e sig b i) 0 x)
    (diff : PhysicalMemory.read (traceWith e sig b (j+1)).cpu.external x ≠
      PhysicalMemory.read (traceWith e sig b j).cpu.external x)
    (mapped : ProcessView.nr (traceWith e sig b) i = 0 →
      ∀ d < min (regRdx (traceWith e sig b i).cpu).toNat 4096, ∃ p,
        userByteAddress (traceWith e sig b i).cpu.external 0
          ((regRsi (traceWith e sig b i).cpu).toNat+d) true p)
    (tree : UserState.Tree (traceWith e sig b i).cpu.external 0) :
    ∃ cost r y, 0 < cost ∧ t+cost ≤ r ∧ r ≤ j ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) z.cpu.external 14)
        t a cost r y ∧
      ((view y).regs[0] = kBlock → Frame (UserState.Reads 0) a.cpu.external y.cpu.external) := by
  refine Suspended.returnOfExclusion h eq saved.ax ?_ num tj cov reg diff
  rintro read len now le _ ⟨d,hd,hit⟩
  have ptr : a.cpu.GPR[2] = regRsi (traceWith e sig b i).cpu := h.atHandler.second.trans saved.si
  have size := h.atHandler.third.trans saved.dx
  unfold SlotModel.SysRead.count at le
  rw [size] at le
  have small := Nat.lt_of_lt_of_le hd le
  obtain ⟨p,old⟩ := mapped read d small
  rw [eq] at now
  rw [eq,ptr] at hit
  have addr := Suspended.uniqueByte tree now old hit
  apply out
  change (traceWith e sig b i).cpu.GPR[0].toNat = 0 at read
  simp only [ProcessView.output,read]
  exact ⟨d,small,addr ▸ old⟩

end Kernel.Proofs.Direct.ProcessSwitch
