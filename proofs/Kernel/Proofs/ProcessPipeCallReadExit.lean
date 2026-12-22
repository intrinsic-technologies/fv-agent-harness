import Kernel.Proofs.ProcessPipeCallReadTrap
import Kernel.Proofs.ProcessPipeCallReadFrame
import Kernel.Proofs.ProcessPipeCallArguments
import Kernel.Proofs.ProcessPipeCallStopped

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {c : PlatformState} {j t q l : Nat} {sp ret : Addr} {s : TraceStates}
  {x y : View} {D : Addr → Prop} {K : Check} {p : Rings.Pipe} {r : Fin 16}

theorem usedPages {m n : Ram} (fr : Frame (UserState.Reads i) m n) :
    Frame (SlotInit.pages i) m n := by
  refine fr.mono fun a ha => .inr (.inl (UserState.PageReads.slot ?_))
  unfold SlotInit.pages Window at ha
  change (c6iMetalLayout.slotPml4 i).toNat ≤ a.toNat ∧
    a.toNat < (c6iMetalLayout.slotPml4 i).toNat + 0x48000
  omega

theorem Response.copied (out : Response i r sp ret x y)
    (pos : 0 < SysRead.amount x r)
    (piped : SysRead.Piped i r sp ret (SysRead.amount x r) x y) :
    readSize x i r = SysRead.amount x r ∧ ReadBytes i r x (SysRead.amount x r) y.ram := by
  have nz : x.regs[1] ≠ 0 := by
    intro zero
    simp [SysRead.amount,SysRead.count,zero] at pos
  have ne : SysRead.available x.ram r ≠ 0 := by
    intro zero
    simp [SysRead.amount,zero] at pos
  have ok : SysRead.permitted x i (SysRead.amount x r) = 0 := by
    apply Decidable.byContradiction
    intro denied
    have err := out.effect
    rw [SysRead.PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_right denied] at err
    have bad := congrArg BitVec.toNat (piped.back.result.symm.trans err.back.result)
    have small := SysRead.amount_le x r
    rw [bump,addr_nat (by omega)] at bad
    change SysRead.amount x r = 0xfffffffffffffff2 at bad
    omega
  have eq : readSize x i r = SysRead.amount x r := ite_eq_left ok
  exact ⟨eq,by rw [← eq]; exact out.bytes (eq.symm ▸ pos)⟩

theorem unchangedOfReads {u z : PlatformState} (tree : UserState.Tree u.cpu.external i)
    (fr : Frame (UserState.Reads i) u.cpu.external z.cpu.external) : Unchanged i u z :=
  ⟨readsTables fr,fun _ _ _ => addressKeep tree (readsTables fr),
    fun a ha _ => fr a (.inl ha)⟩

end Kernel.Proofs.Direct.ProcessPipeCall
