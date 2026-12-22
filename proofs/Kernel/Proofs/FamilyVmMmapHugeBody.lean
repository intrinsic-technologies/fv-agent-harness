import Kernel.Proofs.FamilyVmMmapHugePlan
import Kernel.Proofs.FamilyVmMmapSmallBody
import Kernel.Proofs.FamilyVmMmapSmallStart

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotMap
open Kernel.Proofs.Direct.UserAlloc (cursor2M cursor2M_nat kept brkArea)
open Kernel.Proofs.Direct.UserMap (layoutArea count_nat)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin)
open Kernel.Proofs.Direct.Schedule (cell procTF)
open Kernel.Spec.PageTable (hugeBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem hugeStart {s : Fin 16} {x u y z v : View} {hv : Addr} (r : Started s 19 x u)
    (a : Arena s x.ram) (hb : HugeBackWithFramePointer u hv y) (c : Registry.PC.Journal.HugeFixedCall u y.ram z)
    (rd : RangeDone s 0x123fea8 0x20b95a z v) : FixInv s u v.ram := by
  have sl := s.isLt
  have cn := count_nat s
  have push : Frame (fun p => ¬ Window 0x123feb8 8 p) y.ram z.ram := by
    rw [c.ram]; exact pushFrame _ _
  have low (P : Addr → Prop) (sub : ∀ p, P p → p.toNat < 0x123fe18 ∧ ¬ Window (Direct.UserMap.countAddr s).toNat 8 p) :
      Frame P u.ram v.ram :=
    ((hb.frame.mono fun p h hw => by have := (sub p h).1; unfold Window at hw; omega).trans
      (push.mono fun p h hw => by have := (sub p h).1; unfold Window at hw; omega)).trans
      (rd.mem.frame.mono fun p h => lowFree (sub p h).1 (sub p h).2)
  refine ⟨(r.arena a).layout.frame (low _ fun p h => by
      unfold layoutArea Window at h; exact ⟨by omega,by unfold Window; omega⟩),
    ((hb.frame.mono fun p h => h.1.1).trans (push.mono fun p h hw => h.1.1 (by unfold Window at hw ⊢; omega))).trans
      (rd.mem.frame.mono fun p h => keptFree h.1),
    low _ fun p h => by unfold brkArea Window at h; exact ⟨by omega,by unfold Window; omega⟩,?_⟩
  have sw : StackWords u y.ram :=
    ⟨hb.procw,hb.wbx,hb.r12,hb.r13,hb.r14,hb.r15,hb.bp,hb.ret⟩
  exact (sw.frame push fun q h hw => by unfold Window at h hw; omega).frame rd.mem.frame
    fun q h => by unfold Window at h; exact stackFree (by omega) (by omega)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {t : TraceStates} {j k : Nat} {ip : Addr} {b : PlatformState}

structure HugeFits (s : Fin 16) (x : View) (i stop : Nat) : Prop where
  len : x.regs[6] ≠ 0
  anon : x.regs[10].setWidth 32 &&& 0x20#32 ≠ 0
  fixed : fixedOf x.regs[10] ≠ 0
  al : x.regs[7] <<< 43 = 0
  gt : ¬ (bump (hugeBytes s) + 0x200000000#64).toNat ≤ x.regs[7].toNat
  fits : ¬ (bump (hugeBytes s) + 0x200000000#64 - x.regs[7]).toNat < x.regs[6].toNat
  va : x.regs[7] = cursor2M i
  finish : Direct.UserAlloc.hugeUp x.regs[6] + x.regs[7] = cursor2M stop
  lt : i < stop
  hs : stop ≤ hugePages s

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
