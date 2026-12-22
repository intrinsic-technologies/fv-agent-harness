import Kernel.Proofs.UserAllocRunClip
import Kernel.Proofs.UserAllocRunScan

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees SlotMap
open Kernel.Proofs.Direct.UserMap (LayoutWords)
open Kernel.Proofs.Direct.UserAlloc (cursor4K)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {s : Fin 16} {x : View} {i stop : Nat}

def rangeCost4K (s : Fin 16) (i stop : Nat) (m : Ram) :=
  13 + if i = stop then 0 else 8 + scanCost s 14 3 remove4K (stop-i) m i

theorem rangeScan4K (le : i ≤ stop) (bound : stop ≤ 16384)
    (ip : x.pc = 0x205525) (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (words : LayoutWords x.ram) (va : x.regs[6] = cursor4K i)
    (finish : x.regs[2] + x.regs[6] = cursor4K stop) :
    Cert (rangeCost4K s i stop x.ram) x (Scanned s 0x2055ef [0,1,2,3,6,8,9,10,11] x) := by
  unfold rangeCost4K
  refine (clip4K le bound ip va finish).bind fun y c => ?_
  by_cases eq : i = stop
  · rw [ite_eq_left eq]
    refine .done ⟨c.rip.trans (ite_eq_left eq),c.regs.mono (by simp),?_,?_⟩
    · rw [c.ram]; exact .refl _
    · rw [c.ram]; exact id
  rw [ite_eq_right eq]
  have proc := (c.regs 7 (by decide) (by decide)).trans arg
  refine (ready4K (c.rip.trans (ite_eq_right eq)) proc).bind ?_
  rintro z ⟨pc,sub,slot,regs,ram⟩
  have lay : LayoutWords z.ram := by rw [ram,c.ram]; exact words
  have run := scan4K (i := i) (stop-i) (by omega) bound (pc.trans (ite_eq_right eq).symm)
    ((regs 0 (by decide) (by decide)).trans c.start)
    ((regs 1 (by decide) (by decide)).trans (c.finish (by decide)))
    ((regs 7 (by decide) (by decide)).trans proc) sub slot lay
  rw [ram,c.ram] at run
  apply run.weaken
  intro u h
  refine ⟨h.rip,?_,?_,?_⟩
  · exact (c.regs.mono (by simp)).trans ((regs.mono (by simp)).trans (h.regs.mono (by simp)))
  · rw [← c.ram,← ram]; exact h.frame
  · rw [← c.ram,← ram]; exact h.image

end Kernel.Proofs.Direct.SlotModel.UserAlloc
