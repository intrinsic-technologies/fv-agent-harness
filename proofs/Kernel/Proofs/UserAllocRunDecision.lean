import Kernel.Proofs.UserAllocRunSlotCalls
import Kernel.Proofs.UserMapRunSlotVaSites
import Kernel.Proofs.UserAllocRunMunmapRange

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule UserAlloc.ip20baf4
slot_rule UserAlloc.Unmap.align

namespace UserAlloc.Unmap
open Kernel.Proofs.Direct.UserAlloc (pageUp hugeUp)
open Kernel.Proofs.Direct.UserAlloc.Unmap (fits Call Limit)
variable {s : Fin 16} {x y : View}

def fitsHuge (s : Fin 16) (a n : Addr) :=
  0x200000000 ≤ a.toNat ∧ a.toNat % 0x200000 = 0 ∧
  a.toNat < 0x200000000 + hugeBytes s ∧ a.toNat + n.toNat ≤ 0x200000000 + hugeBytes s

instance (s : Fin 16) (a n : Addr) : Decidable (fitsHuge s a n) := by
  unfold fitsHuge
  infer_instance

inductive Chosen (s : Fin 16) (x : View) : View → Prop
  | rejected {v : Addr} {y : View} (miss : ¬ fits x.regs[6] x.regs[2])
      (fail : ¬ fitsHuge s x.regs[6] x.regs[2])
      (h : Direct.UserAlloc.Unmap.Check x 0x20bb31 v y) : Chosen s x y
  | small {y : View} (fit : fits x.regs[6] x.regs[2])
      (call : Call x 0x205520 0x20bacc (pageUp x.regs[2]) y) : Chosen s x y
  | huge {y : View} (fit : fitsHuge s x.regs[6] x.regs[2])
      (call : Call x 0x207a70 0x20bb2f (hugeUp x.regs[2]) y) : Chosen s x y

def highCost (s : Fin 16) (x : View) :=
  5 + if 0x200000000 ≤ x.regs[6].toNat then
    4 + if x.regs[6].toNat % 0x200000 = 0 then
      4 + if x.regs[6].toNat < 0x200000000 + hugeBytes s then
        3 + if x.regs[6].toNat + x.regs[2].toNat ≤ 0x200000000 + hugeBytes s then 5 else 0
      else 0
    else 0
  else 0

theorem chooseHigh (miss : ¬ fits x.regs[6] x.regs[2]) (h : Limit s x y) : Cert (highCost s x) y (Chosen s x) := by
  unfold highCost
  refine (high h).bind fun u a => ?_
  by_cases lo : 0x200000000 ≤ x.regs[6].toNat
  · rw [ite_eq_left lo] at a ⊢
    refine (align a).bind fun v b => ?_
    by_cases al : x.regs[6].toNat % 0x200000 = 0
    · rw [ite_eq_left al] at b ⊢
      refine (upper b).bind fun z c => ?_
      by_cases ok : x.regs[6].toNat < 0x200000000 + hugeBytes s
      · rw [ite_eq_left ok] at c ⊢
        refine (extent c ok).bind fun t d => ?_
        by_cases hi : x.regs[6].toNat + x.regs[2].toNat ≤ 0x200000000 + hugeBytes s
        · rw [ite_eq_left hi] at d ⊢
          exact (huge_call d).weaken fun _ call => .huge ⟨lo,al,ok,hi⟩ call
        · rw [ite_eq_right hi] at d ⊢
          exact .done (.rejected miss (fun f => hi f.2.2.2) d.1)
      · rw [ite_eq_right ok] at c ⊢
        exact .done (.rejected miss (fun f => ok f.2.2.1) c.1)
    · rw [ite_eq_right al] at b ⊢
      exact .done (.rejected miss (fun f => al f.2.1) b.1)
  · rw [ite_eq_right lo] at a ⊢
    exact .done (.rejected miss (fun f => lo f.1) a)

def chooseCost (s : Fin 16) (x : View) :=
  (if x.regs[6] >>> 26 = 0x40#64 then 14 else 10) +
    if fits x.regs[6] x.regs[2] then 3 else 21 + highCost s x

theorem choose (pc : x.pc = 0x20ba90) (sp : x.regs[4] = 0x123ff18)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s) (a : Arena s x.ram) :
    Cert (chooseCost s x) x (Chosen s x) := by
  unfold chooseCost
  refine (select pc sp).bind fun y e => ?_
  by_cases fit : fits x.regs[6] x.regs[2]
  · rw [ite_eq_left fit] at e ⊢
    exact (small_call e).weaken fun _ c => .small fit c
  · rw [ite_eq_right fit] at e ⊢
    exact (limit e proc a.layout).bind fun _ h => chooseHigh fit h

end UserAlloc.Unmap
end Kernel.Proofs.Direct.SlotModel
