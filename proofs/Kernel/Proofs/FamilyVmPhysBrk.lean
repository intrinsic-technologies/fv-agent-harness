import Kernel.Proofs.FamilyVmPhysReload
import Kernel.Proofs.FamilyVmPhysJournalMmap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (current)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

section
variable {s : Fin 16} {x : View} {n : Nat} {st ret : Addr}

theorem prangeJ (h : RangeCall s st ret x)
    (p : Registry.PC.PhysicalJournal.Cert n x (RangeExit s st ret x)) :
    PRRun s (n + if current x.ram s then 2 else 0) x (RangeDone s st ret x) := by
  by_cases same : current x.ram s = true
  · rw [ite_eq_left same]
    refine (PRRun.cert s p).bind fun y exit => ?_
    obtain ⟨pc,arg,word,rd,low⟩ := exit.reload h same
    exact (preloadRunJ pc arg word rd low).weaken fun _ q => exit.back same q
  · rw [ite_eq_right same]
    exact (PRRun.cert s p).weaken fun _ exit => exit.inactive same

end
end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds brkCur indexOf4K kept)
open Kernel.Proofs.Direct.UserMap (current)
open Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm (PRRun prangeJ)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {x y z : View}

theorem pshrinkJ (h : Rounded s x 0x20115e y) (b : BrkBounds x.ram s) (ok : allowed s x)
    (a : Arena s x.ram) (le : (newTop x).toNat ≤ (oldTop s x).toNat) :
    PRRun s (shrinkCost s x) y (Commit s x) := by
  have old := old_top b
  have new := new_top b ok
  have order := (new.order old).mp le
  have hi : indexOf4K (oldTop s x) ≤ 16384 := Nat.le_trans old.bound (by decide)
  unfold shrinkCost
  refine (PRRun.cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Brk.callShrink h)).bind fun z c => ?_
  have arg := c.caller a
  have fin := old.cursor
  have finish : z.regs[2] + z.regs[6] = oldTop s x := by
    rw [c.size,c.va,BitVec.sub_add_cancel]
  have run := prangeJ arg (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.user_unmap_range arg order hi c.pc (c.va.trans new.cursor)
    (finish.trans fin))
  rw [cost4K_eq arg.room order hi c.scratch,scratch_current c.scratch] at run
  exact run.bind fun _ r => .cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Brk.afterShrink c r)

theorem preducePagesJ (h : Rounded s x 0x20115c y) (b : BrkBounds x.ram s)
    (ok : allowed s x) (a : Arena s x.ram) (le : (newTop x).toNat ≤ (oldTop s x).toNat)
    (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    PRRun s (1 + ((if (oldTop s x).toNat ≤ (newTop x).toNat then 0 else shrinkCost s x) + 10))
      y (Returned s x x.regs[6]) := by
  refine (PRRun.cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Brk.compareTop h)).bind fun z r => ?_
  by_cases same : (oldTop s x).toNat ≤ (newTop x).toNat
  · rw [ite_eq_left same] at r ⊢
    exact .cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Brk.success (unchanged r) b ok ret)
  · rw [ite_eq_right same] at r ⊢
    exact (pshrinkJ r b ok a le).bind fun _ done => .cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Brk.success done b ok ret)

theorem pnonGrowingJ (ip : x.pc = 0x201090) (arg : x.regs[7] = entryAddr s)
    (sp : x.regs[4] = 0x123ff18) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae)
    (b : BrkBounds x.ram s) (a : Arena s x.ram) (ng : ¬ grows s x) :
    PRRun s (reduceCost s x) x (Returned s x (value s x)) := by
  unfold reduceCost value
  by_cases ok : allowed s x
  · rw [ite_eq_left ok,ite_eq_left ok]
    have le : (newTop x).toNat ≤ (oldTop s x).toNat :=
      Nat.le_of_not_lt fun lt => ng ⟨ok,lt⟩
    have guard := Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Brk.check ip arg sp
    rw [ite_eq_left ok] at guard
    refine (PRRun.cert s guard).bind fun y h => ?_
    have pages := Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Brk.round h
    rw [ite_eq_left le] at pages
    exact (PRRun.cert s pages).bind fun _ p => preducePagesJ p b ok a le ret
  · rw [ite_eq_right ok,ite_eq_right ok]
    exact .cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Brk.refused ip arg sp ret b ok)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
