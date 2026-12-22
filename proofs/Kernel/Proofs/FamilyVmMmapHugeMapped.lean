import Kernel.Proofs.UserImageRunMapped
import Kernel.Proofs.RegistryPCJournalRule
import Kernel.Proofs.UserAllocRunSlotCalls

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable SlotMap
open Kernel.Proofs.Direct.UserImage (flat flat_cell flat_inside)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {i : Nat} {ret : Addr} {x y : View}

structure PushedIndex (s : Fin 16) (i : Nat) (x y : View) : Prop where
  pc : y.pc = 0x2078ef
  sp : y.regs[4] = 0x123feb0
  slot : y.regs[1] = bump s.val
  index : y.regs[6] = bump i
  regs : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  mem : y.ram = memStore x.ram 0x123feb0 x.regs[5]

theorem PushedIndex.lookup (h : MappedCall s ret x) (g : PushedIndex s i x y) :
    Cert 9 y (Lookup s 35 i 0x20791c x) := by
  have root : memLoad (memStore x.ram 0x123feb0#64 x.regs[5])
      (0x20d120#64 + BitVec.ofNat 64 (8*s.val)) 64 = c6iMetalLayout.slotPml4 s :=
    (h.savedLayout.slot s).read
  have low := SlotInit.high s (p := 35) (by decide)
  simp [table] at low
  apply Cert.atPc g.pc
  slot_step ip2078ef with [g.sp]
  slot_step ip2078f2 with [g.slot,SlotInit.slot_add,g.mem,root]
  · exact SlotInit.slot_input s
  slot_step ip2078fa with [root]
  slot_step ip207901 with []
  slot_step ip207904 with [low]
  slot_step ip207908 with [low]
  slot_step ip207912 with []
  slot_step ip207915 with [low]
  slot_step ip207918 with [SlotInit.test_z]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [g.sp]
  · simp [table]
  · simp [g.index]
  · intro j hj free
    simp at free
    simp (disch := omega)
    exact g.regs _ hj (by simp; omega)
  · simp

theorem hugeLookupFinish (h : MappedCall s ret x) (l : Lookup s 35 i 0x20791c x y) (hi : i < 16384) :
    Cert 4 y (MappedPost s 35 i ret x) := by
  have cell : Inside Workspace (flat s 35 i) 8 := by
    rw [flat_cell]
    exact insideCell s (by omega) (by omega) _
  have safe : Inside Inputs (flat s 35 i) 4 :=
    ⟨by have := cell.1; omega,cell.2.1,fun q lo up => Workspace.input (cell.2.2 q lo (by omega))⟩
  have get := l.read (.inr rfl) hi
  have bp : memLoad y.ram 0x123feb0#64 64 = x.regs[5] := by rw [l.mem]; exact word64_at _ _ _
  have back : memLoad y.ram 0x123feb8#64 64 = ret := by
    rw [l.mem,read_past _ _ _ _ _ (by decide)]
    exact h.retWord
  unfold flat at safe get
  apply Cert.atPc l.pc
  slot_step ip20791c with [l.base,l.index,scaled,get]
  · exact safe
  slot_step ip20791f with [Direct.PrepMap.and32Imm8,Direct.UserMap.and_value,BitVec.add_assoc]
  slot_step ip207922 with [l.sp,bp,BitVec.add_assoc]
  · slot_guard []
  refine Cert.retTo ip207923 ret h.low ?_ ?_ ?_ ?_
  · simp
  · simp only [View.sp,View.reg]; slot_guard [l.sp]
  · simpa [View.sp,View.reg,l.sp] using back
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,l.mem,?_⟩
  · simp [View.sp,View.reg,View.put]
  · simp [View.sp,View.reg,View.put]
    exact low_bit _ _
  · intro j hj keep
    simp at keep
    obtain ⟨r0,r1,r2,r4,r6,r7⟩ := keep
    by_cases rb : j = 5
    · subst j
      simp [View.put]
    · simp [View.put,Ne.symm r0,Ne.symm r4,Ne.symm rb]
      exact l.regs _ hj (by simp [r0,r1,r2,r4,rb,r6,r7])
  · rw [l.mem]
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

end Kernel.Proofs.Direct.SlotModel.UserImage

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Machine X86Proofs Kernel.Spec
open Direct
open Direct.UserAlloc (cursor2M)
open Direct.UserImage (hugePages hugePages_bound)
open SlotModel.UserImage (MappedCall MappedPost HugeIndex PushedIndex)
open X86.Helpers Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

registry_journal SlotModel.UserImage.huge_index
registry_journal SlotModel.UserImage.PushedIndex.lookup
registry_journal SlotModel.UserImage.hugeLookupFinish

variable {s : Fin 16} {i : Nat} {ret : Addr} {x y : View}

theorem Checked.Vm.indexPush (h : MappedCall s ret x) (g : HugeIndex s i x y) :
    Journal.Cert 1 y (PushedIndex s i x) := by
  have sp : y.regs[4] = 0x123feb8#64 := (g.regs 4 (by decide) (by decide)).trans h.sp
  have bp := g.regs 5 (by decide) (by decide)
  apply AvoidCert.atPc g.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserImage.ip2078ee rfl Mx.unchanged) with [sp,bp,g.mem]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp
  · simp [g.slot]
  · simp [g.index]
  · intro j hj free
    simp at free
    simp (disch := omega)
    exact g.regs _ hj (by simp; omega)
  · simp

theorem Checked.Vm.hugeMappedJ (h : MappedCall s ret x) (ip : x.pc = 0x207880)
    (va : x.regs[6] = cursor2M i) (hi : i < hugePages s) :
    Journal.Cert (22 + (1 + (9 + 4))) x (MappedPost s 35 i ret x) :=
  (Checked.SlotModel.UserImage.huge_index h ip va hi).bind fun _ g =>
    (Checked.Vm.indexPush h g).bind fun _ p =>
      (Checked.SlotModel.UserImage.PushedIndex.lookup h p).bind fun _ l =>
        Checked.SlotModel.UserImage.hugeLookupFinish h l (Nat.lt_of_lt_of_le hi (hugePages_bound s))

end Kernel.Proofs.Registry.PC.Journal
