import Kernel.Proofs.FamilyVmMmapHugeMapped

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable SlotMap
open Kernel.Proofs.Direct.UserImage (flat flat_cell flat_inside)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor_small off4K index4K)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {i : Nat} {ret : Addr} {x y : View}

structure PageIdx (x y : View) : Prop where
  pc : y.pc = 0x20537f
  regs : KeepsRegs [0,1] x.regs y.regs
  mem : y.ram = x.ram

structure PagePushed (x y : View) : Prop where
  pc : y.pc = 0x205380
  sp : y.regs[4] = 0x123feb0
  regs : KeepsRegs [0,1,4] x.regs y.regs
  mem : y.ram = memStore x.ram 0x123feb0 x.regs[5]

theorem pageRange (ip : x.pc = 0x205370) (va : x.regs[6] = cursor4K i) (hi : i < 16384) :
    Cert 5 x (PageIdx x) := by
  apply Cert.atPc ip
  slot_step ip205370 with [va]
  slot_step ip205373 with [cursor_small hi]
  slot_step ip205377 with []
  slot_step ip205379 with []
  refine Cert.jcc ip20537d 0x2053d7 0x20537f (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  have keep : condHolds 5#4 (cmpSpec 0x40#64 0x40#64) = false := by decide
  simp only [keep,Bool.false_eq_true,↓reduceIte]
  apply Cert.done
  refine ⟨rfl,?_,rfl⟩
  intro j hj free
  simp at free
  simp (disch := omega)

theorem PagePushed.lookup (h : MappedCall s ret x) (g : PagePushed x y) (va : x.regs[6] = cursor4K i)
    (hi : i < 16384) : Cert 16 y (Lookup s 3 i 0x2053d0 x) := by
  have va' : y.regs[6] = cursor4K i := (g.regs 6 (by decide) (by decide)).trans va
  have proc := (g.regs 7 (by decide) (by decide)).trans h.proc
  have root : memLoad (memStore x.ram 0x123feb0#64 x.regs[5])
      (0x20d120#64 + BitVec.ofNat 64 (8*s.val)) 64 = c6iMetalLayout.slotPml4 s :=
    (h.savedLayout.slot s).read
  have low := SlotInit.high s (p := 3) (by decide)
  simp [table] at low
  apply Cert.atPc g.pc
  slot_step ip205380 with [g.sp]
  slot_step ip205383 with []
  slot_step ip20538d with [va',off4K]
  slot_step ip205390 with []
  slot_step ip205395 with [proc,UserMap.sub64,UserMap.sub_value]
  slot_step ip205398 with []
  slot_step ip20539c with [UserMap.imul32Imm32,UserMap.imul_value,UserMap.proc_slot32]
  slot_step ip2053a2 with [SlotInit.slot_add,g.mem,root]
  · exact SlotInit.slot_input s
  slot_step ip2053aa with [root]
  slot_step ip2053b1 with []
  slot_step ip2053b4 with [low]
  slot_step ip2053b8 with [low]
  slot_step ip2053c2 with []
  slot_step ip2053c5 with [low]
  slot_step ip2053c8 with [SlotInit.test_z]
  slot_step ip2053cc with [index4K hi]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [g.sp]
  · simp [table]
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)
    all_goals exact g.regs _ hj (by simp; omega)
  · first | rfl | exact g.mem | simp [g.mem]

theorem pageLookupFinish (h : MappedCall s ret x) (l : Lookup s 3 i 0x2053d0 x y) (hi : i < 16384) :
    Cert 4 y (MappedPost s 3 i ret x) := by
  have cell : Inside Workspace (flat s 3 i) 8 := by
    rw [flat_cell]
    exact insideCell s (by omega) (by omega) _
  have safe : Inside Inputs (flat s 3 i) 4 :=
    ⟨by have := cell.1; omega,cell.2.1,fun q lo up => Workspace.input (cell.2.2 q lo (by omega))⟩
  have get := l.read (.inl rfl) hi
  have bp : memLoad y.ram 0x123feb0#64 64 = x.regs[5] := by rw [l.mem]; exact word64_at _ _ _
  have back : memLoad y.ram 0x123feb8#64 64 = ret := by
    rw [l.mem,read_past _ _ _ _ _ (by decide)]
    exact h.retWord
  unfold flat at safe get
  apply Cert.atPc l.pc
  slot_step ip2053d0 with [l.base,l.index,scaled,get]
  · exact safe
  slot_step ip2053d3 with [Direct.PrepMap.and32Imm8,Direct.UserMap.and_value,BitVec.add_assoc]
  slot_step ip2053d6 with [l.sp,bp,BitVec.add_assoc]
  · slot_guard []
  refine Cert.retTo ip2053d7 ret h.low ?_ ?_ ?_ ?_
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
open Direct.UserAlloc (cursor4K)
open SlotModel.UserImage (MappedCall MappedPost PageIdx PagePushed)
open X86.Helpers Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

registry_journal SlotModel.UserImage.pageRange
registry_journal SlotModel.UserImage.PagePushed.lookup
registry_journal SlotModel.UserImage.pageLookupFinish

variable {s : Fin 16} {i : Nat} {ret : Addr} {x y : View}

theorem Checked.Vm.pagePush (h : MappedCall s ret x) (g : PageIdx x y) :
    Journal.Cert 1 y (PagePushed x) := by
  have sp : y.regs[4] = 0x123feb8#64 := (g.regs 4 (by decide) (by decide)).trans h.sp
  have bp := g.regs 5 (by decide) (by decide)
  apply AvoidCert.atPc g.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserImage.ip20537f rfl Mx.unchanged) with [sp,bp,g.mem]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)
    exact g.regs _ hj (by simp; omega)
  · simp

theorem Checked.Vm.pageMappedJ (h : MappedCall s ret x) (ip : x.pc = 0x205370)
    (va : x.regs[6] = cursor4K i) (hi : i < 16384) :
    Journal.Cert (5 + (1 + (16 + 4))) x (MappedPost s 3 i ret x) :=
  (Checked.SlotModel.UserImage.pageRange ip va hi).bind fun _ g =>
    (Checked.Vm.pagePush h g).bind fun _ p =>
      (Checked.SlotModel.UserImage.PagePushed.lookup h p va hi).bind fun _ l =>
        Checked.SlotModel.UserImage.pageLookupFinish h l hi

end Kernel.Proofs.Registry.PC.Journal
