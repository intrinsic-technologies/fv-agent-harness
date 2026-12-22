import Kernel.Proofs.UserImageRunMapHugeEntry

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable SlotMap
open Kernel.Proofs.Direct.UserAlloc (off2M index2M)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound slot_nonempty clamp available
  size_address size_input flat flat_inside)
open Kernel.Proofs.Direct.FsRecovery.Form16 (test8)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure HugeChecked (s : Fin 16) (i : Nat) (x y : View) : Prop where
  pc : y.pc = 0x2079c6
  sp : y.regs[4] = 0x123fe80
  proc : y.regs[7] = Transport.proc KernelLinkMap.pinned s
  slot : y.regs[1] = bump s.val
  off : y.regs[6] = bump (i * 0x200000)
  index : y.regs[3] = bump i
  regs : KeepsRegs [0,1,2,3,4,5,6] x.regs y.regs
  mem : y.ram = hugeSaved x

structure HugeTested (s : Fin 16) (i : Nat) (x y : View) : Prop where
  pc : y.pc = if UserAlloc.emptyAt x.ram s 35 i then 0x2079f7 else 0x207a56
  sp : y.regs[4] = 0x123fe80
  proc : y.regs[7] = Transport.proc KernelLinkMap.pinned s
  slot : y.regs[1] = bump s.val
  off : y.regs[6] = bump (i * 0x200000)
  index : y.regs[3] = bump i
  ptr : y.regs[14] = table s 35
  regs : KeepsRegs [0,1,2,3,4,5,6,8,14] x.regs y.regs
  mem : y.ram = hugeSaved x

variable {s : Fin 16} {i : Nat} {ret : Addr} {x y : View}

theorem MappedCall.hugeLayout (h : MappedCall s ret x) :
    Direct.UserMap.LayoutWords (hugeSaved x) := by
  apply h.layout.frame
  apply (hugeSaved_frame x).mono
  unfold Direct.UserMap.layoutArea Window
  intros
  omega

theorem HugeSaved.check (a : HugeSaved s i x y) (h : MappedCall s ret x)
    (hi : i < hugePages s) : Cert 20 y (HugeChecked s i x) := by
  have lim := Nat.lt_of_lt_of_le hi (hugePages_bound s)
  have size : memLoad y.ram (0x20d0a0#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      bump (c6iMetalLayout.slotSize s) := by rw [a.mem]; exact (h.hugeLayout.size s).read
  have bound := clamp s
  unfold available at bound
  apply Cert.atPc a.pc
  slot_step ip207960 with []
  slot_step ip20796a with []
  slot_step ip20796f with [a.proc]
  slot_step ip207972 with [a.proc,UserMap.sub64,UserMap.sub_value]
  slot_step ip207975 with []
  slot_step ip207979 with [UserMap.imul32Imm32,UserMap.imul_value,UserMap.proc_slot32]
  slot_step ip20797f with [a.va,off2M]
  slot_step ip207982 with []
  slot_step ip207985 with [index2M lim]
  slot_step ip207989 with [size_address,size]
  · exact size_input s
  slot_step ip207991 with [Direct.IngressFilter.cmpRax,size]
  refine Cert.jcc ip207997 0x20799d 0x207999 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  simp only [slot_nonempty,↓reduceIte]
  slot_step ip20799d with [Direct.UserCopy.Leaf.addRax]
  slot_step ip2079a3 with []
  slot_step ip2079a7 with [Direct.IngressFilter.cmpRax]
  slot_step ip2079ad with []
  slot_step ip2079b2 with [bound]
  slot_step ip2079b6 with [bound]
  slot_step ip2079bd with [bound]
  refine Cert.jcc32 ip2079c0 0x207a58 0x2079c6 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,a.mem⟩
  · simp [arena_fits hi]
  · simp [a.sp]
  · simp [a.proc]
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)
    exact a.regs _ hj (by simp; omega)

theorem hugeSaved_byte (s : Fin 16) (x : View) (hi : i < 16384) :
    memLoad (hugeSaved x) (flat s 35 i) 8 = memLoad x.ram (flat s 35 i) 8 := by
  have loc := flat_inside s (.inr rfl) hi
  refine (hugeSaved_frame x).load ⟨?_,?_,?_⟩
  · have := loc.1; omega
  · exact loc.2.1
  · intro p lo up
    have b := UserState.pages_area s p (loc.2.2 p lo (by omega))
    unfold BootPT.area at b
    unfold Window
    omega

theorem test_huge_bit (hi : i < 16384) (ip : y.pc = 0x2079f0)
    (ptr : y.regs[14] = table s 35) (idx : y.regs[3] = bump i) (mem : y.ram = hugeSaved x) :
    Cert 2 y (fun z => z.pc = (if UserAlloc.emptyAt x.ram s 35 i then 0x2079f7 else 0x207a56) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  have safe := UserAlloc.byte_input (p := 35) s (.inr rfl) hi
  have byte : memLoad y.ram (flat s 35 i) 8 =
      memLoad x.ram (flat s 35 i) 8 := by rw [mem]; exact hugeSaved_byte s x hi
  unfold flat at safe byte
  apply Cert.atPc ip
  slot_step ip2079f0 with [test8,ptr,idx,scaled]
  · exact safe
  refine Cert.jcc ip2079f5 0x207a56 0x2079f7 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  rw [byte]
  change (if !UserAlloc.emptyAt x.ram s 35 i then 0x207a56#64 else 0x2079f7#64) = _
  cases UserAlloc.emptyAt x.ram s 35 i <;> rfl

theorem HugeChecked.select (a : HugeChecked s i x y) (h : MappedCall s ret x) :
    Cert 8 y (fun z => z.pc = 0x2079f0 ∧ z.regs[14] = table s 35 ∧
      KeepsRegs [0,2,8,14] y.regs z.regs ∧ z.ram = y.ram) := by
  have root : memLoad y.ram (0x20d120#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      c6iMetalLayout.slotPml4 s := by rw [a.mem]; exact (h.hugeLayout.slot s).read
  have low := SlotInit.high s (p := 35) (by decide)
  simp [table] at low
  apply Cert.atPc a.pc
  slot_step ip2079c6 with [a.slot,SlotInit.slot_add,root]
  · exact SlotInit.slot_input s
  slot_step ip2079ce with [root]
  slot_step ip2079d5 with []
  slot_step ip2079d8 with [low]
  slot_step ip2079dc with [low]
  slot_step ip2079e6 with []
  slot_step ip2079e9 with [low]
  slot_step ip2079ec with [SlotInit.test_z]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [table]
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem HugeChecked.test (a : HugeChecked s i x y) (h : MappedCall s ret x)
    (hi : i < hugePages s) : Cert 10 y (HugeTested s i x) := by
  refine (a.select h).bind (m := 2) ?_
  rintro z ⟨ip,ptr,regs,mem⟩
  have idx := (regs 3 (by decide) (by decide)).trans a.index
  refine (test_huge_bit (Nat.lt_of_lt_of_le hi (hugePages_bound s)) ip ptr idx
    (mem.trans a.mem)).weaken ?_
  rintro u ⟨pc,rs,ram⟩
  refine ⟨pc,?_,?_,?_,?_,?_,?_,?_,ram.trans (mem.trans a.mem)⟩
  all_goals rw [rs]
  · exact (regs 4 (by decide) (by decide)).trans a.sp
  · exact (regs 7 (by decide) (by decide)).trans a.proc
  · exact (regs 1 (by decide) (by decide)).trans a.slot
  · exact (regs 6 (by decide) (by decide)).trans a.off
  · exact idx
  · exact ptr
  · exact (a.regs.mono (by simp)).trans (regs.mono (by simp))

end Kernel.Proofs.Direct.SlotModel.UserImage
