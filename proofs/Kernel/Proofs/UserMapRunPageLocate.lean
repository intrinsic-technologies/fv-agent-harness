import Kernel.Proofs.UserMapRunPageStack
import Kernel.Proofs.UserMapRunTranslate
import Kernel.Proofs.UserImageRunPreflight

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees FsRecovery.Form16 SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem ip205462 : Site 0x205462 (test8 [] (.sib 3 (some 1) 0 .none) 1) :=
  ⟨test8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    test8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

def pageBranch (m : Ram) (s : Fin 16) (va : Addr) : Addr :=
  if memLoad m (pte s va) 64 = 0 then 0x205468 else 0x205494

structure PageAt (s : Fin 16) (va sp : Addr) (x : View) (ip : Addr) (y : View) : Prop where
  pc : y.pc = ip
  rsp : y.regs[4] = bottom sp+16
  slot : y.regs[0] = bump s.val
  delta : y.regs[6] = va + 0xffffffff00000000#64
  table : y.regs[3] = c6iMetalLayout.slotPml4 s + 0x3000#64
  cell : y.regs[3] + y.regs[1] = pte s va
  proc : y.regs[7] = Transport.proc KernelLinkMap.pinned s
  regs : KeepsRegs mapClobbers x.regs y.regs
  mem : y.ram = saveMap (bottom sp) x

variable {s : Fin 16} {va sp ret : Addr} {x y : View} {m : Ram}

theorem MapCaller.pt_offset (h : MapCaller s va sp ret x) :
    (va + 0xffffffff00000000#64) >>> 9 =
      (((0xffffffff00000000#64 + va) >>> 12) <<< 3) := by
  have low : va.extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',h.aligned]
  bv_kernel

theorem MapCaller.frame_eq (h : MapCaller s va sp ret x) :
    (va + 0xffffffff00000000#64) + c6iMetalLayout.slotBase s = frameBase s va := by
  have eq : va + 0xffffffff00000000#64 = va - 0x100000000 := by bv_kernel
  rw [eq,BitVec.add_comm,h.small.pa_eq,h.aligned]
  simp

theorem MapCaller.saved_layout (h : MapCaller s va sp ret x) :
    LayoutWords (saveMap (bottom sp) x) := by
  apply h.layout.frame
  apply (saveMap_frame h.area x).mono
  intro p hp
  have := h.room
  have := h.bottom_nat
  unfold layoutArea Window at hp
  unfold Window
  omega

theorem MapCaller.saved_pages (h : MapCaller s va sp ret x) :
    Frame (SlotInit.pages s) x.ram (saveMap (bottom sp) x) := by
  apply (saveMap_frame h.area x).mono
  intro p hp
  have := h.hi
  have := h.bottom_nat
  have := (BootPT.slot_bounds s).1
  unfold SlotInit.pages Window at hp
  unfold Window
  omega

theorem MapCaller.saved_back (h : MapCaller s va sp ret x) :
    UserRun.SlotBacked (saveMap (bottom sp) x) s := by
  apply h.back.frame
  apply (saveMap_frame h.area x).mono
  intro p hp
  have := h.area.1
  have hi : 47 * 2^30 ≤ p.toNat := Nat.le_trans (c6iMetalLayout_slotBounds s).1 hp.1
  unfold Window
  omega

theorem MapCaller.words (h : MapCaller s va sp ret x) :
    MapWords (bottom sp) ret x (saveMap (bottom sp) x) := by
  apply saveMap_words h.area
  simpa [bottom,BitVec.sub_add_cancel] using h.fetch

theorem locate_page (h : MapCaller s va sp ret x) (a : MapSaved (bottom sp) x y) :
    Cert 17 y (PageAt s va sp x 0x205462) := by
  have proc := (a.regs 7 (by decide) (by decide)).trans h.proc
  have arg := (a.regs 6 (by decide) (by decide)).trans h.arg
  have input := SlotInit.slot_input s
  have root : memLoad y.ram (0x20d120#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      c6iMetalLayout.slotPml4 s := by
    rw [a.mem]; exact (h.saved_layout.slot s).read
  have low := SlotInit.high s (p := 3) (by decide)
  simp [table] at low
  apply Cert.atPc a.pc
  map_slot [proc,sub64,sub_value]
  reg_step ip20541e with [imul32Imm32,imul_value,proc_slot32]
  map_address [arg,SlotInit.slot_add,root,low,SlotInit.test_z]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,a.mem⟩
  · simpa using a.rsp
  · simp
  · simp
  · simp
  · simp [h.pt_offset,h.small.pte_addr]
  · simpa using proc
  · intro j hj free
    simp [mapClobbers] at free
    simp (disch := omega)
    exact a.regs j hj (by simp; omega)

theorem page_branch (tree : UserState.Tree m s) (small : Small va) (af : Bool) :
    (if condHolds 5#4 (testSpec af (memLoad m (pte s va) 8) 1#8)
      then 0x205494#64 else 0x205468#64) = pageBranch m s va := by
  unfold pageBranch
  rcases tree.leaf4K (dir va) (idx va) small.dir_lt with empty | full
  · have e : WordAt m (pte s va) 0 := empty
    rw [UserImage.low_byte e,e.read]; rfl
  · have e : Mapped m s va := full
    have word : WordAt m (pte s va) (frameBase s va ||| 0x67) := e
    rw [UserImage.low_byte word,ite_eq_right e.present]
    have yes : condHolds 5#4 (testSpec af ((frameBase s va ||| 0x67).extractLsb' 0 8) 1#8) =
        true := by
      change (!((((frameBase s va ||| 0x67).extractLsb' 0 8) &&& 1#8) == 0)) = true
      bv_kernel
    rw [yes]; rfl

theorem branch_page (h : MapCaller s va sp ret x) (a : PageAt s va sp x 0x205462 y) :
    Cert 2 y (PageAt s va sp x (pageBranch x.ram s va)) := by
  have cell := h.small.pte_area s
  have first : Inside (SlotInit.pages s) (pte s va) 1 := by
    simpa using cell.sub 0 1 (by decide)
  have safe : Inside Inputs (pte s va) 1 := by
    have v := h.small.pte_write s
    exact ⟨first.1,first.2.1,fun p lo hi => .inl (v.2.2 p lo (by omega))⟩
  have read : memLoad y.ram (pte s va) 8 = memLoad x.ram (pte s va) 8 := by
    rw [a.mem]; exact h.saved_pages.load first
  apply Cert.atPc a.pc
  reg_step ip205462 with [test8,a.cell,read]
  · exact safe
  map_cond []
  apply Cert.done
  refine ⟨?_,a.rsp,a.slot,a.delta,a.table,a.cell,a.proc,a.regs,a.mem⟩
  exact page_branch h.tree h.small _

theorem page_to_branch (h : MapCaller s va sp ret x) :
    Cert 31 x (PageAt s va sp x (pageBranch x.ram s va)) := by
  refine (map_checked h.pc h.arg).bind (m := 25) fun _ c => ?_
  refine (save_map h c).bind (m := 19) fun _ a => ?_
  exact (locate_page h a).bind (m := 2) fun _ l => branch_page h l

end Kernel.Proofs.Direct.UserMap
