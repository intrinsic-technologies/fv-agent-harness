import Kernel.Proofs.BorrowFormsGuard
import Kernel.Proofs.BorrowForms
import Kernel.Proofs.BorrowFormsResult

namespace Kernel.Proofs.Direct.Borrow
open X86Proofs NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem ip208ef8 : Site 0x208ef8 (Form.imm32 0xb8 3) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208f00 : Site 0x208f00 (Form.store32 0 (.rip 0x421ad6)) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

def result (x : View) : BitVec 32 := if memLoad x.ram 0x62a9e0 16 = 0 then 2 else 3

structure BootPost (x y : View) : Prop where
  pc : y.pc = 0x208f06
  regs : y.regs = x.put 0 ((result x).setWidth 64)
  flags : y.flags = (sbbSpec (cmpSpec (memLoad x.ram 0x62a9e0 16) 1).CF (3 : BitVec 32) 0).2.store x.flags
  ram : y.ram = memStore x.ram 0x62a9dc (result x)

variable {x y : View}

theorem BootPost.ax (h : BootPost x y) : y.regs[0] = (result x).setWidth 64 := by
  rw [h.regs]
  exact Vector.getElem_set_self (by decide)

theorem BootPost.keep (h : BootPost x y) : KeepsRegs [0] x.regs y.regs := by
  intro j hj ne
  simp at ne
  rw [h.regs]
  exact Vector.getElem_set_ne _ _ (Ne.symm ne)

theorem BootPost.read (h : BootPost x y) : memLoad y.ram 0x62a9dc 32 = result x := by
  rw [h.ram]
  exact read_back _ _ _ (by decide) (by decide)

theorem BootPost.tail (h : BootPost x y) :
    memLoad y.ram 0x62a9e0 16 = memLoad x.ram 0x62a9e0 16 := by
  rw [h.ram]
  exact read_past _ _ _ _ _ (by decide)

theorem store_result {n : Nat} {Q : View → Prop} {pc next : Addr} {d : BitVec 32}
    (site : Site pc (Form.store32 0 (.rip d))) (hd : pc+6+d.signExtend 64 = 0x62a9dc)
    (hf : pc+6 = next) (ip : x.pc = pc)
    (cont : GuardCert n ⟨next,x.regs,x.flags,
      memStore x.ram 0x62a9dc (x.regs[0].setWidth 32)⟩ Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => ?_) (fun _ => ?_)
  · change Inside Workspace (x.pc+6+d.signExtend 64) 4
    rw [ip,hd]
    direct_bounds
  · change SafeJournal (Write.store (x.pc+6+d.signExtend 64) (x.regs[0].setWidth 32)).journal
    rw [ip,hd]
    exact .store (by decide) (by decide)
  · change GuardCert n ⟨x.pc+6,x.regs,x.flags,
      memStore x.ram (x.pc+6+d.signExtend 64) (x.regs[0].setWidth 32)⟩ Q
    rw [ip,hd,hf]
    exact cont

theorem boot (ip : x.pc = 0x208ef0) : GuardCert 4 x (BootPost x) := by
  let tail := memLoad x.ram 0x62a9e0 16
  let fs := (cmpSpec tail 1).store x.flags
  let rs := Vector.set x.regs 0 3
  refine guard_cmp208ef0 ip (.issue ip208ef8 rfl trivial (fun _ => .nil) (fun _ => ?_))
  change GuardCert 2 ⟨0x208efd,rs,fs,x.ram⟩ _
  refine .issue ip208efd rfl trivial (fun _ => .nil) (fun _ => ?_)
  let out := sbbSpec (StatusFlags.ofRFLAGS fs).CF (rs[0].setWidth 32) 0
  change GuardCert 1 ⟨0x208f00,Vector.set rs 0 (out.1.setWidth 64),out.2.store fs,x.ram⟩ _
  have value : out.1 = result x := by
    unfold out fs rs
    rw [StatusFlags.ofRFLAGS_store,Vector.getElem_set_self]
    exact boot_tail tail
  have flags : out.2.store fs = (sbbSpec (cmpSpec tail 1).CF (3 : BitVec 32) 0).2.store x.flags := by
    unfold out fs rs
    rw [StatusFlags.ofRFLAGS_store,Vector.getElem_set_self,Form.overwrite]
    rfl
  have regs : Vector.set rs 0 (out.1.setWidth 64) = x.put 0 ((result x).setWidth 64) := by
    rw [value]
    apply Vector.ext
    intro j hj
    change (Vector.set rs 0 _)[j] = (Vector.set x.regs 0 _)[j]
    by_cases h : j = 0
    · subst j; simp
    · simp [rs,Ne.symm h]
  rw [regs,flags]
  refine store_result (next := 0x208f06) ip208f00 (by decide +kernel) rfl rfl
    (.done ⟨rfl,rfl,rfl,?_⟩)
  change memStore x.ram 0x62a9dc ((Vector.set x.regs 0 ((result x).setWidth 64))[0].setWidth 32) = _
  rw [Vector.getElem_set_self]
  have narrow : ((result x).setWidth 64).setWidth 32 = result x := by
    unfold result
    split <;> rfl
  rw [narrow]

end Kernel.Proofs.Direct.Borrow
