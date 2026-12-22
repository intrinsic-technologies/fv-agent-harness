import Kernel.Proofs.UserMapRunHugeBound
import Kernel.Proofs.PrepPciRegs

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem ip207cb5 : Site 0x207cb5 PrepPci.notEax :=
  ⟨PrepPci.notEax_ok,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip207cb7 : Site 0x207cb7 (PrepPci.testAl 0x85) :=
  ⟨PrepPci.testAl_ok _,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip207cb9 : Site 0x207cb9 (Form.jcc 5 0x32) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

variable {s : Fin 16} {va sp ret : Addr} {m : Ram} {x y : View}

def LargeMapped (m : Ram) (s : Fin 16) (va : Addr) :=
  WordAt m (pde s va) (largeBase s va ||| 0xe7)

theorem LargeMapped.read (h : LargeMapped m s va) :
    memLoad m (pde s va) 64 = largeBase s va ||| 0xe7 := WordAt.read h

theorem LargeMapped.present (h : LargeMapped m s va) : memLoad m (pde s va) 64 ≠ 0 := by
  rw [h.read]
  bv_kernel

theorem Large.cases (h : Large s va) (tree : UserState.Tree m s) :
    memLoad m (pde s va) 64 = 0 ∨ LargeMapped m s va := by
  rcases tree.leaf2M (largeDir va) (largeIdx va) h.dir_lt with empty | full
  · exact .inl empty.read
  · exact .inr full.2

theorem Large.pde_addr (h : Large s va) :
    c6iMetalLayout.slotPml4 s + 0x23000#64 + (bump (largeIndex va) <<< 3) = pde s va := by
  have bound := UserImage.hugePages_bound s
  have ix := h.2
  have base := table_geometry s (p := 35) (by decide)
  have pos := cell_geometry s (p := 35+largeDir va) (by have := h.dir_lt; omega) (largeIdx va)
  rw [scaled,addr_eq]
  change (table s 35 + BitVec.ofNat 64 (8*largeIndex va)).toNat = _
  rw [addr_sum _ _ (by omega),pde,pos.1,base.1]
  simp only [largeDir,largeIdx]
  omega

structure HugeEntry (s : Fin 16) (va sp : Addr) (x y : View) : Prop extends Bounds s va sp x y where
  pc : y.pc = if memLoad x.ram (pde s va) 64 = 0 then 0x207ced else 0x207cbb
  full : y.regs[7] = memLoad x.ram (pde s va) 64

theorem pde_branch (h : Large s va) (tree : UserState.Tree m s) (af : Bool) :
    (if condHolds 5#4 (testSpec af ((notSpec ((memLoad m (pde s va) 64).setWidth 32)).setWidth 8)
        0x85#8) then 0x207ced#64 else 0x207cbb#64) =
    (if memLoad m (pde s va) 64 = 0 then 0x207ced else 0x207cbb) := by
  rcases h.cases tree with empty | full
  · rw [empty]; rfl
  · rw [ite_eq_right full.present,full.read]
    let v := (largeBase s va ||| 0xe7).setWidth 32
    change (if !(((~~~v).setWidth 8 &&& 0x85#8) == 0)
      then 0x207ced#64 else 0x207cbb#64) = _
    unfold v
    bv_kernel

theorem load_pde (h : TranslateCaller s va sp ret x) (a : Indexed s va sp x (limitCheck s va) y)
    (large : Large s va) : Cert 12 y (HugeEntry s va sp x) := by
  have pc : y.pc = 0x207c83 := a.pc.trans (ite_eq_left large.2)
  have input := SlotInit.slot_input s
  have entry := large.pde_input
  have root := a.toLookupFrame.slot h.toLookup
  have rd : memLoad y.ram (pde s va) 64 = memLoad x.ram (pde s va) 64 :=
    (a.tables h.toLookup).load large.pde_area
  have low := SlotInit.high s (p := 35) (by decide)
  simp [table] at low
  apply Cert.atPc pc
  huge_entry [a.slot,a.index,SlotInit.slot_add,root,low,SlotInit.shr_z,large.pde_addr,rd]
  reg_step ip207cb5 with [PrepPci.notEax]
  reg_step ip207cb7 with [PrepPci.testAl]
  direct_jcc ip207cb9 to 0x207ced else 0x207cbb
  apply Cert.done
  refine ⟨⟨⟨?_,?_,a.mem⟩,?_,?_,?_⟩,?_,?_⟩
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simpa using a.base
  · simpa using a.size
  · simpa using a.addr
  · rename_i q
    simpa using pde_branch large h.tree (oracleBit q.oracle)
  · simp

end Kernel.Proofs.Direct.UserMap
