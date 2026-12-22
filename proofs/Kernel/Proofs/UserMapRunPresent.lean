import Kernel.Proofs.UserMapRunReturn
import Kernel.Proofs.PrepMapExtra
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.BranchNear

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem ip207bf4 : Site 0x207bf4 (PrepMap.not32 0xd7) :=
  ⟨PrepMap.not32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip207bf6 : Site 0x207bf6 (PrepCert.Form.testByteX 0x40 0xc7 5) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testByteX_raw 0x40 0xc7 5 (by unfold RexPrefix; decide) rfl rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207bfa : Site 0x207bfa (Form.jcc32 5 0xed) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

structure Tested (s : Fin 16) (va sp : Addr) (x y : View) : Prop extends Bounds s va sp x y where
  pc : y.pc = if memLoad x.ram (pte s va) 64 = 0 then 0x207ced else 0x207c00
  full : y.regs[0] = memLoad x.ram (pte s va) 64

variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem pte_branch (a : Loaded s va sp x y) (h : TranslateCaller s va sp ret x)
    (small : Small va) (af : Bool) :
    (if condHolds 5#4 (testSpec af (((notSpec (y.regs[7].setWidth 32)).setWidth 64).setWidth 8)
        5#8) then 0x207ced#64 else 0x207c00#64) =
    (if memLoad x.ram (pte s va) 64 = 0 then 0x207ced else 0x207c00) := by
  rw [a.low]
  rcases h.tree.leaf4K (dir va) (idx va) small.dir_lt with empty | mapped
  · have zero : memLoad x.ram (pte s va) 64 = 0 := empty.read
    rw [zero]; rfl
  · have m : Mapped x.ram s va := mapped
    rw [ite_eq_right m.present,m.read]
    let v := ((((frameBase s va ||| 0x67).setWidth 32).setWidth 64).setWidth 32)
    change (if !((((~~~v).setWidth 64).setWidth 8 &&& 5#8) == 0)
      then 0x207ced#64 else 0x207c00#64) = _
    unfold v
    bv_kernel

theorem test_pte (h : TranslateCaller s va sp ret x) (a : Loaded s va sp x y)
    (small : Small va) : Cert 3 y (Tested s va sp x) := by
  apply Cert.atPc a.pc
  reg_step ip207bf4 with [PrepMap.not32]
  reg_step ip207bf6 with [PrepCert.Form.testByteX]
  direct_jcc32 ip207bfa to 0x207ced else 0x207c00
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
    simpa using pte_branch a h small (oracleBit q.oracle)
  · simpa using a.full

theorem Tested.hole (a : Tested s va sp x y) (h : TranslateCaller s va sp ret x)
    (small : Small va) (empty : memLoad x.ram (pte s va) 64 = 0) :
    Cert 3 y (Translated s va sp ret x) :=
  lookup_zero h.toLookup a.toLookupFrame (a.pc.trans (ite_eq_left empty))
    (by rw [translatePA,ite_eq_left small,ite_eq_left empty])

end Kernel.Proofs.Direct.UserMap
