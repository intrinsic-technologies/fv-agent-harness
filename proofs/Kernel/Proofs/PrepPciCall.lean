import Kernel.Proofs.PrepPciReadCode
import Kernel.Proofs.PrepPciSaved
import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepRamGuards

namespace Kernel.Proofs.Direct.PrepPci
open X86 X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {pc target slotAddr : Addr} {x : View} {w : InitialWorld} {l : Loader}
variable {n : Nat} {Q : View → Prop} {op : UInt8} {value : BitVec 32}

theorem Immediate.site (code : Immediate pc op value) (valid : MovImmOpcode op) :
    PrepCert.Site pc (Form.imm32 op value) := by
  refine ⟨PrepCert.Form.imm32_ok _ _ valid,PrepCert.Form.imm32_local _ _,code.1,
    ⟨code.2.1,code.2.2.1⟩,⟨5,.pure,fun _ => false,rfl⟩,?_,by prep_df⟩
  intro y q i hi
  refine PrepCert.upper_set hi ?_ rfl
  simp only [MovImmOpcode,List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Immediate.cert (code : Immediate pc op value) (valid : MovImmOpcode op)
    (ip : x.pc = pc)
    (cont : PrepCert.Cert w l n
      ⟨pc+5,x.put (shortReg op) (value.setWidth 64),x.flags,x.ram⟩ Q) :
    PrepCert.Cert w l (n+1) x Q := by
  refine PrepCert.Cert.issue (code.site valid) ip trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText (x.pc+5)
    rw [ip]
    exact code.2.2.2
  · change PrepCert.Cert w l n ⟨x.pc+5,x.put (shortReg op) (value.setWidth 64),x.flags,x.ram⟩ Q
    rw [ip]
    exact cont

theorem CallCode.site (code : CallCode pc target) :
    PrepCert.Site pc (PrepCert.Form.call (relCall pc target)) :=
  ⟨PrepCert.Form.call_ok _, PrepCert.Form.call_local _,code.1,
    ⟨code.2.2.1,code.2.2.2.1⟩,⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem CallCode.cert (code : CallCode pc target) (dest : inText target)
    (ip : x.pc = pc) (sp : x.sp - 8 = slotAddr)
    (lo : 0x1220000 ≤ slotAddr.toNat) (hi : slotAddr.toNat+8 ≤ 0x1240000) (back : Low x.ram)
    (cont : PrepCert.Cert w l n ⟨target,x.put 4 slotAddr,x.flags,
      memStore x.ram slotAddr (pc+5)⟩ Q) :
    PrepCert.Cert w l (n+1) x Q := by
  refine PrepCert.Cert.call code.site target (pc+5) code.2.1 rfl dest ip ?_ ?_ ?_
  · rw [sp]
    exact PrepRam.stack_store back lo hi
  · rw [sp]
    exact PrepRam.stack_permit _ lo hi
  · rw [sp]
    exact cont

theorem call_width : CallCode 0x20ae31 0x208ac7 := by decide +kernel
theorem call_pci : CallCode 0x20ae3b 0x20b100 := by decide +kernel
theorem leaf_top : Immediate 0x208ac8 0xb8 0x80000000 := by decide +kernel
theorem leaf_bits : Immediate 0x208ad6 0xb8 0x80000008 := by decide +kernel

theorem ip208ac7 : PrepCert.Site 0x208ac7 (PrepCert.Form.push 0x53) :=
  ⟨PrepCert.Form.push_ok _ (by decide),PrepCert.Form.push_local _,by decide +kernel,by decide,
    ⟨1,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

def paStart (x : View) : View :=
  ⟨0x208acd,Vector.set (Vector.set (x.put 4 0x123fee8) 4 0x123fee0) 0 0x80000000,x.flags,widthStack x.ram x.regs⟩

theorem start_width (ip : x.pc = 0x20ae31) (sp : x.sp = 0x123fef0) (back : Low x.ram) :
    PrepCert.Cert w l 3 x (fun y => y = paStart x) := by
  refine call_width.cert (slotAddr := 0x123fee8) (by unfold inText; decide) ip
    (by rw [sp]; rfl) (by decide) (by decide) back ?_
  let saved := memStore x.ram 0x123fee8 (0x20ae36#64)
  have low : Low saved := LoaderSpan.backed_store back _ _
  let rs := Vector.set x.regs 4 (0x123fee8#64)
  have top : rs[4] - 8 = 0x123fee0 := by simp [rs]
  have bx : rs[3] = x.regs[3] := by simp [rs]
  refine PrepCert.Cert.issue (n := 1) ip208ac7 rfl ?_ fun _ => ?_
  · change PrepCert.Store saved (rs[4]-8) 8
    rw [top]
    exact PrepRam.stack_store low (by decide) (by decide)
  · change inText 0x208ac8 ∧ PrepCert.Permit w l (.store (rs[4]-8) rs[3]) ∧
      PrepCert.Cert w l 1 ⟨0x208ac8,Vector.set rs 4 (rs[4]-8),x.flags,
        memStore saved (rs[4]-8) rs[3]⟩ _
    rw [top,bx]
    refine ⟨by unfold inText; decide,PrepRam.stack_permit _ (by decide) (by decide),?_⟩
    exact leaf_top.cert (n := 0) (by decide) rfl (PrepCert.Cert.done rfl)

end Kernel.Proofs.Direct.PrepPci
