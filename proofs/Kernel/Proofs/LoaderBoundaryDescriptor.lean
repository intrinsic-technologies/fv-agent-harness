import Kernel.Proofs.LoaderBoundarySites
import Kernel.Proofs.DwordCompareRegs
import Kernel.Proofs.PrepMemoryRegs
import Kernel.Proofs.PrepPciLatch
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.DirectRegs
import Kernel.Proofs.RoleLoaderBoot

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem ip20817e : Direct.Site 0x20817e (Direct.Form.move32 0xf8) :=
  ⟨Direct.Form.move32_ok _ rfl,Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208180 : Direct.Site 0x208180 (PrepPci.shl32 0xe0 0x15) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208183 : Direct.Site 0x208183 (PrepMemory.addEax 0x900000) :=
  ⟨PrepMemory.addEax_ok _,Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20818b : Direct.Site 0x20818b (Direct.Form.jcc 5 0x55) :=
  ⟨Direct.Form.jcc_ok _ _,Direct.Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208191 : Direct.Site 0x208191 (PrepMap.sub32X 0x45 0xfc) :=
  ⟨PrepMap.sub32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208194 : Direct.Site 0x208194 (Direct.Form.jcc 6 0x4c) :=
  ⟨Direct.Form.jcc_ok _ _,Direct.Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20819d : Direct.Site 0x20819d (Direct.Form.jcc 3 0x43) :=
  ⟨Direct.Form.jcc_ok _ _,Direct.Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem Cert.fall {n : Nat} {x : View} {Q : View → Prop} {pc : Addr}
    {cc : BitVec 4} {disp : BitVec 8} (site : Direct.Site pc (Direct.Form.jcc cc disp))
    (ip : x.pc = pc) (no : condHolds cc (StatusFlags.ofRFLAGS x.flags) = false)
    (rest : Cert n ⟨pc+2,x.regs,x.flags,x.ram⟩ Q) : Cert (n+1) x Q := by
  refine .issue (.ofDirect site) ip (fun h => (Bool.noConfusion (no.symm.trans h))) fun _ => ?_
  simp only [Direct.Form.jcc,Effect.apply,Write.ram,ip,no,Bool.false_eq_true,ite_false]
  exact rest

structure Descriptor (w : InitialWorld) (role : RoleLoader.Role) (x y : View) : Prop where
  pc : y.pc = 0x20819f
  ax : y.regs[0] = role.source
  src : y.regs[15] = role.source
  len : y.regs[12] = BitVec.ofNat 64 (role.bytes w).size
  rest : ∀ j : Nat, ∀ h : j < 32, j ≠ 0 → j ≠ 15 → j ≠ 12 → y.regs[j] = x.regs[j]
  ram : y.ram = x.ram

theorem shiftValue (f : StatusFlags) (ofl af : Bool) (c : Nat) (v : BitVec 32) :
    (shlSpec f ofl af c v).1 = v <<< c := rfl

theorem checkDescriptor {w : InitialWorld} {x : View} (role : RoleLoader.Role)
    (img : RoleLoader.Image w role x.ram) (pc : x.pc = 0x20817b)
    (di : x.regs[7] = BitVec.ofNat 64 role.slot.val) (si : x.regs[6] = role.desc) :
    Cert 11 x (Descriptor w role x) := by
  let lo := memLoad x.ram role.desc 32
  let hi := memLoad x.ram (role.desc + 4) 32
  have src : lo = BitVec.ofNat 32 role.source.toNat := img.low.ram rfl
  have base : lo.setWidth 64 = role.source := by rw [src]; cases role <;> rfl
  have checks := img.arguments
  have nonempty : condHolds 6 (subSpec hi lo).2 = false := by
    change condHolds 6 (cmpSpec hi lo) = false
    rw [PrepParams.cmp_jbe,decide_eq_false_iff_not]
    exact Nat.not_le.mpr checks.2.1
  have limit : condHolds 3 (cmpSpec (hi-lo) 0x180001) = false := by
    rw [PrepParams.cmp_jae,decide_eq_false_iff_not]
    exact Nat.not_le.mpr checks.2.2.2
  have len : (hi-lo).setWidth 64 = BitVec.ofNat 64 (role.bytes w).size := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,show (hi-lo).toNat = _ from checks.2.2.1]
  apply Cert.atPc pc
  refine .issue ip20817b rfl ?_ fun _ => ?_
  · change Inside Inputs (x.regs[6] + 0) 4
    rw [si]
    exact (descriptor role).sub 0 4 (by decide)
  refine .issue (.ofDirect ip20817e) rfl trivial fun _ => ?_
  refine .issue (.ofDirect ip208180) rfl trivial fun _ => ?_
  refine .issue (.ofDirect ip208183) rfl trivial fun _ => ?_
  refine .issue (.ofDirect DwordCompare.ip208188) rfl trivial fun _ => ?_
  refine Cert.fall ip20818b rfl ?_ ?_
  · direct_regs [Form.load32X,PrepPci.shl32,PrepMemory.addEax,PrepMap.cmpReg32X,
      StatusFlags.ofRFLAGS_store,shiftValue,si,di,img.low.ram rfl]
    cases role <;> rfl
  direct_regs [Form.load32X,PrepPci.shl32,PrepMemory.addEax,PrepMap.cmpReg32X,
    shiftValue,si,di]
  refine .issue ip20818d rfl ?_ fun _ => ?_
  · direct_regs [Form.load32X,si]
    exact (descriptor role).sub 4 4 (by decide)
  refine .issue (.ofDirect ip208191) rfl trivial fun _ => ?_
  refine Cert.fall ip208194 rfl ?_ ?_
  · direct_regs [Form.load32X,PrepMap.sub32X,si,StatusFlags.ofRFLAGS_store]
    exact nonempty
  refine .issue (.ofDirect DwordCompare.ip208196) rfl trivial fun _ => ?_
  refine Cert.fall ip20819d rfl ?_ (.done ?_)
  · direct_regs [Form.load32X,PrepMap.sub32X,PrepMap.cmpImm32X,si,StatusFlags.ofRFLAGS_store]
    exact limit
  direct_regs [Form.load32X,PrepMap.sub32X,PrepMap.cmpImm32X,si]
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
    cases role <;> rfl
  · simpa using base
  · simp
    exact len
  · intro j hj h0 h15 h12
    simp [Ne.symm h0,Ne.symm h15,Ne.symm h12]

end Kernel.Proofs.Direct.LoaderBoundary
