import Kernel.Proofs.NicAdminPollTest
import Kernel.Proofs.DwordCompareRegs
import Kernel.Proofs.ReadFamilyWord

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicAdmin.Probe (Branch near)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View}

def resultPC (x : View) (zero nonzero : Addr) : Addr :=
  if x.regs[0].setWidth 32 = 0 then zero else nonzero

theorem testNear {start : Addr} {d : BitVec 32}
    (test : Site start (PrepMap.test32 0xc0)) (jump : Site (start+2) (Form.jcc32 4 d))
    (pass : Addr) (dest : start+2+6+d.signExtend 64 = 0x208ed0)
    (fall : start+2+6 = pass) (ip : x.pc = start) :
    GuardCert 2 x (Branch (resultPC x 0x208ed0 pass) x) := by
  apply GuardCert.atPc ip
  refine .issue test rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨start+2,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine near jump 0x208ed0 pass dest fall (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq,resultPC] <;> rfl

theorem ip208f91 : Site 0x208f91 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208f93 : Site 0x208f93 (Form.jcc32 4 0xffffff37) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem txCqResult (ip : x.pc = 0x208f91) :
    GuardCert 2 x (Branch (resultPC x 0x208ed0 0x208f99) x) :=
  testNear ip208f91 ip208f93 0x208f99 (by decide +kernel) (by decide) ip

theorem ip209028 : Site 0x209028 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20902a : Site 0x20902a (Form.jcc32 4 0xfffffea0) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem txSqResult (ip : x.pc = 0x209028) :
    GuardCert 2 x (Branch (resultPC x 0x208ed0 0x209030) x) :=
  testNear ip209028 ip20902a 0x209030 (by decide +kernel) (by decide) ip

theorem ip20909d : Site 0x20909d (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20909f : Site 0x20909f (Form.jcc32 4 0xfffffe2b) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem rxCqResult (ip : x.pc = 0x20909d) :
    GuardCert 2 x (Branch (resultPC x 0x208ed0 0x2090a5) x) :=
  testNear ip20909d ip20909f 0x2090a5 (by decide +kernel) (by decide) ip

theorem ip209134 : Site 0x209134 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209136 : Site 0x209136 (Form.jcc32 4 0xfffffd94) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem rxSqResult (ip : x.pc = 0x209134) :
    GuardCert 2 x (Branch (resultPC x 0x208ed0 0x20913c) x) :=
  testNear ip209134 ip209136 0x20913c (by decide +kernel) (by decide) ip

theorem ip208e96 : Site 0x208e96 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208e98 : Site 0x208e98 (Form.jcc 4 0x36) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem attributeResult (ip : x.pc = 0x208e96) :
    GuardCert 2 x (Branch (resultPC x 0x208ed0 0x208e9a) x) := by
  apply GuardCert.atPc ip
  refine .issue ip208e96 rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨0x208e98,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine GuardCert.jcc ip208e98 0x208ed0 0x208e9a (by decide) (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq,resultPC] <;> rfl

theorem ip208ecc : Site 0x208ecc (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208ece : Site 0x208ece (Form.jcc 4 0x54) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem matchResult (ip : x.pc = 0x208ecc) :
    GuardCert 2 x (Branch (resultPC x 0x208f24 0x208ed0) x) := by
  apply GuardCert.atPc ip
  refine .issue ip208ecc rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨0x208ece,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine GuardCert.jcc ip208ece 0x208f24 0x208ed0 (by decide) (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq,resultPC] <;> rfl

structure Depth (next : Addr) (x y : View) : Prop where
  pc : y.pc = next
  regs : y.regs = x.put 0 256
  ram : y.ram = x.ram

theorem ip208f99 : Site 0x208f99 (Form.read16 0 (.base 5 (.d32 0xffffff12))) :=
  Form.read16_site _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide +kernel)

theorem ip208fa5 : Site 0x208fa5 (Form.jcc32 5 0xffffff25) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem txDepth (ip : x.pc = 0x208f99) (bp : x.regs[5] = 0x123ffd0)
    (depth : memLoad x.ram 0x123fee2 16 = 256) :
    GuardCert 3 x (Depth 0x208fab x) := by
  apply GuardCert.atPc ip
  guard_step ip208f99 with [bp,Form.read16,Form.zeroLoad]
  · direct_guard []
  change GuardCert 2 ⟨0x208fa0,x.put 0 ((memLoad x.ram 0x123fee2 16).setWidth 64),x.flags,x.ram⟩ _
  rw [depth]
  refine .issue DwordCompare.ip208fa0 rfl trivial (fun _ => .nil) fun _ => ?_
  change GuardCert 1 ⟨0x208fa5,x.put 0 256,
    (cmpSpec ((x.put 0 256)[0].setWidth 32) 256).store x.flags,x.ram⟩ _
  refine near ip208fa5 0x208ed0 0x208fab (by decide +kernel) (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp [StatusFlags.ofRFLAGS_store,View.put] <;> decide

theorem ip2090a5 : Site 0x2090a5 (Form.read16 0 (.base 5 (.d32 0xffffff12))) :=
  Form.read16_site _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide +kernel)

theorem ip2090b1 : Site 0x2090b1 (Form.jcc32 5 0xfffffe19) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem rxDepth (ip : x.pc = 0x2090a5) (bp : x.regs[5] = 0x123ffd0)
    (depth : memLoad x.ram 0x123fee2 16 = 256) :
    GuardCert 3 x (Depth 0x2090b7 x) := by
  apply GuardCert.atPc ip
  guard_step ip2090a5 with [bp,Form.read16,Form.zeroLoad]
  · direct_guard []
  change GuardCert 2 ⟨0x2090ac,x.put 0 ((memLoad x.ram 0x123fee2 16).setWidth 64),x.flags,x.ram⟩ _
  rw [depth]
  refine .issue DwordCompare.ip2090ac rfl trivial (fun _ => .nil) fun _ => ?_
  change GuardCert 1 ⟨0x2090b1,x.put 0 256,
    (cmpSpec ((x.put 0 256)[0].setWidth 32) 256).store x.flags,x.ram⟩ _
  refine near ip2090b1 0x208ed0 0x2090b7 (by decide +kernel) (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp [StatusFlags.ofRFLAGS_store,View.put] <;> decide

end Kernel.Proofs.Direct.NicExec.Queue
