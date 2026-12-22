import Kernel.Proofs.PrepMemoryOrderStack
import Kernel.Proofs.PrepMemoryOrderSites
import Kernel.Proofs.PrepMapCompareLift

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m r : Ram} {x y : View}

structure MoveRegs (w : InitialWorld) (l : Loader) (x : View) : Prop where
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  service : x.regs[3] = bump (0x900000+w.elfService.size)
  tools : x.regs[14] = source l 1
  len : x.regs[15] = bump w.elfService.size

theorem load_order (hw : valid w) (ip : x.pc = 0x20ab4c) (sp : x.regs[4] = 0x123fef0)
    (bp : x.regs[5] = 0x123fff0) (bank : Bank x.ram) (t : FileTable w l x.ram) :
    PrepCert.Cert w l 4 x (fun y => y.pc = 0x20ab65 ∧ y.ram = x.ram ∧ MoveRegs w l y) := by
  have sz := t.serviceSize
  simp at sz
  apply PrepCert.Cert.atPc ip
  prep_step ip20ab4c with [bp,sz]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20ab50 with [lea32X,sz]
  prep_step ip20ab57 with [bp]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20ab5e
  refine .done ⟨rfl,rfl,?_,?_,?_,?_,?_⟩
  · simpa using sp
  · simpa using bp
  · simpa [leaSpec] using service_end hw
  · simpa using t.tools
  · simp

theorem test_tools (ip : x.pc = 0x20ab65) (h : MoveRegs w l x) :
    PrepCert.Cert w l 2 x (fun y =>
      y.pc = (if pastService w (source l 1) then 0x20ab7a else 0x20ab6a) ∧
      y.ram = x.ram ∧ MoveRegs w l y) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20ab65 with [cmpReg32X,h.tools,h.service]
  prep_jcc ip20ab68 to 0x20ab7a else 0x20ab6a
  refine .done ⟨rfl,rfl,h.sp,h.bp,h.service,h.tools,h.len⟩

theorem test_tools_end (ip : x.pc = 0x20ab6a) (h : MoveRegs w l x) (bank : Bank x.ram)
    (ok : condHolds 7 (cmpSpec (memLoad x.ram 0x123ff5c 32) 0x900000) = false) :
    PrepCert.Cert w l 2 x (fun y => y.pc = 0x20ab7a ∧ y.ram = x.ram ∧ MoveRegs w l y) := by
  have ea : x.regs[5] + (0xffffff6c#32).signExtend 64 = 0x123ff5c := by rw [h.bp]; rfl
  refine PrepCert.Cert.issue ip20ab6a.site ip ?_ fun _ => ?_
  · change PrepCert.Read x.ram (x.regs[5] + (0xffffff6c#32).signExtend 64) 4
    rw [ea]
    exact PrepRam.stack_read bank (by decide) (by decide)
  change inText (x.pc+10) ∧ True ∧ PrepCert.Cert w l 1
    ⟨x.pc+10,x.regs,(cmpSpec (memLoad x.ram (x.regs[5] + (0xffffff6c#32).signExtend 64) 32)
      0x900000).store x.flags,x.ram⟩ _
  rw [ip,ea]
  refine ⟨by unfold inText; decide,trivial,?_⟩
  prep_jcc_near ip20ab74 to 0x20aad8 else 0x20ab7a
  dsimp only
  rw [StatusFlags.ofRFLAGS_store,ok]
  exact .done ⟨rfl,rfl,h.sp,h.bp,h.service,h.tools,h.len⟩

def firstCost (w : InitialWorld) (l : Loader) : Nat :=
  4 + (2 + if pastService w (source l 1) then 0 else 2)

theorem first_order (hw : valid w) (loader : l.Valid w e m)
    (ip : x.pc = 0x20ab4c) (sp : x.regs[4] = 0x123fef0)
    (bp : x.regs[5] = 0x123fff0) (h : Indexed w l e m x.ram) :
    PrepCert.Cert w l (firstCost w l) x (fun y =>
      y.pc = 0x20ab7a ∧ y.ram = x.ram ∧ MoveRegs w l y) := by
  unfold firstCost
  refine (load_order hw ip sp bp h.bank h.table).bind fun _ start => ?_
  refine (test_tools start.1 start.2.2).bind fun y test => ?_
  obtain ⟨pc,ram,regs⟩ := test
  have same := ram.trans start.2.1
  cases br : pastService w (source l 1) with
  | false =>
    rw [br] at pc
    obtain ⟨_,src⟩ := LoaderSpan.tools loader
    have ok := service_check hw src (.inl rfl) br
    refine (test_tools_end pc regs (same.symm ▸ h.bank) ?_).weaken
      fun _ done => ⟨done.1,done.2.1.trans same,done.2.2⟩
    rw [same,h.table.toolsStop]
    exact ok
  | true =>
    rw [br] at pc
    exact .done ⟨pc,same,regs⟩

end Kernel.Proofs.Direct.PrepMemory
