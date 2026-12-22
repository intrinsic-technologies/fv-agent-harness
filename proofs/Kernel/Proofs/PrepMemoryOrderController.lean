import Kernel.Proofs.PrepMemoryOrderStart

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m r : Ram} {x y : View}

def StopReg (w : InitialWorld) (l : Loader) (x : View) :=
  x.regs[1].setWidth 32 = spanHi ⟨source l 3,w.elfController.size⟩

theorem test_controller (ip : x.pc = 0x20ab7a) (h : MoveRegs w l x)
    (bank : Bank x.ram) (t : FileTable w l x.ram) :
    PrepCert.Cert w l 5 x (fun y =>
      y.pc = (if pastService w (source l 3) then 0x20ab9a else 0x20ab8e) ∧
      y.ram = controllerSlot l x.ram ∧ StopReg w l y ∧ MoveRegs w l y) := by
  have ptr := t.controller
  simp at ptr
  apply PrepCert.Cert.atPc ip
  prep_step ip20ab7a with [h.bp,ptr]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20ab80 with [h.bp]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20ab86 with [h.bp]
  · exact PrepRam.stack_store bank (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20ab8a with [cmpReg32,h.service]
  prep_jcc ip20ab8c to 0x20ab9a else 0x20ab8e
  refine .done ⟨rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · simpa [StopReg] using t.controllerStop
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.tools
  · simpa using h.len

theorem test_controller_end (ip : x.pc = 0x20ab8e) (h : MoveRegs w l x)
    (stop : StopReg w l x)
    (ok : condHolds 7 (cmpSpec (spanHi ⟨source l 3,w.elfController.size⟩) 0x900000) = false) :
    PrepCert.Cert w l 2 x (fun y =>
      y.pc = 0x20ab9a ∧ y.ram = x.ram ∧ StopReg w l y ∧ MoveRegs w l y) := by
  have branch : condHolds 7 (cmpSpec (x.regs[1].setWidth 32) 0x900000#32) = false := by
    unfold StopReg at stop
    rw [stop]
    exact ok
  apply PrepCert.Cert.atPc ip
  prep_step ip20ab8e with [cmpImm32]
  prep_jcc_near ip20ab94 to 0x20aad8 else 0x20ab9a
  dsimp only
  rw [StatusFlags.ofRFLAGS_store,branch]
  exact .done ⟨rfl,rfl,stop,h.sp,h.bp,h.service,h.tools,h.len⟩

def secondCost (w : InitialWorld) (l : Loader) : Nat :=
  5 + if pastService w (source l 3) then 0 else 2

theorem second_order (hw : valid w) (loader : l.Valid w e m)
    (ip : x.pc = 0x20ab7a) (h : MoveRegs w l x) (same : x.ram = r)
    (input : Indexed w l e m r) :
    PrepCert.Cert w l (secondCost w l) x (fun y =>
      y.pc = 0x20ab9a ∧ y.ram = controllerSlot l r ∧ StopReg w l y ∧ MoveRegs w l y) := by
  subst r
  unfold secondCost
  refine (test_controller ip h input.bank input.table).bind fun _ test => ?_
  obtain ⟨pc,ram,stop,regs⟩ := test
  cases br : pastService w (source l 3) with
  | false =>
    rw [br] at pc
    obtain ⟨_,src⟩ := LoaderSpan.controller loader
    have ok := service_check hw src (.inr rfl) br
    exact (test_controller_end pc regs stop ok).weaken
      fun _ done => ⟨done.1,done.2.1.trans ram,done.2.2⟩
  | true =>
    rw [br] at pc
    exact .done ⟨pc,ram,stop,regs⟩

end Kernel.Proofs.Direct.PrepMemory
