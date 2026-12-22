import Kernel.Proofs.PrepMemoryOrderController
import Kernel.Proofs.PrepMemoryHost

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m r : Ram} {x y : View}

theorem save_tools (hw : valid w) (ip : x.pc = 0x20ab9a) (h : MoveRegs w l x)
    (stop : StopReg w l x) (bank : Bank x.ram)
    (len : (memLoad x.ram 0x123ff84 32).setWidth 64 = bump w.elfTools.size) :
    PrepCert.Cert w l 6 x (fun y =>
      y.pc = (if beforeTools w l then 0x20abbf else 0x20abb2) ∧
      y.ram = toolsSlots w x.ram ∧ MoveRegs w l y) := by
  have endVal := tools_end hw
  simp at len endVal
  unfold StopReg at stop
  apply PrepCert.Cert.atPc ip
  prep_step ip20ab9a with [h.bp,len]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20ab9d with [h.bp]
  · exact PrepRam.stack_store bank (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20aba1 with [addEax,endVal]
  prep_step ip20aba6 with [h.bp]
  · exact PrepRam.stack_store (LoaderSpan.backed_store bank _ _) (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20abaa with [cmpImm32,stop]
  prep_jcc ip20abb0 to 0x20abbf else 0x20abb2
  refine .done ⟨rfl,rfl,?_,?_,?_,?_,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.tools
  · simpa using h.len

theorem final_cmp (ip : x.pc = 0x20abb6) (h : MoveRegs w l x) (bank : Bank x.ram)
    (ok : condHolds 2 (cmpSpec (x.regs[0].setWidth 32) (memLoad x.ram 0x123ffc0 32)) = false) :
    PrepCert.Cert w l 2 x (fun y => y.pc = 0x20abbf ∧ y.ram = x.ram ∧ MoveRegs w l y) := by
  have ea : x.regs[5] + (0xd0#8).signExtend 64 = 0x123ffc0 := by rw [h.bp]; rfl
  refine PrepCert.Cert.issue ip20abb6.site ip ?_ fun _ => ?_
  · change PrepCert.Read x.ram (x.regs[5] + (0xd0#8).signExtend 64) 4
    rw [ea]
    exact PrepRam.stack_read bank (by decide) (by decide)
  change inText (x.pc+3) ∧ True ∧ PrepCert.Cert w l 1
    ⟨x.pc+3,x.regs,(cmpSpec (x.regs[0].setWidth 32)
      (memLoad x.ram (x.regs[5] + (0xd0#8).signExtend 64) 32)).store x.flags,x.ram⟩ _
  rw [ip,ea]
  refine ⟨by unfold inText; decide,trivial,?_⟩
  prep_jcc_near ip20abb9 to 0x20aad1 else 0x20abbf
  dsimp only
  rw [StatusFlags.ofRFLAGS_store,ok]
  exact .done ⟨rfl,rfl,h.sp,h.bp,h.service,h.tools,h.len⟩

theorem final_load (ip : x.pc = 0x20abb2) (h : MoveRegs w l x) (bank : Bank x.ram) :
    PrepCert.Cert w l 1 x (fun y =>
      y.pc = 0x20abb6 ∧ y.ram = x.ram ∧ y.regs[0] = memLoad x.ram 0x123ffb8 64 ∧ MoveRegs w l y) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20abb2 with [h.bp]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  refine .done ⟨rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.tools
  · simpa using h.len

theorem last_order (hw : valid w) (loader : l.Valid w e m) (ip : x.pc = 0x20abb2)
    (h : MoveRegs w l x) (ram : x.ram = orderSlots w l r) (input : Indexed w l e m r)
    (br : beforeTools w l = false) :
    PrepCert.Cert w l 3 x (fun y => y.pc = 0x20abbf ∧ Files w l e m y) := by
  have f := input.files (y := x) ram h.sp h.bp h.service h.tools h.len
  refine (final_load ip h f.bank).bind (k := 2) fun z test => ?_
  obtain ⟨pc,same,ax,regs⟩ := test
  have ok : condHolds 2 (cmpSpec (z.regs[0].setWidth 32) (memLoad z.ram 0x123ffc0 32)) = false := by
    rw [same,ax,low_dword _ 0x123ffc0 (by decide),f.slots.controller,f.slots.toolsEnd]
    exact tools_check hw loader br
  apply (final_cmp pc regs (same.symm ▸ f.bank) ok).weaken
  rintro y ⟨dest,eq,g⟩
  exact ⟨dest,input.files (y := y) (eq.trans (same.trans ram)) g.sp g.bp g.service g.tools g.len⟩

def thirdCost (w : InitialWorld) (l : Loader) : Nat := 6 + if beforeTools w l then 0 else 3

theorem third_order (hw : valid w) (loader : l.Valid w e m)
    (ip : x.pc = 0x20ab9a) (h : MoveRegs w l x) (stop : StopReg w l x)
    (ram : x.ram = controllerSlot l r) (input : Indexed w l e m r) :
    PrepCert.Cert w l (thirdCost w l) x (fun y => y.pc = 0x20abbf ∧ Files w l e m y) := by
  have bank : Bank x.ram := by
    rw [ram,controllerSlot]
    exact LoaderSpan.backed_store input.bank _ _
  have len : (memLoad x.ram 0x123ff84 32).setWidth 64 = bump w.elfTools.size := by
    rw [ram]
    exact controllerSlot.tools input.table
  unfold thirdCost
  refine (save_tools hw ip h stop bank len).bind fun y test => ?_
  obtain ⟨pc,eq,g⟩ := test
  have image : y.ram = orderSlots w l r := eq.trans (congrArg (toolsSlots w) ram)
  cases br : beforeTools w l with
  | false =>
    rw [br] at pc
    exact last_order hw loader pc g image input br
  | true =>
    rw [br] at pc
    exact .done ⟨pc,input.files (y := y) image g.sp g.bp g.service g.tools g.len⟩

def indexedCost (w : InitialWorld) (l : Loader) : Nat :=
  firstCost w l + (secondCost w l + (thirdCost w l + filesCost w l))

theorem indexed_run (hw : valid w) (loader : l.Valid w e m)
    (base : WordAt m 0x20d000 0x100000000) (high : HighBank m)
    (ip : x.pc = 0x20ab4c) (sp : x.regs[4] = 0x123fef0)
    (bp : x.regs[5] = 0x123fff0) (h : Indexed w l e m x.ram) :
    PrepCert.Cert w l (indexedCost w l) x (Written w l e m) := by
  unfold indexedCost
  refine (first_order hw loader ip sp bp h).bind fun _ first => ?_
  refine (second_order hw loader first.1 first.2.2 first.2.1 h).bind fun _ second => ?_
  obtain ⟨pc,ram,stop,regs⟩ := second
  refine (third_order hw loader pc regs stop ram h).bind fun _ third => ?_
  exact files_run hw loader base high third.1 third.2

end Kernel.Proofs.Direct.PrepMemory
