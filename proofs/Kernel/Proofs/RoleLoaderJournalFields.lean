import Kernel.Proofs.RoleLoaderJournalClear
import Kernel.Proofs.RoleLoaderPublish

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {r : Role} {w : InitialWorld} {x y z t a : View} {i : Fin 16}

theorem put_runnable (pc : x.pc = 0x200e1d) (reg : InitRegs r x) :
    GuardCert 1 x (fun y => y.pc = 0x200e28 ∧ y.regs = x.regs ∧ y.ram = runnable r x.ram) := by
  apply GuardCert.atPc pc
  refine GuardCert.issue ip200e1d rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals direct_regs [Form.storeImm32,Form.store32X,reg.offset,field688]
  · exact (proc_inside _).sub 688 4 (by decide)
  · exact ((proc_off r.slot).sub 688 4 (by decide) (by decide)).store _
  exact .done ⟨rfl,rfl,rfl⟩

theorem put_id (pc : x.pc = 0x200e37) (reg : InitRegs r x) :
    GuardCert 3 x (fun y => y.pc = 0x200e4c ∧ y.regs = x.regs ∧
      y.ram = withId r x.ram (x.regs[0].setWidth 32)) := by
  apply GuardCert.atPc pc
  refine GuardCert.issue ip200e37 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals direct_regs [Form.storeImm32,Form.store32X,reg.offset,field692]
  · exact (proc_inside _).sub 692 4 (by decide)
  · exact ((proc_off r.slot).sub 692 4 (by decide) (by decide)).store _
  refine GuardCert.issue ip200e3e rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals direct_regs [Form.storeImm32,Form.store32X,reg.offset,field700,reg.uid]
  · exact (proc_inside _).sub 700 4 (by decide)
  · exact ((proc_off r.slot).sub 700 4 (by decide) (by decide)).store _
  refine GuardCert.issue ip200e45 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals direct_regs [Form.storeImm32,Form.store32X,reg.offset,field704,reg.net]
  · exact (proc_inside _).sub 704 4 (by decide)
  · exact ((proc_off r.slot).sub 704 4 (by decide) (by decide)).store _
  exact .done ⟨rfl,rfl,rfl⟩

theorem put_permissions (pc : x.pc = 0x200e4c) (reg : InitRegs r x)
    (fs : memLoad x.ram 0x123ff64#64 32 = r.fs.setWidth 32)
    (fork : memLoad x.ram 0x123ff60#64 32 = r.fs.setWidth 32) :
    GuardCert 4 x (fun y => y.pc = 0x200e60 ∧ KeepsRegs [0,1] x.regs y.regs ∧
      y.ram = memStore (memStore x.ram (proc r.slot + 708) (r.fs.setWidth 32))
        (proc r.slot + 712) (r.fs.setWidth 32)) := by
  have read : memLoad (memStore x.ram (proc r.slot + 708#64) (r.fs.setWidth 32))
      0x123ff60#64 32 = r.fs.setWidth 32 := by
    refine ((keep_stack r.slot 708 (by decide) _ (Frame.refl _)).load ?_).trans fork
    simp [Inside,Window]; intros; omega
  apply GuardCert.atPc pc
  journal_direct_step ip200e4c with []
  · direct_guard [reg.bp]
  refine GuardCert.issue ip200e4f rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals direct_regs [Form.storeImm32,Form.store32X,reg.bp,fs,reg.offset,field708]
  · exact (proc_inside _).sub 708 4 (by decide)
  · exact ((proc_off r.slot).sub 708 4 (by decide) (by decide)).store _
  journal_direct_step ip200e56 with []
  · direct_guard [reg.bp]
  refine GuardCert.issue ip200e59 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals direct_regs [Form.storeImm32,Form.store32X,reg.bp,read,reg.offset,field712]
  · exact (proc_inside _).sub 712 4 (by decide)
  · exact ((proc_off r.slot).sub 712 4 (by decide) (by decide)).store _
  apply GuardCert.done
  refine ⟨rfl,?_,rfl⟩
  intro j hj exclude
  simp at exclude
  simp (disch := omega)

end Kernel.Proofs.Direct.RoleLoader.Journal
