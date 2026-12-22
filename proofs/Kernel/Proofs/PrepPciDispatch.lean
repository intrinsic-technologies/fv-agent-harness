import Kernel.Proofs.PrepPciPa
import Kernel.Proofs.PrepPciFrame
import Kernel.Proofs.PrepPciReadbacks
import Kernel.Proofs.PrepPciExit
import Kernel.Proofs.PrepPciScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Began (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x20b10b
  sp : x.sp = 0x123fec0
  kept : Kept 0x123fef0 m x.ram
  saved : ∃ rs, Saved rs x.ram ∧ rs[5] = 0x123fff0

variable {x y : View} {m : Ram} {g : Setup} {p : Pci}

theorem begin_pci (ip : x.pc = 0x20ae31) (sp : x.sp = 0x123fef0)
    (bp : x.regs[5] = 0x123fff0) (back : Low x.ram) :
    Block g x {} (fun y p => Began x.ram y ∧ p = {}) := by
  refine Block.bind (PaQuery.run (g := g) (p := {}) ip sp back) ?_
  rintro t q ⟨check,rfl⟩
  have kept : Kept 0x123fef0 x.ram t.ram := by rw [check.ram]; exact width_kept back _
  refine Block.cert (enter_pci check.pc check.sp kept.back) ?_
  rintro u ⟨pc,stack,mem⟩
  exact Block.done ⟨⟨pc,stack,by rw [mem]; exact kept.trans (pci_kept kept.back _),
    t.regs,by rw [mem]; exact pci_saved _ _,check.bpEq.trans bp⟩,rfl⟩

theorem Began.finish (start : Began m x) (out : Configured g x.ram y p)
    (key : memLoad m 0x123ffa0 64 = bump (g.w.payload 3).size) :
    Block g y p (Result g m) := by
  obtain ⟨rs,save,bp⟩ := start.saved
  have kept := start.kept.trans (out.kept.raise (by decide))
  refine Block.cert (return_pci out.ip out.sp out.kept.back (save.keep out.kept)) ?_
  rintro z ⟨ip,sp,rbp,ax,mem⟩
  have frame : Kept 0x123fef0 m z.ram := by rw [mem]; exact kept
  refine Block.cert (caller ip sp (rbp.trans bp) frame.back (frame.key.trans key)) ?_
  rintro u ⟨stack,value,ram,yes,no⟩
  refine Block.done ⟨stack,by rw [ram]; exact frame,?_⟩
  rcases out.out with ⟨bx,cfg,ok⟩ | ⟨bx,cmd,bars,bad⟩
  · exact .inl ⟨yes (by rw [ax,bx]; rfl),value,cfg,ok⟩
  · exact .inr ⟨no (by rw [ax,bx]; rfl),cmd,bars,bad⟩

theorem dispatch (ip : x.pc = 0x20b10b) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x {} (fun y p => Configured g x.ram y p ∨
      (Tests g.h ∧ Scan g.h 32 ∧ Measured g x.ram y p)) := by
  refine Block.bind (enumerate (g := g) ip sp back) ?_
  intro y p out
  obtain ⟨addr,rfl⟩ := out.reset
  rcases out.out with ⟨pc,tests,scan⟩ | ⟨fail,bad⟩
  · refine Block.bind (original_run (g := g) (a := addr) pc out.sp out.kept.back) ?_
    intro z q written
    have kept := out.kept.trans written.kept
    rw [written.pci]
    refine Block.weaken (measure_run (g := g) (a := barAddr 5) written.ip written.sp kept.back) ?_
    intro t r found
    exact .inr ⟨tests,scan,found.sp,kept.trans found.kept,found.pci,found.out⟩
  · refine Block.done (.inl ⟨fail,out.sp,out.kept,.inr ⟨out.bx,rfl,rfl,?_⟩⟩)
    intro ok
    have facts := (supported g.contract).mpr ok
    exact bad ⟨facts.1,facts.2.1⟩

end Kernel.Proofs.Direct.PrepPci
