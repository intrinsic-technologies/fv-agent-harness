import Kernel.Proofs.ScheduleRunPick
import Kernel.Proofs.ScheduleRunFirst
import Kernel.Proofs.ScheduleRunCurrent
import Kernel.Proofs.RoleLoaderContext

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {pid : BitVec 32} {m t : Ram}

def offStack (p : Addr) : Prop := ¬ Window 0x1220000 0x20000 p

theorem start_frame (h : First x y) (p : Pick {y with pc := 0x201f30} z) :
    Frame offStack x.ram z.ram := by
  have f : Frame offStack x.ram y.ram := by
    rw [h.ram]
    refine (firstStack_frame x).mono ?_
    unfold offStack Window
    intros
    omega
  apply f.trans
  rw [p.ram]
  refine (pickStack_frame {y with pc := 0x201f30}).mono ?_
  unfold offStack Window
  intros
  omega

theorem boot_controls (hf : Frame offStack m t) (c : RoleLoader.Counters m pid) :
    RoleLoader.Counters t pid := by
  apply c.frame
  refine hf.mono ?_
  unfold RoleLoader.Controls offStack Window
  intros
  omega

theorem boot_outer (h : First x y) (p : Pick {y with pc := 0x201f30} z) :
    memLoad (scanStack z) 0x123ff48 64 = 0x2071e4 := by
  have read : memLoad (scanStack z) 0x123ff48 64 = memLoad z.ram 0x123ff48 64 := by
    direct_readback [scanStack,scanSave]
  rw [read,p.ram]
  change memLoad (pickStack y) 0x123ff48 64 = _
  direct_readback [pickStack,h.ram,firstStack]

structure BootPick (x y : View) : Prop where
  pc : y.pc = 0x201f43
  ax : y.regs[0] = slotNum 0
  sp : y.regs[4] = 0x123ff20
  tf : y.regs[3] = stackTF
  outer : memLoad y.ram 0x123ff48 64 = 0x2071e4
  frame : Frame offStack x.ram y.ram

theorem boot_pick (pc : x.pc = 0x20815d) (sp : x.regs[4] = 0x123ffd0)
    (counters : RoleLoader.Counters x.ram pid)
    (run : memLoad x.ram (fieldAddr 0 688) 32 = 1) :
    Cert 46 x (BootPick x) := by
  apply Cert.bind (m := 30) (first_pick pc sp)
  rintro z ⟨y,h,p⟩
  have fr := start_frame h p
  have rd : memLoad z.ram 0x123ff18 64 = 0x201f43 := by
    rw [p.ram]
    exact word64_at _ _ _
  have active : memLoad z.ram (fieldAddr 0 688) 32 = 1 := by
    refine (fr.load ?_).trans run
    change Inside offStack 0x20d4c0 4
    unfold Inside offStack Window
    exact ⟨by decide,by decide,fun _ lo hi => by simp only [BitVec.reduceToNat] at lo hi; omega⟩
  apply (pick_first p.pc p.sp rd (boot_controls fr counters).current active).weaken
  intro v g
  refine ⟨g.pc,g.ax,g.sp,g.tf.trans p.tf,by rw [g.ram]; exact boot_outer h p,fr.trans ?_⟩
  rw [g.ram]
  refine (scanStack_frame z).mono ?_
  unfold offStack Window
  intros
  omega

theorem boot_restore (h : BootPick x y) (empty : owner y.ram = 0xffffffff) :
    Cert 13 y (AtCall 0 y.ram 0x2074c0 0x201f90 (procAddr 0)) := by
  apply Cert.bind (m := 10) (take_slot h.pc h.ax)
  intro a idx
  apply Cert.bind (m := 5) (test_owner idx)
  intro b test
  have ne : owner y.ram ≠ (slotNum 0).setWidth 32 := by rw [empty]; decide
  apply Cert.bind (m := 2) (owner_miss test h.tf h.sp ne)
  intro d miss
  exact miss.restore empty

structure BootFx (x z : View) : Prop where
  pc : z.pc = 0x2074c0
  sp : z.regs[4] = 0x123ff18
  src : z.regs[7] = procAddr 0
  saved : Locals 0 z.regs
  word : memLoad z.ram 0x123ff18 64 = 0x201f90
  outer : memLoad z.ram 0x123ff48 64 = 0x2071e4
  frame : Frame offStack x.ram z.ram

theorem BootFx.context {i : Fin 16} {entry sp : Addr} (h : BootFx x z)
    (ctx : RoleLoader.Context x.ram i entry sp) : RoleLoader.Context z.ram i entry sp := by
  apply ctx.frame
  refine h.frame.mono ?_
  unfold RoleLoader.ContextRegion RoleLoader.SavedRegion offStack Window
  rw [RoleLoader.proc_nat]
  intros
  omega

theorem boot_to_restore (pc : x.pc = 0x20815d) (sp : x.regs[4] = 0x123ffd0)
    (counters : RoleLoader.Counters x.ram pid)
    (run : memLoad x.ram (fieldAddr 0 688) 32 = 1) :
    Cert 59 x (BootFx x) := by
  apply Cert.bind (m := 13) (boot_pick pc sp counters run)
  intro y h
  apply (boot_restore h (boot_controls h.frame counters).owner).weaken
  intro z call
  refine ⟨call.pc,call.sp,call.src,call.saved,call.word,?_,h.frame.trans ?_⟩
  · rw [call.ram,read_past _ _ _ _ _ (by decide),h.outer]
  refine call.frame.mono ?_
  unfold offStack Window
  intros
  omega

end Kernel.Proofs.Direct.SlotModel.Schedule
