import Kernel.Proofs.UserMapRunUnmapPlan
import Kernel.Proofs.RegistryUnmap
import Kernel.Proofs.SlotModelTrapCert

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure LiveUnmap (s : Fin 16) (bp ret : Addr) (x z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = bp+16
  regs : KeepsRegs [0,1,2,4,6,7,8] x.regs z.regs
  fetch : memLoad z.ram (bp+8) 64 = ret
  installed : SlotInit.Installed s z.ram
  count : WordAt z.ram (countAddr s) 0
  cur : memLoad z.ram 0x20d1f0 32 = memLoad x.ram 0x20d1f0 32
  cr3 : memLoad z.ram (cr3Addr s) 64 = memLoad x.ram (cr3Addr s) 64
  frame : Frame (fun a => outsideReset s bp a ∧ Inputs a) x.ram z.ram

variable {s t : Fin 16} {bp ret : Addr} {x y z : View} {a : Addr}

theorem UnmapDone.live (p : UnmapDone s bp ret x y) (h : UnmapCaller s bp ret x)
    (mt : Matches y z) : LiveUnmap s bp ret x z := by
  obtain ⟨inst,cnt,frame⟩ := p.actual mt
  exact ⟨mt.pc.trans p.pc,by rw [mt.regs,p.sp],by rw [mt.regs]; exact p.regs,
    (mt.mem.load h.returnWord).trans ((p.frame.load h.stackRet).trans h.fetch),
    inst,cnt,(mt.mem.load current_input).trans (p.frame.load h.cur),
    (mt.mem.load (cr3_input s)).trans (p.frame.load h.cr3),frame⟩

theorem UnmapDone.ist (p : UnmapDone s bp ret x y) (h : UnmapCaller s bp ret x)
    (mt : SlotModel.Trap.Matches y z) : Frame SlotModel.Trap.Ist x.ram z.ram := by
  refine Frame.trans (p.frame.mono ?_) (mt.mem.mono fun _ hp => .inr hp)
  intro a hp
  have := h.lo
  have := count_nat s
  have := (SlotInit.bounds s 3 (by decide)).1
  unfold SlotModel.Trap.Ist at hp
  unfold outsideReset leaves Window
  omega

theorem LiveUnmap.tables (p : LiveUnmap s bp ret x z) (h : UnmapCaller s bp ret x) :
    Frame (fun a => BootPT.area a ∧ ¬ leaves s a) x.ram z.ram := by
  refine p.frame.mono fun a hp => ⟨⟨?_,hp.2,?_⟩,Direct.Inputs.tables hp.1⟩
  all_goals
    have := h.hi
    have := count_nat s
    have area := hp.1
    unfold BootPT.area at area
    unfold Window
    omega

theorem LiveUnmap.peer (p : LiveUnmap s bp ret x z) (h : UnmapCaller s bp ret x)
    (diff : t ≠ s) : Frame (SlotInit.pages t) x.ram z.ram :=
  (p.tables h).mono fun a hp => ⟨UserState.pages_area t a hp,Registry.leaf_other diff hp⟩

theorem LiveUnmap.image (p : LiveUnmap s bp ret x z) (h : UnmapCaller s bp ret x)
    (im : UserState.Image x.ram) (desc : Descriptors.Installed z.ram) : UserState.Image z.ram := by
  have common : Frame SlotModel.Protected x.ram z.ram :=
    (p.tables h).mono fun _ hp => ⟨hp.1,fun hit => hp.2 ⟨s,Registry.leaf_bounds hit⟩⟩
  refine ⟨im.boot.keep (common.mono fun _ => SlotModel.Protected.boot),
    BootPT.slots_keep im.devices (common.mono fun _ => SlotModel.Protected.devices),?_,desc⟩
  intro t
  by_cases eq : t = s
  · subst t
    exact .of_installed p.installed
  · exact (im.slots t).frame (p.peer h eq)

end Kernel.Proofs.Direct.UserMap
