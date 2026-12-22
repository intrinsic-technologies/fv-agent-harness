import Kernel.Proofs.RoleLoaderLinks
import Kernel.Proofs.RoleLoaderService
import Kernel.Proofs.RegistrySlots
import Kernel.Proofs.ConsoleRunStaging
import Kernel.Proofs.UserAllocRunBounds

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Handoff (x y : View) : Prop where
  pc : y.pc = 0x208158
  sp : y.regs[4] = 0x123ffd0
  bp : y.regs[5] = x.regs[5]
  arg : y.regs[7] = 0xffff800000000000 + privatePage.base
  files : Registry.BootFiles 4 y.ram
  frame : Frame PipeKeep x.ram y.ram

variable {x y z : View} {i : Fin 16} {a : Addr}

theorem PipeKeep.low (h : a.toNat < 0x20d210) : PipeKeep a := by
  refine ⟨fun hit => Nat.not_le.mpr h (descriptor_off hit).1,?_⟩
  unfold FsRun.PipeArea Window
  omega

theorem PipeKeep.high (lo : 0x222ae0 ≤ a.toNat) (outside : ¬ Window 0x123ff68 104 a) :
    PipeKeep a := by
  refine ⟨fun hit => ?_,fun hit => Nat.not_lt.mpr lo hit.2,outside⟩
  have := descriptor_off hit
  omega

theorem PipeKeep.layout (a : Addr) (h : UserMap.layoutArea a) : PipeKeep a := by
  apply PipeKeep.low
  unfold UserMap.layoutArea Window at h
  omega

theorem PipeKeep.pages (a : Addr) (h : SlotInit.pages i a) : PipeKeep a := by
  have := (BootPT.slot_bounds i).1
  unfold SlotInit.pages Window at h
  apply PipeKeep.high (by omega)
  unfold Window
  omega

theorem Handoff.slots (h : Handoff x y) (mem : Registry.SlotMemory x.ram) :
    Registry.SlotMemory y.ram := by
  refine mem.frame (h.frame.mono ?_)
  intro a ha
  have := Registry.slot_bounds ha
  apply PipeKeep.high (by omega)
  unfold Window
  omega

theorem Handoff.staging (h : Handoff x y) : Frame Console.Staging x.ram y.ram := by
  refine h.frame.mono ?_
  intro a ha
  have := Console.Staging.bounds ha
  apply PipeKeep.high (by omega)
  unfold Window
  omega

theorem Handoff.counters (h : Handoff x y) {pid : BitVec 32} (old : Counters x.ram pid) :
    Counters y.ram pid := by
  refine old.frame (h.frame.mono ?_)
  intro a ha
  apply PipeKeep.low
  unfold Controls at ha
  omega

theorem Handoff.context (h : Handoff x y) {entry sp : Addr} (old : Context x.ram i entry sp) :
    Context y.ram i entry sp := by
  refine old.frame (h.frame.mono ?_)
  intro a ha
  refine ⟨fun hit => (descriptor_separate hit i).2 ha,?_⟩
  have := proc_nat i
  unfold ContextRegion SavedRegion Window at ha
  unfold FsRun.PipeArea Window
  omega

theorem Handoff.brk (h : Handoff x y) (old : UserAlloc.BrkBounds x.ram i) :
    UserAlloc.BrkBounds y.ram i := by
  refine old.frame (h.frame.mono ?_)
  intro a ha
  unfold UserAlloc.brkArea Window at ha
  refine ⟨?_,by unfold FsRun.PipeArea Window; omega⟩
  rintro ⟨j,d,w⟩
  unfold Window at w
  rw [fd_nat] at w
  by_cases eq : i.val = j.val <;> omega

theorem Handoff.mapped (h : Handoff x y) (page : UserMap.Mapped x.ram 0 0x103ef0000) :
    UserMap.Mapped y.ram 0 0x103ef0000 :=
  page.frame (by decide) (h.frame.mono PipeKeep.pages)

theorem Links.handoff (h : Links 4 x y) (call : PrivateCall y z) : Handoff x z := by
  refine ⟨call.pc,call.sp,call.bp.trans h.bp,call.arg,h.files.frame (call.frame.mono ?_),
    h.frame.trans (call.frame.mono ?_)⟩
  · intro a ha
    have := tables_below ha
    unfold Window
    omega
  · intro a ha
    have hs := ha.2.2
    unfold Window at hs ⊢
    omega

theorem to_console (pc : x.pc = 0x2080c3) (sp : x.regs[4] = 0x123ffd0)
    (files : Registry.BootFiles 0 x.ram) (layout : UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram 0) (mapped : UserMap.Mapped x.ram 0 0x103ef0000) :
    Cert 2809 x (Handoff x) := by
  refine (boot_pipes pc sp files).bind (m := 59) fun y links => ?_
  have pages : Frame (SlotInit.pages 0) x.ram y.ram := links.frame.mono PipeKeep.pages
  have words := layout.frame (links.frame.mono PipeKeep.layout)
  apply (service_page links.pc links.sp words (tree.frame pages)
    (mapped.frame (by decide) pages)).weaken
  exact fun _ call => links.handoff call

end Kernel.Proofs.Direct.RoleLoader
