import Kernel.Proofs.TrapLandingContext
import Kernel.Proofs.TrapLandingChecks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {a b c : PlatformState} {v : Int} {i : Fin 16}

def TrapStack (b : PlatformState) : Prop :=
  b.cpu.SS = DescriptorRead.kss ∨ ∃ old, b.cpu.SS = nullDataSegment old

omit [Kernel.Proofs.NetworkConfig] in
theorem TrapStack.preserve (h : TrapStack b) (cache : Trap.Caches b c) :
    c.cpu.SS = b.cpu.SS := by
  rcases h with ss | ⟨old,ss⟩
  · exact (cache.ss ss).trans ss.symm
  · exact (cache.null old ss).trans ss.symm

omit [Kernel.Proofs.NetworkConfig] in
theorem Arrived.tables {x y : View} (h : Arrived v x y) : Frame BootPT.area x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  refine ⟨Direct.Inputs.tables hp,?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

structure Dispatched (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (v : Int)
    (b c : PlatformState) : Prop where
  ready : Ready w e c
  back : UserRun.TrapBacked c.cpu.external
  seg : Trap.Segments c
  cs : c.cpu.CS = kcs
  ss : c.cpu.SS = b.cpu.SS
  stack : TrapStack c
  kept : Kept b c
  data : DataKept b c
  segments : UserInstr.Segments c.cpu
  root : c.cpu.CR3 = c6iMetalLayout.slotPml4 i
  system : UserState.System c.cpu
  image : UserState.Image c.cpu.external
  holes : UserAccess.Holes c.cpu.external
  arrived : Arrived v (view b) (view c)

namespace Dispatched
variable (h : Dispatched w e i v b c)
include h

theorem nonCode (p : b.cpu.SS.is_code = some false) : c.cpu.SS.is_code = some false :=
  h.ss ▸ p

theorem flatStack (p : b.cpu.SS.is_64bit_mode_data_segment = some false) :
    c.cpu.SS.is_64bit_mode_data_segment = some false := h.ss ▸ p

theorem busOff (p : UserInstr.BusLockOff b.cpu) : UserInstr.BusLockOff c.cpu :=
  p.transfer h.data.debugctl

end Dispatched

theorem user_plan (ctx : Context w e b) (h : UserRun.Trap i b) (sv : UserRun.UserSaved b) :
    ∃ v, UserFault.Hardware v ∧ Resume.PlanCost e sig (UserStep w e sig) (cost v) k b
      (fun _ c => Dispatched w e i v b c) := by
  obtain ⟨v,hv,proof⟩ := user_saved sv
  have ready := ctx.ready h
  refine ⟨v,hv,?_⟩
  apply (Masked.ofReady ready).plan (P := Trap.Checked w e sig) (cost_pos v)
  apply (Trap.followWith (Trap.handler ctx.env) ready h.memory.trap (segments h) proof
    (Trap.Matches.refl _)).weaken
  rintro _ c ⟨post,back,sc,keep,data,cache,y,result,mt⟩
  have done := result.matches mt
  have ss : c.cpu.SS = b.cpu.SS :=
    TrapStack.preserve (b := normalized b) h.ss cache
  have tables := done.tables
  have image := h.image
  have same : DataKept b c := ⟨data.ds,data.es,data.fs,data.gs,data.debugctl⟩
  have kept : Kept b c := ⟨⟨keep.regs.registers,keep.regs.pat,keep.regs.deft,keep.regs.fixed,
    keep.regs.base,keep.regs.mask,keep.regs.mxcsrMask⟩,keep.tables⟩
  refine ⟨post,back,sc,cache.cs h.cs,ss,?_,kept,same,same.segments h.segments,
    kept.root.trans h.root,h.system.transfer kept.regs,?_,h.memory.holes.keep tables,done⟩
  · unfold TrapStack
    rw [ss]
    exact h.ss
  · exact ⟨image.boot.frame tables,image.devices.frame tables,
      fun s => (image.slots s).frame (tables.mono (UserState.pages_area s)),post.tables.installed⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding
