import Kernel.Proofs.ProcRecoveryLoadStackLoop
import Kernel.Proofs.ProcRecoveryLoadByte
import Kernel.Proofs.RoleLoaderMapped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.PageTable Kernel.Spec.Elf RoleLoader UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure AfterStack (w : InitialWorld) (r : Role) (x z t : View) : Prop where
  mapped : MappedRole w r x t
  kept : StackKept r.slot z.ram t.ram
  tree : UserState.Tree t.ram r.slot

variable {w : InitialWorld} {r : Role} {x y z t : View} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop}

theorem afterLoad (hw : valid w) (h : RetainedElf w r x y)
    (out : BootPost r.slot 0x123fef0 0x123ff50 y z)
    (pres : Present z.ram) (log : StackLog r.slot J) :
    HighCert.PublicTrack w D J stackCost z (AfterStack w r x z) := by
  have d := h.data.image_frame (out.frame.mono fun _ => ImageKeep.load)
    out.space.tree out.space.backed pres
  obtain ⟨regs,info⟩ := h.toLoadingElf.restore out.sp out.bp out.bx out.r14
  have input := h.toLoadingElf.stack_input out.frame d.layout out.space.tree out.space.backed
  have run := mapStackKept (D := D) hw (by decide) boot_stack out.pc out.result regs info input log
  exact run.weaken fun _ pair => ⟨h.mapped out.frame d pair.1,pair.2,pair.1.state.tree⟩

theorem AfterStack.entry (a : AfterStack w r x z t) (h : RetainedElf w r x y)
    (e : Entry y.ram 0x123ff50) (out : BootPost r.slot 0x123fef0 0x123ff50 y z) :
    ∃ v, userMappedByte z.ram (elfEntry (r.bytes w)) v r.slot ∧
      userMappedByte t.ram (elfEntry (r.bytes w)) v r.slot := by
  obtain ⟨lo,hi,mapped,byte,v,read⟩ := out.entryByte h e
  have last := a.kept.mappedByte a.tree lo hi mapped read
  have eq : (bump (elfEntry (r.bytes w))).toNat = elfEntry (r.bytes w) := by
    rw [← h.entry]
    simp [bump]
  rw [eq] at byte last
  exact ⟨v,⟨true,_,byte,read⟩,last⟩

def KeptRole (w : InitialWorld) (r : Role) (x y t : View) :=
  ∃ z, BootPost r.slot 0x123fef0 0x123ff50 y z ∧ AfterStack w r x z t

theorem KeptRole.entry (a : KeptRole w r x y t) (h : RetainedElf w r x y)
    (e : Entry y.ram 0x123ff50) :
    MappedRole w r x t ∧ ∃ v, userMappedByte t.ram (elfEntry (r.bytes w)) v r.slot := by
  obtain ⟨_,out,after⟩ := a
  obtain ⟨v,_,read⟩ := after.entry h e out
  exact ⟨after.mapped,v,read⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
