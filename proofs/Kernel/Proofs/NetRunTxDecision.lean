import Kernel.Proofs.NetRunTxStatus

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.DwordCompare

theorem ip209534 : Site 0x209534 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209537 : Site 0x209537 (Form.jcc32 4 0x8b) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2095bf : Site 0x2095bf (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2095c6 : Site 0x2095c6 (Form.jmp8 0xf0) :=
  ⟨Form.jmp8_ok _,
    Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2095c8 : Site 0x2095c8 (Form.signed32 0x48 0xc0 0xffffffe4) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2095cf : Site 0x2095cf (Form.jmp8 0xe7) :=
  ⟨Form.jmp8_ok _,
    Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

variable {x y z t : View}

structure Caller (x y : View) : Prop where
  sp : y.regs[4] = 0x123ff00
  bx : y.regs[3] = x.regs[2]
  idx : y.regs[15] = x.regs[15]
  saved : TxSaved x.regs 0x123ff00 0x200cae y.ram

theorem FilterEntry.caller (h : FilterEntry x z t) : Caller x t :=
  ⟨h.sp,h.bx.trans h.len,h.r15,h.saved⟩

theorem Caller.frame (h : Caller x y)
    (sp : z.regs[4] = y.regs[4]) (bx : z.regs[3] = y.regs[3])
    (idx : z.regs[15] = y.regs[15]) (fr : Frame (Window 0x123ff08 24) y.ram z.ram) :
    Caller x z :=
  ⟨sp.trans h.sp,bx.trans h.bx,idx.trans h.idx,h.saved.frame txArea fr⟩

theorem Caller.same (h : Caller x y) (regs : z.regs = y.regs) (mem : z.ram = y.ram) :
    Caller x z :=
  h.frame (by rw [regs]) (by rw [regs]) (by rw [regs]) (by rw [mem]; exact .refl _)

theorem Caller.matched (h : Caller x y) (mt : Matches y z) : Caller x z := by
  refine h.frame (by rw [mt.regs]) (by rw [mt.regs]) (by rw [mt.regs]) (mt.mem.mono ?_)
  intro p hp
  apply Workspace.input
  exact .inr (.inl (by unfold Window at hp; omega))

theorem Caller.afterBudget (h : Caller x y) (post : EgressRun.Returned y 0x123fef0 z) :
    Caller x z := by
  refine ⟨(post.regs 4 (by decide) (by decide)).trans h.sp,
    (post.regs 3 (by decide) (by decide)).trans h.bx,
    (post.regs 15 (by decide) (by decide)).trans h.idx,?_⟩
  rw [post.ram]
  have saved (a : Addr) (low : 0x123ff08 ≤ a.toNat) (high : a.toNat+8 ≤ 0x123ff20) :
      memLoad (EgressRun.output (EgressRun.entry y 0x123fef0)) a 64 = memLoad y.ram a 64 := by
    rw [EgressRun.output_load (by omega) (by omega)]
    unfold EgressRun.entry
    dsimp only
    rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_]
    all_goals simp [Separate]; omega
  constructor
  · rw [saved _ (by decide) (by decide)]
    exact h.saved.bx
  · rw [saved _ (by decide) (by decide)]
    exact h.saved.bp
  · rw [saved _ (by decide) (by decide)]
    exact h.saved.fetch

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
