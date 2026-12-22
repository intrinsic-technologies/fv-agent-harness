import Kernel.Proofs.NetRunTxCall
import Kernel.Proofs.UserCopyRunSlotComplete
import Kernel.Proofs.SysTransitionPost
import Kernel.Proofs.EgressRunValidation

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Layout
open Kernel.Proofs.Direct.SlotModel.DwordCompare
variable {x y z t : View} {v : Addr}

structure Exit (x : View) (v : Addr) (y : View) : Prop where
  pc : y.pc = 0x200cae
  sp : y.regs[4] = 0x123ff20
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r15 : y.regs[15] = x.regs[15]
  value : y.regs[0] = v

theorem Exit.reply (h : Exit x v y) (bx : x.regs[3] = Direct.Schedule.stackTF)
    (idx : x.regs[15] = Schedule.stride 0) : SysTransition.Reply 0 y :=
  ⟨h.pc,h.sp,h.bx.trans bx,h.r15.trans idx⟩

theorem leave (ip : y.pc = 0x2095b8) (sp : y.regs[4] = 0x123ff00)
    (saved : TxSaved x.regs 0x123ff00 0x200cae y.ram)
    (idx : y.regs[15] = x.regs[15]) (ax : y.regs[0] = v) :
    Cert 4 y (fun z => Exit x v z ∧ z.ram = y.ram) := by
  refine (txExit ip sp txArea (by decide) saved).weaken ?_
  intro z ret
  exact ⟨⟨ret.pc,ret.sp,ret.bx,ret.bp,(ret.keep 15 (by decide) (by decide)).trans idx,
    ret.value.trans ax⟩,ret.ram⟩

theorem invalidLength (ip : x.pc = 0x2094b0) (call : NetCall x)
    (up : memLoad x.ram 0x62a9d8 32 ≠ 0) (bad : ¬ Fits x.regs[2]) :
    Cert 17 x (fun z => Exit x 0xffffffffffffffea z ∧ z.ram = txStack x 0x123ff00) := by
  refine (txBegin ip call up).bind (m := 9) ?_
  intro a entry
  refine (checkLength entry.pc).bind (m := 4) ?_
  intro b checked
  have pc := checked.pc
  rw [entry.keep 2 (by decide) (by decide),ite_eq_right bad] at pc
  have sp := (checked.keep 4 (by decide) (by decide)).trans entry.sp
  have idx := (checked.keep 15 (by decide) (by decide)).trans
    (entry.keep 15 (by decide) (by decide))
  have saved : TxSaved x.regs 0x123ff00 0x200cae b.ram := checked.ram.symm ▸ entry.saved
  exact (leave pc sp saved idx checked.invalid).weaken fun _ ret =>
    ⟨ret.1,ret.2.trans (checked.ram.trans entry.ram)⟩

abbrev CopyResult (x y z : View) := Direct.UserCopy.Bulk.Result false 0 x.regs[6] 0x1620000
  x.regs[2] copyStack 0x2094fe y z

theorem failedCopy (start : ToCopy x y) (post : CopyResult x y z) (bad : z.regs[0] ≠ 0) :
    Cert 8 z (fun t => Exit x 0xfffffffffffffff2 t ∧ t.ram = z.ram) := by
  refine (checkCopy post.pc).bind (m := 4) ?_
  intro a checked
  have pc := checked.pc.trans (ite_eq_right bad)
  have sp : a.regs[4] = 0x123ff00 := (checked.keep 4 (by decide) (by decide)).trans post.sp
  have idx := (checked.keep 15 (by decide) (by decide)).trans (post.r15.trans start.r15)
  have saved : TxSaved x.regs 0x123ff00 0x200cae a.ram := by
    rw [checked.ram]
    apply start.saved.frame txArea
    refine (post.unchanged (.inr bad)).mono ?_
    intro p hp
    change Window (0x123ff00+8) 24 p at hp
    change ¬ Window 0x123fea0 88 p
    unfold Window at hp ⊢
    omega
  exact (leave pc sp saved idx checked.fault).weaken fun _ ret => ⟨ret.1,ret.2.trans checked.ram⟩

structure FilterEntry (x z t : View) : Prop where
  pc : t.pc = 0x20951e
  sp : t.regs[4] = 0x123ff00
  config : t.regs[7] = 0x62a9c0
  buf : t.regs[6] = 0x1620000
  len : t.regs[2] = x.regs[2]
  bx : t.regs[3] = t.regs[2]
  r15 : t.regs[15] = x.regs[15]
  saved : TxSaved x.regs 0x123ff00 0x200cae t.ram
  ram : t.ram = z.ram

theorem copied (start : ToCopy x y) (post : CopyResult x y z) (ok : z.regs[0] = 0) :
    Cert 7 z (FilterEntry x z) := by
  refine (checkCopy post.pc).bind (m := 3) ?_
  intro a checked
  refine (setupFilter (checked.pc.trans (ite_eq_left ok))).weaken ?_
  intro t f
  have mem := f.ram.trans checked.ram
  have keep : KeepsRegs [0,1,2,6,7] z.regs t.regs := by
    intro j hj h
    simp at h
    exact (f.keep j hj (by simp [h.2.2.1,h.2.2.2.1,h.2.2.2.2])).trans (checked.keep j hj (by simp [h.1,h.2.1]))
  refine ⟨f.pc,(keep 4 (by decide) (by decide)).trans post.sp,f.cfg,f.ptr,
    f.len.trans ((checked.keep 3 (by decide) (by decide)).trans (post.bx.trans start.bx)),
    (f.keep 3 (by decide) (by decide)).trans f.len.symm,
    (keep 15 (by decide) (by decide)).trans (post.r15.trans start.r15),?_,mem⟩
  rw [mem]
  apply start.saved.frame txArea
  refine post.frame.mono ?_
  intro p hp
  change Window (0x123ff00+8) 24 p at hp
  change ¬ Window 0x123fea0 88 p ∧ ¬ Window 0x1620000 x.regs[2].toNat p
  unfold Window at hp ⊢
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem FilterEntry.call {b : PlatformState} {m : Ram}
    (h : FilterEntry x z t) (same : Matches t (view b))
    (staged : Direct.HighCopy.Staged m b.cpu.external 0 x.regs[6] (Tx.bufferAddr 0)
      x.regs[2].toNat) (svc : Tx.inServiceKernel pin b) :
    ∃ f, EgressRun.Call b f ∧ ∀ i : Fin f.size,
      PageTable.userMappedByte m (x.regs[6].toNat+i.val) f[i.val] 0 := by
  refine EgressRun.call_of_staged staged (same.pc.trans h.pc) ?_ ?_ ?_ ?_ svc
  · change (view b).regs[7] = _
    rw [same.regs,h.config]
  · change (view b).regs[6] = _
    rw [same.regs,h.buf]
    rfl
  · change (view b).regs[2].toNat = _
    rw [same.regs,h.len]
  · change (view b).regs[3] = (view b).regs[2]
    rw [same.regs,h.bx]

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
