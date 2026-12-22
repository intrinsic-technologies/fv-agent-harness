import Kernel.Proofs.VisitTxSendMac
import Kernel.Proofs.EgressRunTemplate
import Kernel.Proofs.NetRunTxDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Mac
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PacketFilter
open Direct.SlotModel.EgressRun.Filter
open Direct.SlotModel.NetRun.Send (Caller)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x y z : View} {a : PlatformState} {f : ByteArray} {cfg : FilterConfig} {pc : Addr}

structure Header (cfg : FilterConfig) (f : ByteArray) (x y : View) : Prop where
  arg : Arguments f y
  len : y.regs[2].toNat = f.size
  saved : y.regs[3] = x.regs[3]
  bx : y.regs[3].toNat = f.size
  idx : y.regs[15] = x.regs[15]
  settings : Settings y.ram cfg
  sp : y.regs[4] = 0x123fef8
  ret : memLoad y.ram 0x123fef8 64 = 0x209523
  frame : Frame (fun p => ¬ Window 0x123fef8 8 p) x.ram y.ram

theorem header (call : EgressRun.Call a f) (fit : 54 ≤ f.size ∧ f.size ≤ 1514)
    (settings : Settings a.cpu.external cfg) (sp : (view a).regs[4] = 0x123ff00) :
    StackOnly.RxRoute.Cert 4 (view a) (fun y => y.pc = 0x206533 ∧ Header cfg f (view a) y) := by
  have offset : (view a).sp - 8 = 0x123fef8 := by
    change (view a).regs[4] - 8 = _
    rw [sp] <;> rfl
  have safe : Inside StackOnly.Workspace ((view a).sp - 8) 8 := by
    rw [offset]
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    change 0x123fef8 ≤ p.toNat at lo
    change p.toNat < 0x123ff00 at hi
    exact ⟨by omega,by omega⟩
  let u := EgressRun.Filter.entry (view a)
  have arg : Arguments f u := by
    refine ⟨packet_entry call fit.2 (safe.mono fun _ => StackOnly.Workspace.slot),fit.1,?_,?_⟩
    · simpa [u,EgressRun.Filter.entry,View.put] using
        (show (view a).regs[6] = buf from call.buffer)
    · simpa [u,EgressRun.Filter.entry,View.put] using
        (show (view a).regs[7] = Direct.IngressFilter.cfgPtr from call.config)
  have len : u.regs[2].toNat = f.size := by
    simpa [u,EgressRun.Filter.entry,View.put] using
      (show (view a).regs[2].toNat = f.size from call.size)
  have bx : (view a).regs[3].toNat = f.size := (congrArg BitVec.toNat call.saved).trans call.size
  have ram : u.ram = memStore a.cpu.external 0x123fef8 (0x209523 : Addr) := by
    exact congrArg (fun q => memStore (view a).ram q (0x209523 : Addr)) offset
  refine (enter call.pc safe).bind (k := 3) ?_
  rintro _ rfl
  apply (lengthGuard (x := u) rfl).weaken
  intro y test
  have saved : y.regs[3] = (view a).regs[3] :=
    (test.regs 3 (by decide) (by decide)).trans (by simp [u,EgressRun.Filter.entry,View.put])
  refine ⟨?_,⟨?_,?_,saved,by rw [saved,bx],?_,?_,?_,?_,?_⟩⟩
  · rw [test.pc,len]
    exact ite_eq_left fit
  · exact ⟨by rw [test.ram]; exact arg.packet,arg.lo,
      (test.regs 6 (by decide) (by decide)).trans arg.si,
      (test.regs 7 (by decide) (by decide)).trans arg.di⟩
  · rw [test.regs 2 (by decide) (by decide),len]
  · rw [test.regs 15 (by decide) (by decide)]
    simp [u,EgressRun.Filter.entry,View.put]
  · rw [test.ram,ram]
    exact settings.push (by decide) (by decide) _
  · rw [test.regs 4 (by decide) (by decide)]
    simpa [u,EgressRun.Filter.entry,View.put] using offset
  · rw [test.ram,ram]
    exact read_back _ _ _ (by decide) (by decide)
  · rw [test.ram,ram]
    exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ miss lo hi => miss ⟨lo,hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Header.after (pre : Header cfg f x y) (move : Moved y pc z) :
    Header cfg f x z := by
  refine ⟨pre.arg.after move,?_,(move.keep 3 (by decide) (by decide)).trans pre.saved,?_,
    (move.keep 15 (by decide) (by decide)).trans pre.idx,?_,
    (move.keep 4 (by decide) (by decide)).trans pre.sp,?_,?_⟩
  · rw [move.keep 2 (by decide) (by decide),pre.len]
  · rw [move.keep 3 (by decide) (by decide),pre.bx]
  · rw [move.ram]; exact pre.settings
  · rw [move.ram]; exact pre.ret
  · rw [move.ram]; exact pre.frame

structure Returned (cfg : FilterConfig) (f : ByteArray) (x z : View) : Prop where
  filtered : EgressRun.Filtered cfg f z
  sp : z.regs[4] = 0x123ff00
  saved : z.regs[3] = x.regs[3]
  idx : z.regs[15] = x.regs[15]
  frame : Frame (fun p => ¬ Window 0x123fee8 24 p) x.ram z.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem Header.reject (pre : Header cfg f x y) (ip : y.pc = 0x2066e8) :
    StackOnly.RxRoute.Cert 2 y (Returned cfg f x) := by
  have sp : y.sp = 0x123fef8 := pre.sp
  apply (shortReturn ip (by rw [sp]; direct_bounds) (by rw [sp]; exact pre.ret)).weaken
  intro z post
  have saved := post.regs 3 (by decide) (by decide)
  refine ⟨⟨post.pc,by rw [saved,pre.bx],fun nz => (nz post.result).elim⟩,?_,
    saved.trans pre.saved,(post.regs 15 (by decide) (by decide)).trans pre.idx,?_⟩
  · change z.sp = _
    rw [post.sp,sp] <;> rfl
  · rw [post.ram]
    exact pre.frame.mono fun q miss hit => miss (by unfold Window at *; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem Header.finish (pre : Header cfg f x y)
    (out : EgressRun.Filtered cfg f z) (sp : z.regs[4] = 0x123ff00)
    (saved : z.regs[3] = y.regs[3]) (idx : z.regs[15] = y.regs[15])
    (frame : Frame (fun p => ¬ Window 0x123fee8 16 p) y.ram z.ram) :
    Returned cfg f x z := by
  refine ⟨out,sp,saved.trans pre.saved,idx.trans pre.idx,?_⟩
  intro q miss
  exact (frame q fun hit => miss (by unfold Window at *; omega)).trans
    (pre.frame q fun hit => miss (by unfold Window at *; omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem Returned.caller (post : Returned cfg f y z) (caller : Caller x y) : Caller x z := by
  apply caller.frame (post.sp.trans caller.sp.symm) post.saved post.idx
  exact post.frame.mono fun q saved hit => by unfold Window at *; omega

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Mac
