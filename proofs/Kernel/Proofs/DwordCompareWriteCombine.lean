import Kernel.Proofs.DwordCompareWriteRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (Records SameChannels)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {s sp ret v : Addr} {x y z : View} {a b c : PlatformState} {t : Nat}
  {J : Addr → UInt8 → Prop} {Q R : View → Prop}

theorem Arrived.weaken (h : Arrived w e a Q b) (f : ∀ y, Q y → R y) :
    Arrived w e a R b := by
  obtain ⟨⟨rd,st,kept,data,y,q,rel,fr⟩,keep⟩ := h
  exact ⟨⟨rd,st,kept,data,y,f y q,rel,fr⟩,keep⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Invoke.callerFrame (h : Invoke i s ret x) :
    Frame (callerByte s) x.ram (SysTransition.pushed x) := by
  have := h.call.lo
  have := h.call.hi
  have := h.call.sp
  have := h.hi
  have top : x.regs[4].toNat = s.toNat+104 := by
    rw [h.sp]
    exact addr_sum s 104 (by omega)
  apply Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
  intro p hp lo hi
  unfold callerByte BootPT.area at hp
  omega

theorem Invoke.preserved (h : Invoke i s ret (view a))
    (arr : Arrived w e a (SysTransition.Handler (view a) 1 ret) b) :
    Frame (callerByte s) a.cpu.external b.cpu.external ∧
    SameChannels a.cpu.external b.cpu.external := by
  obtain ⟨y,q,rel,stable⟩ := arr.result.2.2.2.2
  have fr : Frame (callerByte s) a.cpu.external y.ram := by
    rw [q.mem]
    exact h.callerFrame
  have rows : Frame Records a.cpu.external y.ram := by
    rw [q.mem]
    exact h.pushed.mono fun _ => .inl
  exact ⟨(mergeFrame rel stable fr).mono fun _ hp => ⟨hp.visibleAt w h.area,hp⟩,
    Direct.FsRun.TableBytes.channels
      ((rows.trans (recordsMatch rel)).mono fun _ => Direct.FsRun.TableBytes.records)⟩

theorem ABI.fromDispatch (out : ABI (view b) s ret v z)
    (arr : Arrived w e a (SysTransition.Handler (view a) 1 ret) b) :
    ABI (view a) s ret v z := by
  obtain ⟨y,q,rel,_⟩ := arr.result.2.2.2.2
  refine ⟨out.pc,out.sp,out.ax,?_,?_,?_,?_,?_,?_,fun p hp => out.present p (arr.keep p hp)⟩
  · rw [out.bx,rel.regs]; exact q.keep 3 (by decide) (by decide)
  · rw [out.bp,rel.regs]; exact q.keep 5 (by decide) (by decide)
  · rw [out.r12,rel.regs]; exact q.keep 12 (by decide) (by decide)
  · rw [out.r13,rel.regs]; exact q.keep 13 (by decide) (by decide)
  · rw [out.r14,rel.regs]; exact q.keep 14 (by decide) (by decide)
  rw [out.r15,rel.regs]; exact q.keep 15 (by decide) (by decide)

theorem Invoke.complete (h : Invoke i s ret (view a))
    (arr : Arrived w e a (SysTransition.Handler (view a) 1 ret) b)
    (out : Completed w e i s ret b c) : Completed w e i s ret a c := by
  obtain ⟨v,abi⟩ := out.abi
  obtain ⟨fr,same⟩ := h.preserved arr
  exact ⟨out.ready,out.kernel,arr.result.2.2.1.trans out.kept,arr.result.2.2.2.1.trans out.data,
    ⟨v,abi.fromDispatch arr⟩,out.afterCall,channelsTrans same out.channels,fr.trans out.caller⟩

theorem Completed.reply (h : Completed w e i freshSP 0x200cae a c)
    (f : SysTransition.Fresh i x (view a)) : SysTransition.Reply i (view c) := by
  obtain ⟨_,out⟩ := h.abi
  exact ⟨out.pc,out.sp,out.bx.trans f.bx,out.r15.trans f.stride⟩

theorem Invoke.above (h : Invoke i s ret (view a))
    (high : 32 ≤ (SysTransition.saved (view a) 0x248).toNat)
    (ctx : Context w i a.cpu.external) (he : EnvValid c6iMetalLayout e)
    (ready : HighCert.Ready w e a) (state : KernelState a)
    (safe : Direct.HighCert.Protects w J) :
    ∃ n, Resume.PlanCost e sig (HighCert.KernelSecure (fun _ => False) J w e sig)
      (n+15) t a (fun _ c => Completed w e i s ret a c ∧ (view c).regs[0] = ebadf) := by
  obtain ⟨n,run⟩ := h.dispatch
  refine ⟨n,?_⟩
  apply (schedule (t := t) he ready state safe (.ofDirect run)).bind
  intro j b arr
  have entry := h.arrive ctx arr
  have rejected := aboveLimit entry.src.call (by rw [entry.fd]; exact high)
  apply (schedule (t := j) he arr.result.1 arr.result.2.1 safe (.ofDirect rejected)).weaken
  intro l c last
  have low : Arrived w e b (LowReturn (view b) i s ret) c :=
    last.weaken fun _ q => .stop _ (.inl rfl) q
  refine ⟨h.complete arr (low.completed entry.src),?_⟩
  obtain ⟨y,q,rel,_⟩ := last.result.2.2.2.2
  rw [rel.regs]
  exact q.ax

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
