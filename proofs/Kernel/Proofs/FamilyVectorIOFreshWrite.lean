import Kernel.Proofs.FamilyVectorIOFreshEntry
import Kernel.Proofs.FamilyVectorIOWriteTop
import Kernel.Proofs.RunGuardFreshEndAt
import Kernel.Proofs.RunGuardFreshBlocked
import Kernel.Proofs.RunGuardFreshReadEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {i : Fin 16} {j n k l l2 : Nat} {ip : Addr} {u x y z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem writevAtHandler (f : SysTransition.Fresh i u y) (hd : SysTransition.Handler y 3 0x200cae x)
    (mt : Matches x z) :
    VectorIO.Writev.Caller 0x123fda0 0x200cae z ∧ z.regs[7] = Transport.proc KernelLinkMap.pinned i := by
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans f.spAt
  have word := hd.word
  rw [sp] at word
  have e : (0x123fda0 + 376 : Addr) = 0x123ff18 := by decide
  refine ⟨⟨mt.pc.trans hd.pc,by rw [mt.regs,e]; exact sp,
    ⟨by decide,by decide,fun p l u => by
      unfold SlotModel.Workspace
      try simp only [BitVec.reduceToNat] at l u
      omega⟩,?_,
      by decide⟩,?_⟩
  · rw [e]
    exact (mt.mem.load (by direct_bounds)).trans word
  · rw [mt.regs]
    exact (hd.keep 7 (by decide) (by decide)).trans f.proc

theorem writevFreshEntry (call : SysTransition.IssuedCall w e sig b j i n ip)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l c)
    (rd : SlotModel.Ready w e c) (kc : SlotModel.KernelState c)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 3 0x200cae x)
    (mt : Matches x (view c)) :
    SlotModel.HighCert.Ready w e c ∧ Trap.Segments c ∧
      SlotModel.VectorIO.Writev.Caller 0x123fda0 0x200cae (view c) ∧
      SlotModel.VectorIO.Env i 0x123fda0 (view c) ∧ FsRun.RuntimeTables w c.cpu.external ∧
      Direct.HighCopy.PoolBacked c.cpu.external ∧ SlotModel.DwordCompare.Write.Resources c.cpu.external ∧
      Direct.SysTransition.kernelCode c.cpu.CS := by
  have hw := ent.selected.ready.world
  have fr : Frame (fun q => Inputs q ∧ SysTransition.OutsideCall i q) a.cpu.external c.cpu.external :=
    toEntry fresh hd mt
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2
    (hist.map fun _ _ _ _ _ s => s.1.kernel)
  have boot : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have image : UserState.Image c.cpu.external := rd.image ent.selected.image boot
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    res.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rtc : FsRun.RuntimeTables w c.cpu.external :=
    rt.fields (fr.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have entry := writevAtHandler fresh hd mt
  have ready := HighCert.Ready.ofImage rd image dma
  exact ⟨ready,.inl kc.segments,entry.1,⟨by decide,by decide,entry.2,
    ⟨io.data,image.slots i,io.slots i,rd.present⟩⟩,rtc,io.pool,io,kc.cs⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem writevKeep {ret : Addr} (out : VectorIO.Writev.WritevDone w 0x123fda0 ret x z) :
    Frame (fun q => Inputs q ∧ BodyKeep q) x.ram z.ram := by
  intro q hq
  obtain ⟨inp,kq⟩ := hq
  unfold BodyKeep at kq
  rcases kq with kq | kq | kq | kq
  · exact out.kept q ⟨inp,Or.inl kq⟩
  · exact out.drv q kq
  · exact out.kept q ⟨inp,Or.inr kq⟩
  · refine out.high q ?_
    unfold VectorIO.Writev.HighStack
    try simp only [BitVec.reduceToNat]
    refine ⟨?_,?_⟩ <;> omega

theorem writevEndAt {J : Addr → UInt8 → Prop} (kc : SlotModel.KernelState h)
    (body : Span e sig (Tick w e sig b) l h l2 c)
    (secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig) l h l2 c)
    (mxB : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h
      (VectorIO.Writev.WritevDone w 0x123fda0 0x200cae (view h)) c)
    (kc2 : Direct.SysTransition.kernelCode c.cpu.CS) : EndAt w e sig b l h l2 c := by
  have kst := SlotModel.SysTransition.KernelState.ofTrapResult kc res kc2
  obtain ⟨post,_,kept2,data2,_,backing,z,out,rel,_⟩ := res
  have mem : Frame Inputs z.ram (view c).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  refine ⟨body,post.toReady,kst,kept2,data2,backing,SlotModel.HighCert.TrapSecure.tables secure,
    fun old => SlotModel.HighCert.TrapSecure.memory secure kept2 old,
    fun old => SlotModel.HighCert.TrapSecure.priorBlock secure old,mxB,
    rel.pc.trans out.pc,?_,?_,?_,
    (writevKeep out).trans (mem.mono fun _ hq => hq.1),
    fun _ => out.tables.frame (mem.mono fun _ hp => FsRun.Records.input hp),
    out.chan.trans (FsRun.TableBytes.channels
      (mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)))⟩
  · rw [rel.regs]
    exact out.sp.trans (by decide)
  · rw [rel.regs]
    exact out.bx
  · rw [rel.regs]
    exact out.r15

end Kernel.Proofs.Direct.RunGuardCold.Fresh
