import Kernel.Proofs.RunGuardFreshFinish
import Kernel.Proofs.RunGuardFreshBlocked
import Kernel.Proofs.SysTransitionWriteParkReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry WriteFileCalls)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {j n k l : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem writeEntry (call : IssuedCall w e sig b j i n ip)
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 1 0x200cae x) (mt : Matches x (view h)) :
    SlotModel.HighCert.Ready w e h ∧ SlotModel.Trap.Segments h ∧
      SlotModel.DwordCompare.Write.Source w i 0x123feb0 0x200cae (view h) ∧
      Direct.SysTransition.kernelCode h.cpu.CS := by
  have hw := ent.selected.ready.world
  have fr : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2
    (hist.map fun _ _ _ _ _ s => s.1.kernel)
  have boot : Frame BootPT.area a.cpu.external h.cpu.external :=
    fr.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SlotModel.SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have image : UserState.Image h.cpu.external := rd.image ent.selected.image boot
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    res.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rt.fields (fr.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have sp : (view h).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide)]
    exact fresh.spAt
  have fetch : memLoad (view h).ram 0x123ff18 64 = 0x200cae := by
    have word := hd.word
    rw [hd.keep 4 (by decide) (by decide),fresh.spAt] at word
    exact (mt.mem.load (by direct_bounds)).trans word
  have caller : SlotModel.DwordCompare.Write.Caller i (0x123feb0+80) 0x200cae (view h) := by
    refine ⟨mt.pc.trans hd.pc,?_,by rw [sp]; decide,⟨by decide,by decide⟩,?_,by decide⟩
    · rw [mt.regs,hd.keep 7 (by decide) (by decide)]
      exact fresh.proc
    · simp only [BitVec.reduceAdd]
      exact fetch
  exact ⟨SlotModel.HighCert.Ready.ofImage rd image dma,.inl kc.segments,
    ⟨⟨caller,⟨by decide,by decide⟩,io.data,image.slots i,io.slots i,rd.present⟩,by decide,rth,
      io.layout,io.pool⟩,kc.cs⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem writeDone {s : Addr} {z : View} (hs : s = 0x123feb0)
    (src : SlotModel.DwordCompare.Write.Source w i s 0x200cae x)
    (out : SlotModel.DwordCompare.Write.RawPost w x i s 0x200cae z) : BodyDone w x z := by
  obtain ⟨_,abi⟩ := out.abi
  have kept := out.kept src
  have drv := out.driver src
  have cw := out.caller src
  subst hs
  refine ⟨abi.pc,by rw [abi.sp]; decide,abi.bx,abi.r15,?_,fun _ => (out.tables src).1,
    (out.tables src).2⟩
  intro q hq
  rcases hq with low | dw | pt | top
  · exact kept q (Or.inl low)
  · exact drv q dw
  · exact kept q (Or.inr pt)
  · exact cw q ⟨by simp only [BitVec.reduceAdd,BitVec.reduceToNat]; omega,by omega⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh
