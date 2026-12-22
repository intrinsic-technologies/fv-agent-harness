import Kernel.Proofs.SysTransitionTokenTotal
import Kernel.Proofs.VisitRandomCallFinish
import Kernel.Proofs.UserCopyRunComplete

namespace Kernel.Proofs.Direct.SlotModel.TokenRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh IssuedCall PidStep)
open RunGuardCold.Fresh (Replied)
open Assembly.Slice (LaterUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j n k l l2 : Nat} {ip dst : Addr} {x y z : View}

theorem callFrame (call : SysTransition.Token.Call (view a) dst x) (mt : Matches x (view h)) :
    Frame (fun p => Inputs p ∧ SysTransition.OutsideCall 0 p) a.cpu.external h.cpu.external :=
  (call.frame.mono fun _ hp => hp.2).trans (mt.mem.mono fun _ hp => hp.1)

theorem moved (call : SysTransition.Token.Call (view a) dst x) (mt : Matches x (view h)) :
    SysTransition.Token.Entry (view h) ∧ (view h).regs[6] = dst := by
  have area : Inside Inputs 0x123ff18 8 := by direct_bounds
  refine ⟨⟨mt.pc.trans call.pc,?_,(mt.mem.load (n := 64) area).trans call.ret,?_⟩,?_⟩
  · rw [mt.regs,call.sp]
  · rw [mt.regs,call.proc]
  · rw [mt.regs,call.dest]

theorem protectedFrame (out : SysTransition.Token.Outcome x z) {m : Nat} :
    Frame (Direct.RandomRun.protectedByReturn 0 m) x.ram z.ram := by
  refine out.frame.mono ?_
  intro p hp
  refine ⟨?_,hp.2⟩
  have no := hp.1.1
  unfold SysTransition.Token.OffStack Window
  unfold Window at no
  omega

variable [Kernel.Proofs.NetworkConfig]

structure EntryInputs (w : InitialWorld) (e : PlatformEnv) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  segments : Trap.Segments c
  entry : SysTransition.Token.Entry (view c)
  memory : SysTransition.Token.System (view c).ram
  cs : Direct.SysTransition.kernelCode c.cpu.CS
  tables : FsRun.RuntimeTables w c.cpu.external

theorem entryInputs (call : IssuedCall w e sig b j 0 n ip)
    (src : LaterUser w e sig b j (traceWith e sig b j) 0)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j 0 ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l c)
    (sel : SlotModel.Selected w e 0 c)
    (req : SysTransition.Token.Call (view a) dst x)
    (mt : Matches x (view c)) : EntryInputs w e c := by
  have hw := sel.ready.world
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2
    (hist.map fun _ _ _ _ _ s => s.request.kernel)
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    res.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have tables : FsRun.RuntimeTables w c.cpu.external :=
    rt.fields ((callFrame req mt).mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        SlotModel.FsRecovery.SysClose.tables_outside hp 0⟩)
      fun p lo hi _ => sel.ready.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  exact ⟨HighCert.Ready.ofImage sel.ready sel.image dma,.inl sel.kernel.segments,
    (moved req mt).1,⟨tables.boot.pool,io.data,sel.image.slots 0,io.slots 0,io.pool⟩,sel.kernel.cs,tables⟩

end Kernel.Proofs.Direct.SlotModel.TokenRow
