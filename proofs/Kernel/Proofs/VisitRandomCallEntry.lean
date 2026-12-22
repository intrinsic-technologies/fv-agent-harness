import Kernel.Proofs.AssemblySliceLater
import Kernel.Proofs.RandomRunUAccess
import Kernel.Proofs.ScheduleRunResourceCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh IssuedCall PidStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {ip : Addr} {j k l n : Nat} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem callerAt (h : Direct.RandomRun.Caller x) (mt : Matches x (view c)) :
    Direct.RandomRun.Caller (view c) := by
  have area : Inside Inputs 0x123ff18 8 := by direct_bounds
  refine ⟨mt.pc.trans h.pc,?_,(mt.mem.load (n := 64) area).trans h.target⟩
  rw [mt.regs]
  exact h.sp

structure EntryInputs (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  segments : Trap.Segments c
  args : Direct.RandomRun.Args (view c).ram i (view c).regs[6] (view c).regs[2] (view c)
  present : Direct.Present (view c).ram
  tree : UserState.Tree (view c).ram i
  backed : UserRun.SlotBacked (view c).ram i
  io : DwordCompare.Write.Resources c.cpu.external
  dma : FlowCert.DmaBacked c.cpu.external
  cs : Direct.SysTransition.kernelCode c.cpu.CS

theorem entryInputs (call : IssuedCall w e sig b j i n ip)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l c)
    (sel : SlotModel.Selected w e i c)
    (fresh : Fresh i (view a) y) (hd : SysTransition.Handler y 33 0x200cae x)
    (mt : Matches x (view c)) : EntryInputs w e i c := by
  have hw := sel.ready.world
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2
    (hist.map fun _ _ _ _ _ s => s.request.kernel)
  have ent := RandomRun.entered fresh.toCaller fresh.spAt hd
  have ready := HighCert.Ready.ofImage sel.ready sel.image dma
  refine ⟨ready,.inl sel.kernel.segments,⟨callerAt ent.caller mt,?_,rfl,rfl,io.data,.refl _⟩,
    ready.present,sel.image.slots i,io.slots i,io,dma,sel.kernel.cs⟩
  rw [mt.regs]
  exact ent.proc

end Kernel.Proofs.Direct.SlotModel.RandomRow
