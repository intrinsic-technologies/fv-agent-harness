import Kernel.Proofs.RunServiceOrdinary
import Kernel.Proofs.HighCopyStaged
import Kernel.Proofs.DwordCompareOnline
import Kernel.Proofs.SlotModelFresh

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i : Fin 16} {j k u n : Nat} {ip : Addr} {o : StepObs}
  {s : TraceStates} {x y : View}

structure CallMemory (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j k : Nat) (a : PlatformState) : Prop where
  covered : CoveredPrefix e sig b k
  state : traceWith e sig b k = a
  tree : SlotMap.Holds (traceWith e sig b j).cpu.external 0
  tables : Frame (c6iMetalLayout.slotTables 0).contains (traceWith e sig b j).cpu.external a.cpu.external
  slot : Frame (c6iMetalLayout.slotRange 0).contains (traceWith e sig b j).cpu.external a.cpu.external
  quiet : ∀ t, j ≤ t → t < k → Tx.txDoorbellWrites (obsWith e sig b t) = []
  aperture : Direct.FlowCert.DmaBacked (traceWith e sig b j).cpu.external →
    Direct.FlowCert.DmaBacked a.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem callBus (s : BusCpu) (n : Nat) (ip : Addr) :
    (UserRun.callResult s n ip).external = s.external := by
  unfold UserRun.callResult UserRun.normalExit
  split <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem callFrame (hw : valid w) (pre : Service.Precise w c)
    (e : PlatformEnv) (x : Option AsyncSignal) (n : Nat) (ip : Addr) :
    let a := raiseSignal x c
    let pair := complete e a (UserRun.callResult (input e a) n ip)
    Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) c.cpu.external pair.1.cpu.external ∧
      Tx.txDoorbellWrites pair.2 = [] := by
  let a := raiseSignal x c
  let t := UserRun.callResult (input e a) n ip
  have eq : t.external.ram = c.cpu.external :=
    Eq.trans (congrArg Uart.Bus.ram (callBus (input e a) n ip)) (raised_fields x c).2.2.2.2.1
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram := by
    unfold t
    rw [callBus]
    exact .refl _
  have frame := (Service.precise (e := e) (t := t) hw (pre.raise x) cpu).1
  rw [eq] at frame
  refine ⟨frame,?_⟩
  change Tx.txDoorbellWrites (complete e a t).2 = []
  unfold Tx.txDoorbellWrites
  rw [Service.precise_mmio (t := t) hw (pre.raise x) cpu]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem callSlot (hw : valid w) (pre : Service.Precise w c)
    (e : PlatformEnv) (x : Option AsyncSignal) (n : Nat) (ip : Addr) (i : Fin 16) :
    let a := raiseSignal x c
    Frame (c6iMetalLayout.slotRange i).contains c.cpu.external
      (complete e a (UserRun.callResult (input e a) n ip)).1.cpu.external :=
  (callFrame hw pre e x n ip).1.mono fun p hp => (NanoTime.slot_outside hw i p hp).1.2

omit [Kernel.Proofs.NetworkConfig] in
theorem CallMemory.append (h : CallMemory e sig b j k a) {P : Check}
    (path : Span e sig P k a u c)
    (tables : Frame (c6iMetalLayout.slotTables 0).contains a.cpu.external c.cpu.external)
    (slot : Frame (c6iMetalLayout.slotRange 0).contains a.cpu.external c.cpu.external)
    (quiet : ∀ {l t v o}, P l t v o → Tx.txDoorbellWrites o = [])
    (replay : ∀ {l t v o}, P l t v o → MacLog.Replays e (raiseSignal (sig l) t)) :
    CallMemory e sig b j u c := by
  obtain ⟨cov,eq,checks⟩ := path.traced h.state h.covered
  refine ⟨cov,eq,h.tree,h.tables.trans tables,h.slot.trans slot,?_,?_⟩
  · intro t lo hi
    rcases Nat.lt_or_ge t k with before | after
    · exact h.quiet t lo before
    · exact quiet (checks t after hi)
  · intro old
    exact path.fold (fun _ y => Direct.FlowCert.DmaBacked y.cpu.external)
      (h.aperture old) fun _ _ _ _ back edge step =>
        RunService.replay_aperture edge (replay step) back

theorem CallMemory.kernel (h : CallMemory e sig b j k a)
    (path : Span e sig (KernelChecked w e sig) k a u c)
    (start : Ready w e a) (finish : Ready w e c)
    (tables : Frame BootPT.area a.cpu.external c.cpu.external) :
    CallMemory e sig b j u c := by
  have steps : Span e sig (SlotModel.Checked w e sig) k a u c :=
    path.map fun _ _ _ _ _ chk => chk.checked
  refine h.append path (tables.mono fun _ hp => (UserState.PageReads.slot hp).1)
    (NanoTime.slot_frame steps start finish 0) ?_ (fun chk => chk.replays)
  intro _ _ _ _ chk
  unfold Tx.txDoorbellWrites
  rw [chk.live.quiet.2.2]
  rfl

theorem CallMemory.high (h : CallMemory e sig b j k a)
    (sel : SlotModel.Selected w e i a)
    (old : Direct.FlowCert.DmaBacked (traceWith e sig b j).cpu.external) :
    HighCert.Ready w e a :=
  HighCert.Ready.ofImage sel.ready sel.image (h.aperture old)

omit [Kernel.Proofs.NetworkConfig] in
theorem CallMemory.source (h : CallMemory e sig b j k a) {m : Ram} {va dst : Addr}
    (staged : Direct.HighCopy.Staged a.cpu.external m 0 va dst n) :
    Direct.HighCopy.Staged (traceWith e sig b j).cpu.external m 0 va dst n :=
  staged.source h.tree h.tables h.slot

theorem AuthorizedAt.netCall (h : AuthorizedAt s j i x y) (orig : Origin s j i ip x)
    (svc : Transport.service ProcessRun.lm s j) : DwordCompare.NetCall y := by
  refine ⟨h.proc,h.sp,?_,(h.permitted orig svc).2.2.2⟩
  rw [← h.sp]
  exact h.word

end Kernel.Proofs.Direct.SlotModel.SysTransition
