import Kernel.Proofs.VisitTxSendReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant)
open Direct.SlotModel.SysTransition
open Direct.Schedule (cell procTF OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k l : Nat} {ip p : Addr} {m r : Ram} {u : View}

def Scratch (p : Addr) : Prop :=
  ¬ (p.toNat < 0x629300 ∨ BootPT.area p ∨ Window 0x62a9c0 22 p)

abbrev Keep := OutsideS 0 Scratch

omit [Kernel.Proofs.NetworkConfig] in
theorem apart : ScratchAway Scratch := by
  constructor
  · exact fun _ _ hi bad => bad (.inl (by omega))
  · exact fun _ pt bad => bad (.inr (.inl pt))

omit [Kernel.Proofs.NetworkConfig] in
theorem keepRecord (hp : Direct.FsRun.Records p) (out : OutsideCall 0 p) : Keep p :=
  ⟨hp.input,out,fun bad => bad (.inl hp.2)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem keepGuards (hp : GuardBytes p) : Keep p := by
  apply keepRecord _ (hp.outside 0)
  unfold Direct.FsRun.Records
  rcases hp with cur | ⟨v,slot⟩
  · unfold Window at cur
    omega
  · unfold Window at slot
    have := v.isLt
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem keepReply (hp : Keep p) : ReplyBytes p := by
  refine ⟨hp.1,?_⟩
  apply Classical.byContradiction
  intro bad
  apply hp.2.2
  rintro (lo|pt|cfg)
  · exact bad (.inl lo)
  · exact bad (.inr (.inl pt))
  · exact bad (.inr (.inr (.inl cfg)))

omit [Kernel.Proofs.NetworkConfig] in
theorem replyRecord (hp : Direct.FsRun.Records p) : ReplyBytes p :=
  ⟨hp.input,.inl hp.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem replySaved (old : TxKept u m) (fr : Frame ReplyBytes m r) : TxKept u r := by
  constructor
  · intro k hk
    apply (old.words k hk).frame fr
    intro i hi
    have tf := tf0
    have off : (cell (procTF 0) k).toNat = (procTF 0).toNat + 8*k :=
      addr_sum _ _ (by omega)
    apply replyRecord
    unfold Direct.FsRun.Records
    rw [addr_sum _ _ (by omega)]
    omega
  · apply old.ret.frame fr
    intro i hi
    refine ⟨retInside.byte i hi,.inr (.inr (.inr ?_))⟩
    unfold Window
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · refine (fr.load (n := 32) (a := 0x20d4c0) ?_).trans old.state
    refine ⟨by decide,by decide,?_⟩
    intro q lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact replyRecord ⟨by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tableFrame (path : Span e sig (RxAnswerTick sig) i a k c) : UserRun.TableFrame a c :=
  path.fold (fun _ z => UserRun.TableFrame a z) (Frame.refl _)
    (fun _ _ _ _ prev _ s => prev.trans s.tables)

theorem physicalBacking (path : Span e sig (PhysicalTick VisitInvariant w e sig b) i a k c) :
    Direct.HighCert.Backing a.cpu.external c.cpu.external :=
  path.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external)
    (fun _ hp => hp) fun _ _ _ _ old edge tick => fun q hp =>
      HighCert.replayPresent edge tick.transport.1.1.2.replays q (old q hp)

theorem Returned.selected (out : Returned w e sig b j a k c)
    (dispatch : Dispatch w e sig b j ip i a)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) i a k c) :
    SlotModel.Selected w e 0 c := by
  have sel := dispatch.selected
  have before := tableFrame (dispatch.path.map fun _ _ _ _ edge s =>
    rxPrefixAnswer out.cur.live.cut.boot.1 edge s)
  have after := tableFrame out.cur.answer
  have tables : UserRun.TableFrame a c := fun q hp => (after q hp).trans (before q hp).symm
  have pt : Frame BootPT.area a.cpu.external c.cpu.external :=
    out.frame.mono fun _ hp => ⟨Direct.Inputs.tables hp,.inr (.inl hp)⟩
  have mem := physicalBacking path
  have old := sel.memory
  exact ⟨out.ready,out.kernel,sel.system.transfer out.kept.regs,
    out.ready.image sel.image pt,out.kept.root.trans sel.root,
    ⟨old.holes.slot out.kept.tables,old.installed.frame tables.fields,
      fun q hp => mem q (old.trap q hp),out.ready.backed,
      fun v q hp => mem q (old.slots v q hp)⟩,by rw [out.data.debugctl]; exact sel.off⟩

structure Answered (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j l : Nat) (d : PlatformState) : Prop where
  cur : Calling w e sig b j l d
  frame : Frame Keep (traceWith e sig b j).cpu.external d.cpu.external
  answer : ∃ v, ScheduledAnswer w e (traceWith e sig b) j 0 v d
  down : Tx.nicOffline FsRun.lm (traceWith e sig b j) → Tx.nicOffline FsRun.lm d

theorem Dispatch.down (dispatch : Dispatch w e sig b j ip i a)
    (off : Tx.nicOffline FsRun.lm (traceWith e sig b j)) : Tx.nicOffline FsRun.lm a := by
  have driver : Frame RunService.DriverWord (traceWith e sig b j).cpu.external a.cpu.external := by
    apply dispatch.frame.mono
    intro q hp
    have := hp.range
    refine ⟨hp.input,?_⟩
    unfold OutsideCall OutsideTF Window
    rw [tf0]
    omega
  exact (MacLog.flag_frame (fun t => driver _ (.inr ⟨t,rfl⟩))).trans off

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
