import Kernel.Proofs.ProcessFileBlocksExec
import Kernel.Proofs.ProcessFileRegularSchedule
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.RunGuardPhysicalFaultQueue
import Kernel.Proofs.FsRunPidInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry ServiceVisits)
open SlotModel.SysSeek (ReadByte)
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.ProcessRun (OrphanEntry Released)
open SlotModel.ProcessRun.Orphan (result result_fixed fixed)
open RunGuardCold (FaultDecision)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

namespace Regular
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {q a ret : Addr} {i : Fin 16} {k l n : Nat}
  {m : Ram} {code : BitVec 32} {P : Ram → Prop}

omit [Kernel.Proofs.NetworkConfig] in
private theorem readBounds (h : ReadByte q) : FsRun.Records q := by
  rcases h with h | h
  · exact h.records
  exact ⟨by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem awayEntry (h : ReadByte q) (i : Fin 16) :
    q.toNat < 0x20d210 + 912*i.val ∨ 0x20d210 + 912*i.val + 776 ≤ q.toNat := by
  rcases h with h | h
  · exact h.away i
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem awayOwner (h : ReadByte q) :
    q.toNat < 0x20d1f0 ∨ 0x20d210 ≤ q.toNat := by
  rcases h with ((h|h) | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩) | h
  all_goals first | omega | (unfold Window at h; omega)

theorem orphanReads {active : Fin 16} (ha : ExitStack a)
    (clean : SlotModel.FaultDispatch.Cleaned w e active i a x y)
    (mem : Frame Inputs (result y.cpu.external i code) m) :
    Frame ReadByte x.cpu.external m := by
  refine Frame.trans (clean.effect.frame.mono ?_) (Frame.trans
    ((result_fixed _ i code).mono ?_) (mem.mono fun _ hp => ReadByte.input hp))
  · intro p hp
    have := ha.lo
    have := ha.bottom
    have := UserMap.count_nat i
    have := (SlotInit.bounds i 3 (by decide)).1
    have := (readBounds hp).2
    have := awayEntry hp i
    have := awayOwner hp
    refine ⟨hp.input,?_⟩
    unfold UserMap.leaves Window
    omega
  intro p hp
  unfold fixed Window
  constructor
  · intro v
    have := awayEntry hp v
    omega
  have := awayEntry hp i
  omega

theorem orphanResult
    (frame : ∀ {r s}, Frame ReadByte r s → P r → P s)
    (release : ∀ {u v : View} {slot : Fin 16} {ad pc : Addr},
      P u.ram → ExitStack ad → Released u slot ad pc v → P v.ram)
    (ha : ExitStack a) (out : OrphanEntry w e i a ret x y)
    (mem : Frame Inputs (result y.cpu.external i code) m) (old : P x.cpu.external) :
    P m := by
  obtain ⟨_,entry,clean⟩ := out.cleanup
  obtain ⟨_,rel,mt⟩ := entry.release
  have updated := release (u := view x) old ha rel
  exact frame ((mt.mem.mono fun _ hp => ReadByte.input hp).trans (orphanReads ha clean mem)) updated

theorem faultResult
    (frame : ∀ {r s}, Frame ReadByte r s → P r → P s)
    (release : ∀ {u v : View} {slot : Fin 16} {ad pc : Addr},
      P u.ram → ExitStack ad → Released u slot ad pc v → P v.ram)
    (out : FaultDecision w e sig b k x y i n l d) (old : P x.cpu.external) :
    P d.cpu.external := by
  obtain ⟨_,_,_,_,round,_,_,_,last⟩ := out.history
  obtain ⟨_,_,_,pick,_,_,_,_,_,_,scan⟩ := round.history
  obtain ⟨_,_,_,start,_,_,_,_,_,_,_,exit,_,_,orphan,_,_,_,after,_⟩ := pick.history
  obtain ⟨_,_,_,_,dispatched,_,_,ex⟩ := exit.history
  have before : Frame ReadByte x.cpu.external start.cpu.external := by
    refine Frame.trans (orphan.first.mono ?_) (Frame.trans
      (dispatched.arrived.frame.mono ?_) (ex.run.frame.mono ?_))
    · exact fun _ hp => (readBounds hp).user_stable i
    · intro p hp
      have := (readBounds hp).2
      exact ⟨hp.input,by unfold Window; omega⟩
    intro p hp
    have := (readBounds hp).2
    exact ⟨.inl hp.input,by unfold Window; omega⟩
  have mem := after.mem.trans (after.sched.run.frame.mono fun _ hp => .inl hp)
  have ready := orphanResult frame release ⟨by decide,by decide⟩ orphan.out mem (frame before old)
  refine frame (Frame.trans (scan.mono ?_) (last.frame.mono fun _ hp => ReadByte.input hp)) ready
  intro p hp
  have := (readBounds hp).2
  exact ⟨hp.input,by unfold Window; omega⟩

theorem faultRow
    (frame : ∀ {r s}, Frame ReadByte r s → P r → P s)
    (release : ∀ {u v : View} {slot : Fin 16} {ad pc : Addr},
      P u.ram → ExitStack ad → Released u slot ad pc v → P v.ram)
    (resume : AfterFault P) : TrapRow P := by
  intro w e sig b j i l entry trap cov next old
  have src : PhysicalEntry ServiceVisits w e sig b j i :=
    ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
      entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
      ⟨entry.current.1,entry.current.2.1⟩⟩
  have queue := (entry.prior.2.2 (.inl entry.src.user.cpu.ready.slot.user.cpl)).1
  obtain ⟨_,_,_,_,plan⟩ := RunGuardCold.PhysicalEntry.trapIngressQueue src trap queue
  obtain ⟨m,d,lo,hi,path,_,exit,pre,bound,prior,files,qD⟩ :=
    ProcessSwitch.byUser plan (fun tick => tick.priv) rfl entry.here.covered next.order next.user
  have cut := src.backedVisit.forgetBacking.cut path
  obtain ⟨_,_,reap⟩ := exit.decisionQueue src pre bound prior files cut qD
  obtain ⟨t,c,lo',hi',_,_,out,hist,_⟩ :=
    ProcessSwitch.byUser reap (fun tick => tick.priv) cut.actual cut.covered hi next.user
  have common := out.commons hist src.here src.src src.tr src.log rfl
  have scan := out.waiting src.here src.src src.tr src.log rfl common
  exact resume entry scan out cov next (by omega) hi' (faultResult frame release out old)

end Regular

theorem WriteLeaf.CheckedBlocks.faults (resume : Regular.AfterFault WriteLeaf.CheckedBlocks) :
    WriteLeaf.FaultRow :=
  Regular.faultRow (P := WriteLeaf.CheckedBlocks) (fun fr old => old.read fr)
    (fun old ha done => old.exit ha done) resume

end Kernel.Proofs.Direct.ProcessFiles
