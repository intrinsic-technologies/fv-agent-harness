import Kernel.Proofs.ProcessFileBytesRetry
import Kernel.Proofs.ProcessFileBytesAnswer
import Kernel.Proofs.ProcessFileBytesSchedule
import Kernel.Proofs.ProcessOutVectorPark
import Kernel.Proofs.ProcessOutWriteNoFile
import Kernel.Proofs.ProcessSwitchStored

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open SlotModel.SysTransition (IssuedCall raxCell rax_field stateCell state_field procWord)
open RunGuardCold.Fresh (RepliedW FreshKeepW)
open ProcessSwitch
open ProcessOutside (NoFile)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c y : PlatformState} {j n k l t : Nat} {i : Slot} {ip : Addr}

theorem AtScan.park (old : AtScan w e sig b j (traceWith e sig b j))
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (lo : j < k) (hi : k ≤ l) (adj : Adjacent (traceWith e sig b) j l)
    (issue : SavedIssue w e sig b j i ip (regRax (traceWith e sig b j).cpu) 2 y)
    (other : nr (traceWith e sig b) j ∈ [1,3] →
      NoFile (traceWith e sig b j).cpu.external i (traceWith e sig b j).cpu.GPR[7])
    (peers : ∀ v, v ≠ i → Frame (IssueBytes v) (traceWith e sig b j).cpu.external y.cpu.external) :
    AtScan w e sig b k y := by
  intro v blocked
  by_cases same : v = i
  · subst v
    refine ⟨j,ip,lo,?_,issue,?_⟩
    · exact fun r jr rk user => adj.quiet r jr (Nat.lt_of_lt_of_le rk hi) user.1
    rintro num ⟨d,o,fd,slot,tag⟩
    exact other num d o fd slot tag
  have fr := peers v same
  obtain ⟨r,pc,early,away,saved,excluded⟩ :=
    old v (blocked.before (x := traceWith e sig b j) fr)
  refine ⟨r,pc,Nat.lt_trans early lo,?_,saved.frame fr,excluded⟩
  intro t rt tk user
  rcases Nat.lt_trichotomy t j with lt | rfl | gt
  · exact away t rt lt user
  · exact same (Option.some.inj (user.2.symm.trans ent.src.user.cpu.ready.slot.active))
  exact adj.quiet t gt (Nat.lt_of_lt_of_le tk hi) user.1

theorem wideStored (call : IssuedCall w e sig b j i n ip)
    (rp : RepliedW w e sig b j i ip t c) :
    Stored w e sig b j i ip c ∧
      Frame (FreshKeepW i) (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,a,_,entry,_,_,kept,_,_,_,words⟩ := rp.route
  have fr : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external c.cpu.external :=
    (entry.frame.mono fun _ hp => hp.1.1).trans kept
  refine ⟨⟨call.start,?_,?_,fun _ ne _ =>
    (FreshKeepW.held fr ne).mono fun _ hp => hp.held⟩,fr⟩
  · intro q hq
    rw [← show (view a).regs = (view (traceWith e sig b (j+1))).regs from entry.regs]
    exact words q hq
  exact ProcessRun.role_eq (off := 692) ((FreshKeepW.guards fr).mono fun _ hp => .inr hp)
    i (by decide) (by decide)

theorem afterPark (history : UserScans) (schedule : ScanBound)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : RepliedW w e sig b j i ip t (traceWith e sig b t))
    (p : RunGuardCold.Blocked.Ready w e sig b i j t (traceWith e sig b t))
    (other : nr (traceWith e sig b) j ∈ [1,3] →
      NoFile (traceWith e sig b j).cpu.external i (traceWith e sig b j).cpu.GPR[7])
    (jt : j < t) (cov : CoveredPrefix e sig b l)
    (adj : Adjacent (traceWith e sig b) j l) (le : t ≤ l) :
    Backward (traceWith e sig b) t l := by
  have run : memLoad (traceWith e sig b t).cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have number : memLoad (traceWith e sig b t).cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    change procWord i (traceWith e sig b t).cpu.external 14 ≠ 6
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  have ticks := Kernel.Proofs.OutsidePark.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.blockPlan
    (sig := sig) (l := t) p.boot.2.1 p.selected p.reply p.ret run p.block number
  obtain ⟨k,d,long,hi,preserve,path,sel,kept,data,store⟩ :=
    Preserves.callback ticks rfl p.covered le adj.later fun hit =>
      ⟨hit.raw.kernel.priv.1,hit.words,(SlotModel.ClockRow.checkedOutside hit.raw.kernel).mono
        fun _ hp => ProcessFiles.poolOutside p.boot.1 hp⟩
  have raw := path.map (Q := RunGuardCold.Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx := raw.fold (fun _ z => z.cpu.MXCSR = (traceWith e sig b t).cpu.MXCSR) rfl
    fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  have parked := RunGuardCold.Blocked.scanBlocked p.waitingScan raw sel kept data mx store
    p.runnable p.saved p.retry
  obtain ⟨saved,fr⟩ := wideStored call rp
  have tail := Frames.block p.selected.ready sel.ready raw store
  have old := history p.boot ent.start.covered ent.src.user.cpu.ready.slot.user.cpl
  have lo : j < k := by omega
  have atK := old.park ent lo hi adj ((saved.blocked p).block store) other fun v ne =>
    ((FreshKeepW.held fr ne).trans (tail.peer v ne)).mono fun _ hp => hp.held
  have rest := (schedule cov adj.later (approachParked parked) atK hi
    (fun r kr rl => adj.quiet r (Nat.lt_of_lt_of_le lo kr) rl)).1
  exact (preserve.trans rest hi p.resources.tables.boot.fs).2

theorem afterIO (answer : ProcessFilePool.WideAnswer) (history : UserScans) (schedule : ScanBound)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : RepliedW w e sig b j i ip t (traceWith e sig b t))
    (eligible : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu))
    (other : nr (traceWith e sig b) j ∈ [1,3] →
      NoFile (traceWith e sig b j).cpu.external i (traceWith e sig b j).cpu.GPR[7])
    (long : j+1+1 ≤ t) (cov : CoveredPrefix e sig b l)
    (adj : Adjacent (traceWith e sig b) j l) (le : t ≤ l) :
    Backward (traceWith e sig b) t l := by
  by_cases block : (view (traceWith e sig b t)).regs[0] = KernelObjects.Dispatch.kBlock
  · have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
    have p := rp.blocked ent.here ent.src chk call (cost := 1) (by decide) long eligible block
    exact afterPark history schedule ent call rp p other (by omega) cov adj le
  exact afterReply answer (resumeAnswer history schedule) ent call rp block long cov adj le

end Kernel.Proofs.Direct.ProcessFileBytes
