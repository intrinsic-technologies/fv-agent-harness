import Kernel.Proofs.ProcessFileBytesIntervals
import Kernel.Proofs.ProcessOutsideEnter
import Kernel.Proofs.ProcessFileBlocksFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall PidStep)
open RunGuardCold.Fresh (HistKept Tick)
open NetRun.DenialVisit (Widen PhysicalEntry LiveQueueVisits)
open ProcessFiles (Prior)
open ProcessFiles.WriteLeaf (BlockAtCall CheckedBlocks)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {j n num : Nat} {ip : Addr}

theorem issueBlocks (blocks : BlockAtCall w e sig b)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) :
    CheckedBlocks (traceWith e sig b j).cpu.external := by
  have hb := ent.here.boot
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  have cov := sim.covered.mpr call.covered
  have issue : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j := by
    unfold ProcessView.Call Transport.entered
    rw [sim.state (cov.mono (Nat.le_succ _)),sim.state cov]
    exact call.start.origin.entered
  have old := blocks hb cov issue
  rw [sim.state (cov.mono (Nat.le_succ _))] at old
  exact ⟨old,ent.src.resources.tables.boot.fs.blk⟩

theorem issuedArrival (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = num) (small : num < 34) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (fun l h => ProcessFiles.Arrived w e sig b j i ip num l h ∧ j < l ∧
        traceWith e sig b l = h ∧ Throughout (traceWith e sig b) j l) := by
  obtain ⟨_,_,first⟩ := ProcessFiles.entry call
  apply (first.history.toPrefix.map (Q := Prior (Tick w e sig b))
    (fun _ _ _ _ _ s => ⟨.inl (.inl s.1.1.1),
      (SlotModel.TrapLanding.Debug.Physical.priv s.1.1.1.1.1.1).1,s.2.2⟩)).bind
  rintro k a ⟨pre0,_,src⟩
  have cert := ProcessOutside.fileLeaf
    (Kernel.Proofs.OutsideFiles.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.dispatch
      src.origin (by rw [nr]; exact small))
  have run := ProcessFiles.Ordinary.followOther (i := k) (sig := sig)
    (Widen.input ProcessOutside.Keep.input) (SlotModel.kernelHandler call.env)
    src.selected.ready src.selected.kernel cert (.refl _)
  apply (run.history.toPrefix.map (Q := Prior (Tick w e sig b))
    (fun _ _ _ _ _ s => ⟨.inr (.inl (ProcessOutside.leafHistory s.original)),
      s.1.1.kernel.priv.1,s.2.2⟩)).weaken
  rintro l h ⟨span,_,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩
  rw [nr] at hd
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ s => Or.inl s.1.1.1
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ s => ProcessOutside.leafHistory s.original
  have ticks : Span e sig (Tick w e sig b) (j+1) (traceWith e sig b (j+1)) l h :=
    (pre.map (Q := Tick w e sig b) fun _ _ _ _ _ s => Or.inl s).trans
      (hist.map (Q := Tick w e sig b) fun _ _ _ _ _ s => Or.inr (Or.inl s))
  have front := pre0.map (Q := ProcessOutside.FileTick) fun _ _ _ _ _ s =>
    ProcessOutside.fileTickOfPid ent.here.boot.1 (.inl s.1.1.1)
      ((SlotModel.SysTransition.Driver.Framed.entryFrame s.1).mono
        fun _ h => ProcessOutside.Keep.input _ (.inr h))
  have rest := span.map (Q := ProcessOutside.FileTick) fun _ _ _ _ _ s =>
    ⟨s.1.1.kernel.priv.1,s.1.1.frame.mono fun _ h =>
      .inl ((ProcessOutside.tableSplit h).elim Or.inr fun f => .inl (.inr f)),
      (SlotModel.ClockRow.checkedOutside s.1.1.kernel).mono fun _ hp =>
        ProcessFiles.poolOutside ent.here.boot.1 hp⟩
  obtain ⟨_,actual,steps⟩ := (front.trans rest).traced rfl call.covered
  refine ⟨⟨k,a,pre,src,hist,rd,kc,kp,dk,?_,x,y,fresh,hd,mt⟩,?_,actual,?_⟩
  · exact ticks.fold (fun _ z => restricted w z.cpu.external) ent.here.restricted
      fun _ _ _ _ prev _ hit =>
        prev.frame ((hit.park rd.world).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  · exact ticks.fold (fun u _ => j < u) (Nat.lt_succ_self _)
      fun _ _ _ _ lo _ _ => Nat.lt_succ_of_lt lo
  have user := Kept.user (s := traceWith e sig b) (i := j) ent.log.frame
  intro t low high
  rcases Nat.eq_or_lt_of_le low with rfl | lt
  · exact user
  exact ⟨(steps t lt high).2.1,(steps t lt high).2.2⟩

end Kernel.Proofs.Direct.ProcessFileBytes
