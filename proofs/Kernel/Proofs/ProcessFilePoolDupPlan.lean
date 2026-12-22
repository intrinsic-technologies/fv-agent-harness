import Kernel.Proofs.ProcessFilePoolDupPaths
import Kernel.Proofs.ProcessFilePoolClosePlan
import Kernel.Proofs.ProcessFilePoolClose
import Kernel.Proofs.ProcessFilePoolGeneration
import Kernel.Proofs.VisitDupFilePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Pool
open Kernel.Proofs.Direct.ProcessFilePool (Tracked trackedReply)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite)
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AnswerWords
  AtDispatchEntry AtSchedule raxCell stateCell)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP fixed_high fixed_low)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i : Fin 16} {ip : Addr} {j k : Nat} {s : TraceStates}
  {u x y z t : View}

theorem handler (peer : i ≠ 1) (o : Origin s j i ip u) (fresh : Fresh i u y)
    (hd : SysTransition.Handler y 28 0x200cae x) (mt : Matches x (view c))
    (rt : RuntimeTables w (view c).ram) :
    Tracked (FsRecovery.Close.Reap.ReleaseP (UseSet (view c) i rt.files)) OtherSite
      (prologueCost (view c) i + tailCost (view c) i rt.files + 14) (view c)
      (fun t => ∃ z, Dup2Exit w i (view c) rt.files z ∧ AtSchedule t ∧
        t.ram = memStore z.ram (raxCell i) z.regs[0]) := by
  have pc : (view c).pc = 0x202df0 := mt.pc.trans hd.pc
  have sp : (view c).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide),fresh.spAt]
  have entry : Fcntl.Caller (view c) i 0x200cae :=
    (Desc.dup2Caller fresh.toCaller (by rw [fresh.spAt]; unfold Fcntl.Stack; decide) hd).actual mt
  apply (Pool.run (words := poolWords) peer pc entry (by rw [sp]; decide)
    rt.files rt.balanced rt.boot.fs (by unfold poolWords; decide)).bind
  intro z post
  have ex := dup2Exit entry sp rt rt.files post
  have rep : SysTransition.Reply i z := by
    refine ⟨ex.pc,?_,?_,?_⟩
    · rw [ex.sp,sp]; rfl
    · rw [ex.bx,mt.regs]
      exact (hd.keep 3 (by decide) (by decide)).trans fresh.bx
    · rw [ex.r15,mt.regs]
      exact (hd.keep 15 (by decide) (by decide)).trans fresh.stride
  have top : memLoad z.ram 0x123ff48 64 = 0x2070b2 := by
    have one : memLoad z.ram 0x123ff48 64 = memLoad (view c).ram 0x123ff48 64 :=
      ex.frame.load ⟨by decide,by decide,fun _ lo _ => fixed_high room96 (Nat.le_trans (by decide) lo)⟩
    have two : memLoad (view c).ram 0x123ff48 64 = memLoad x.ram 0x123ff48 64 :=
      mt.mem.load (by direct_bounds)
    rw [one,two,hd.mem,SysTransition.pushed,fresh.spAt]
    exact (read_past _ _ _ _ _ (by decide)).trans fresh.ret.read
  have ready : memLoad z.ram (stateCell i) 32 = 1 := by
    have st := SysTransition.state_nat i
    have hy := FsRecovery.SysClose.fresh_ready o fresh
    have hx : memLoad x.ram (stateCell i) 32 = 1 :=
      ((dup2_handler_frame fresh hd).load
        ⟨by omega,by omega,fun _ _ _ => by unfold Records; omega⟩).trans hy
    have hc : memLoad (view c).ram (stateCell i) 32 = 1 :=
      (mt.mem.load ⟨by omega,by omega,fun _ _ _ => Records.input (by unfold Records; omega)⟩).trans hx
    exact (ex.frame.load ⟨by omega,by omega,fun _ _ _ => fixed_low room96
      (by unfold FsRecovery.Close.OutsideTable; omega) (by omega)⟩).trans hc
  apply (trackedReply
    (SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking rep top ready ex.value)).weaken
  exact fun _ result => ⟨z,ex,result⟩

open Kernel.Proofs.Direct.ProcessFilePool (Dispatch ReleaseTick releaseDispatch releaseBody)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AnswerAt ScheduledAnswer)
open Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap (replyKeep replyWords replyFiles dup2VisitChannels dup2Fixed)
open Assembly.Slice (AnswerStop)
set_option maxHeartbeats 750000

theorem plan {n : Nat} (route : Dispatch)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (num : ProcessView.nr (traceWith e sig b) j = 28)
    (peer : i ≠ 1) :
    Resume.PrefixPlan e sig ReleaseTick (j+1) (traceWith e sig b (j+1))
      (AnswerStop w e sig b j i) := by
  apply (releaseDispatch route entry call num (by decide)).bind
  rintro l c ⟨k,a,pre,ent,hist,sel,kp,dk,x,y,fresh,hd,mt⟩
  have src := entry.src
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have nr : regRax (traceWith e sig b j).cpu = 28 := BitVec.eq_of_toNat_eq num
  have rt : RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => Records.input hp)
  have rtc : RuntimeTables w (view c).ram := tablesAtDup2 fresh hd mt rt sel.ready
  have cert := Pool.handler peer ent.origin fresh hd mt rtc
  have plan := releaseBody (k := l) (sig := sig)
    (Widen.input fun _ hp => FsRecovery.Close.ReleaseP.input hp) (kernelHandler call.env)
    sel.ready sel.kernel cert (.refl _)
  let U := UseSet (view c) i rtc.files
  apply plan.weaken
  rintro m d ⟨wide,elapsed,rd,kd,kp2,dk2,_,t,⟨z,ex,atS,ram⟩,mt'⟩
  have body := wide.map (Q := Kernel.Proofs.Registry.PC.Avoid.Step (ReleaseP U) w e sig)
    fun _ _ _ _ _ h => Leaf.original h
  have full : Span e sig (RunGuardCold.Altered.Step w e sig) k a m d :=
    (hist.map fun _ _ _ _ _ h => RunGuardCold.Altered.Step.ofHistory h).trans
      (body.map fun _ _ _ _ _ h => RunGuardCold.Altered.Step.ofAvoid h fun _ hp => .inl hp)
  have kept := replyKeep ent fresh hd mt ex ram mt'
  have words := replyWords fresh hd mt ex ram
  have ans : AnswerAt (traceWith e sig b) j i (view (traceWith e sig b (j+1))) z.regs[0] (view d) := by
    refine ⟨⟨mt'.pc.trans atS.pc,by rw [mt'.regs,atS.sp],by rw [mt'.regs,atS.tf],
      (mt'.mem.load (by direct_bounds)).trans atS.ret⟩,?_,Dup2Keep.guards kept⟩
    intro q hq
    have word := (words.transfer mt'.mem) q hq
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
  have keep := kp.trans kp2
  have data := dk.trans dk2
  have steps := full.map (Q := KernelChecked w e sig) fun _ _ _ _ _ h => h.kernel
  have pt : Frame BootPT.area a.cpu.external d.cpu.external := fun q hq =>
    ((Dup2Keep.tables kept) q hq).trans (ent.frame q (Direct.Inputs.tables hq)).symm
  have init := ent.selected
  have seld : SlotModel.Selected w e i d :=
    ⟨rd,kd,init.system.transfer keep.regs,rd.image init.image pt,keep.root.trans init.root,
      KernelChecked.memory steps init.ready rd keep init.memory,
      by rw [data.debugctl]; exact init.off⟩
  have sa : ScheduledAnswer w e (traceWith e sig b) j i z.regs[0] d :=
    ⟨seld,data.ordinary ent.data,ans⟩
  have rtd : RuntimeTables w d.cpu.external := by
    have rt' : RuntimeTables w t.ram := by
      rw [ram]
      exact FsRecovery.SysClose.returned_tables ex.runtime i _
    exact rt'.frame (mt'.mem.mono fun _ hp => Records.input hp)
  have channels := dup2VisitChannels src call pre hist body ex (replyFiles ram mt') rtd
  have fixL := dup2Fixed src call pre hist body ex (replyFiles ram mt') rtd nr
  have hw := init.ready.world
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have fin := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 steps
  have resources : Assembly.Slice.UserResources w d :=
    res.keep rtd fin (kept.mono fun _ hp => resource_dup2Keep hp)
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le.step prev)
  have entered := hist.fold (fun u _ => k ≤ u) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le.step prev)
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip z.regs[0] 1 m d := by
    refine ⟨entry.here,src,chk,call,⟨⟨k,a,pre,ent,full⟩,by omega,sa,
      (sa.state i).trans ent.origin.runnable,
      (SysTransition.same_current (Dup2Keep.guards kept)).trans ent.origin.current,
      channels,rtd,?_,Dup2Keep.peers kept src.peers,fixL⟩⟩
    intro q hq
    exact ((Dup2Keep.driver kept) q hq).trans (call.call.frame q hq.input).symm
  exact ⟨_,pk.ready (by decide) resources⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Pool

namespace Kernel.Proofs.Direct.ProcessFilePool
set_option autoImplicit false

theorem releaseDescriptors (route : Dispatch) : DescriptorRow Releases := by
  apply descriptorRow
  intro w e sig b j i n ip ent call nr peer
  rcases nr with h | h
  · exact closePlan route ent call h peer
  exact SlotModel.FsRun.Dup2.Pool.plan route ent call h peer

theorem releaseVisits (route : Dispatch) (live : ProcessOutside.Release.LiveRow)
    (occupancy : OccupiedAtUser) (schedule : AnswerSchedule) : Row Releases :=
  releaseRow (releaseDescriptors route) (generationRow live) occupancy schedule

end Kernel.Proofs.Direct.ProcessFilePool
