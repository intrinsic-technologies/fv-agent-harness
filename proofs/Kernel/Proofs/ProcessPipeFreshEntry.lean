import Kernel.Proofs.ProcessPipeFreshDispatch
import Kernel.Proofs.ProcessPipeCallInterface

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (FreshKeep readEntry writeEntry toEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {k j u n : Nat} {ip : Addr} {i : Slot} {p : Rings.Pipe} {wr : Bool}

def freshStack (wr : Bool) : Addr := if wr then 0x123feb0 else 0x123fee0

theorem DispatchRoute.context
    (route : DispatchRoute w e sig b j i ip u h)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) :
    restricted w h.cpu.external ∧ h.cpu.CR3 = c6iMetalLayout.slotPml4 i := by
  have hm := route.ticks.fold (fun _ z => restricted w z.cpu.external) entry.here.restricted
    fun _ _ _ _ old _ hit =>
      old.frame ((hit.park entry.here.boot.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨_,_,_,ent,_,_,_,kp,_⟩ := route
  exact ⟨hm,kp.root.trans ent.selected.root⟩

theorem DispatchRoute.away
    (route : DispatchRoute w e sig b j i ip u h)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) :
    Away (traceWith e sig b) i j u := by
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have pre := entry.here.covered
  obtain ⟨full,_,steps⟩ := route.ticks.traced (b₀ := b) rfl pre
  intro t lo hi user
  have bad := user.1
  rw [sim.state ((sim.covered.mpr full).mono (Nat.le_of_lt hi))] at bad
  have kernel := ((steps t lo hi).park entry.here.boot.1).2.2.2.2.1.priv
  exact absurd (kernel.symm.trans bad) (by decide)

theorem DispatchRoute.attempt
    (route : DispatchRoute w e sig b j i ip u (traceWith e sig b u))
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (issue : ScalarIssue (traceWith e sig b) k i j p wr) (lo : j < u)
    (quiet : FreshQuiet (traceWith e sig b) j u) :
    AttemptEntry (traceWith e sig b) i j u p := by
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have atJ := sim.state ((sim.covered.mpr call.covered).mono (Nat.le_succ _))
  have read := route.reads entry call i
  obtain ⟨_,a,_,ent,_,_,_,_,_,_,_,fresh,hd,mt⟩ := route
  refine ⟨lo,?_,by rw [atJ]; exact read,quiet.boot (Nat.le_of_lt lo) issue.endpoint.1,?_⟩
  · obtain ⟨fd,ptr,len⟩ := freshArguments (a := traceWith e sig b u) ent.origin fresh hd mt
    exact ⟨by rw [atJ]; exact fd,by rw [atJ]; exact ptr,by rw [atJ]; exact len⟩
  have keep : Frame (FreshKeep i) (Checked.Execution.traceWith e sig b j).cpu.external
      (traceWith e sig b u).cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans
      ((toEntry fresh hd mt).mono fun _ hp => ⟨hp.1,hp.2.1⟩)
  unfold pid
  rw [atJ]
  exact ProcessRun.role_eq (off := 692)
    ((FreshKeep.guards keep).mono fun _ hp => .inr hp) i (by decide) (by decide)

structure FreshInput (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (i : Slot) (wr : Bool) : Prop where
  ready : SlotModel.HighCert.Ready w e a
  seg : SlotModel.Trap.Segments a
  code : Direct.SysTransition.kernelCode a.cpu.CS
  source : if wr then SlotModel.DwordCompare.Write.Source w i (freshStack wr) 0x200cae (view a) else
    SlotModel.SysRead.Caller (freshStack wr) 0x200cae (view a) ∧
    SlotModel.SysRead.Stack (freshStack wr) ∧ SlotModel.SysRead.Resident a.cpu.external i ∧
    SlotModel.SysRead.Files w a.cpu.external ∧ (view a).regs[7] = Transport.proc .pinned i ∧
    (0x200cae : Addr) ≠ 0x202520

theorem DispatchRoute.input
    (route : DispatchRoute w e sig b j i ip u (traceWith e sig b u))
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (num : (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat = scalar wr) :
    FreshInput w e (traceWith e sig b u) i wr := by
  obtain ⟨_,_,pre,ent,hist,rd,kc,_,_,_,_,fresh,hd,mt⟩ := route
  rw [num] at hd
  cases wr
  · obtain ⟨ready,seg,caller,stack,mem,files,args,code,_⟩ :=
      readEntry call entry.src pre ent hist rd kc fresh hd mt
    exact ⟨ready,seg,code,caller,stack,mem,files,args,by decide⟩
  obtain ⟨ready,seg,src,code⟩ := writeEntry call entry.src pre ent hist rd kc fresh hd mt
  exact ⟨ready,seg,code,src⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem freshEligible
    (num : (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat = scalar wr) :
    Assembly.Slice.RetryNumber (regRax (Checked.Execution.traceWith e sig b j).cpu) := by
  unfold Assembly.Slice.RetryNumber
  cases wr
  · rw [show regRax (Checked.Execution.traceWith e sig b j).cpu = 0 from BitVec.eq_of_toNat_eq num]
    decide
  rw [show regRax (Checked.Execution.traceWith e sig b j).cpu = 1 from BitVec.eq_of_toNat_eq num]
  decide

theorem DispatchRoute.handler
    (route : DispatchRoute w e sig b j i ip u (traceWith e sig b u))
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (issue : ScalarIssue (traceWith e sig b) k i j p wr)
    (attempt : AttemptEntry (traceWith e sig b) i j u p)
    (quiet : FreshQuiet (traceWith e sig b) j u) :
    HandlerEntry w e (traceWith e sig b u) i p wr (freshStack wr) 0x200cae := by
  have num := freshNumber (ProcessBoundary.replay entry.here.boot) call issue
  have input := route.input entry call num
  have sel := selectedFrame (FsRun.SameChannels.of_files
    (quiet.frame (Nat.le_of_lt attempt.before) (Nat.le_refl _))) (selectedOfEndpoint issue.endpoint)
  rw [← attempt.args.fd] at sel
  refine ⟨input.ready,input.seg,input.code,sel,?_⟩
  have source := input.source
  cases wr
  · simp only [Bool.false_eq_true,ite_false] at source ⊢
    exact ⟨source.1,source.2.1,source.2.2.1,source.2.2.2.2⟩
  exact source

end Kernel.Proofs.Direct.ProcessPipeCall
