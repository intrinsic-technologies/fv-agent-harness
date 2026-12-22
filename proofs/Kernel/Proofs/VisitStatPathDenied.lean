import Kernel.Proofs.VisitStatPathFront

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
open X86Proofs
open X86 X86.Helpers X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun

abbrev Proof := SysTransition.Driver.Checked.Safe.Proof

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked Safe.check_runnable
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked Safe.check_block
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked Safe.unwind
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked Safe.result_store
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked Safe.Reply.nonblocking
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked Safe.Rejected.answer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked statCheck
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked statTail

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed
open X86Proofs
open X86 X86.Helpers X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun

abbrev Proof := SysTransition.Driver.Framed.Safe.Proof

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed Safe.check_runnable
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed Safe.check_block
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed Safe.unwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed Safe.result_store
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed Safe.Reply.nonblocking
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed Safe.Rejected.answer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed statCheck
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed statTail

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k n : Nat} {a b : PlatformState} {i : Fin 16} {ip r : Addr}

theorem framedAnswerPlan (src : AtDispatchEntry w e sig b j i ip k a)
    (he : EnvValid c6iMetalLayout e)
    (cert : Driver.Framed.Safe.Proof n (view a) (Answer i (view a) r)) :
    Resume.PlanCost e sig (Driver.Framed.Step w e sig) n k a (Scheduled w e sig b j i ip k a n r) := by
  apply (Driver.Framed.follow (sig := sig) (k := k) he src.selected cert (.refl _)).history.weaken
  rintro l c ⟨framed,len,sel,keep,data,y,q,mt⟩
  have path := Driver.Framed.Step.path framed
  have atSched := q.atSchedule src.origin mt
  have ans : ScheduledAnswer w e (traceWith e sig b) j i r c := by
    refine ⟨sel,data.ordinary src.data,atSched.toAtSchedule,?_,atSched.guards⟩
    intro index hi
    have word := atSched.words index hi
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from src.regs] at word
    exact word
  have fr : CallFrame i a.cpu.external c.cpu.external :=
    fun p hp => (mt.mem p hp.2).trans (q.frame p hp.1)
  have dispatch := src.prefixOf (Step.path path)
  have queued : Queued w e (traceWith e sig b) j i r c :=
    ⟨ans,fun p hp => fr.fromInputs src.frame p ⟨hp.2,hp.1⟩,
      (ans.state i).trans src.origin.runnable,dispatch.current⟩
  exact ⟨src,path,len,queued,dispatch,Step.conditions path src.conditions sel.ready sel.kernel,
    keep,data,fr⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.History.VisitStatPath

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86Proofs
open X86 X86.Helpers X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

omit [Kernel.Proofs.NetworkConfig] in
theorem statRefusesF (i : Fin 16) (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    Framed.Proof 4 ⟨0x204250,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff3) := by
  have check := Framed.statCheck rs fl m i proc
  rw [cap] at check
  apply AvoidCert.bind (k := 2) check
  rintro _ rfl
  change Framed.Proof 2 ⟨0x2042d2,rs,(cmpSpec 0#32 0).store fl,m⟩ _
  exact Framed.statTail rs _ m sp word

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}

theorem deniedAnswerF {r : Addr} {cost : Nat}
    (o : Origin s j i ip x) (nr : regRax (s j).cpu = r) (low : r.toNat < 36)
    (route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e r cost)
    (cap : field (s j) i lm.procFsCapOff = 0) :
    Framed.Proof (162 + ((9 + cost) + (2 + (4 + 14)))) x
      (SysTransition.Answer i x 0xfffffffffffffff3) := by
  apply AvoidCert.bind (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num : number y = r := (f.user _ o.regs).1.trans nr
  have route' : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e (number y) cost := by
    rw [num]
    exact route
  apply AvoidCert.bind
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; omega) route')
  intro z h
  apply AvoidCert.bind (Framed.Safe.tail20843e h.pc (h.toArgs.toHeld.stack f.toCaller))
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have ram : u.ram = SysTransition.pushed y := mem.trans h.mem
  have word : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [ram,← f.spAt]
    exact f.toCaller.returnWord
  have capWord : memLoad u.ram (fieldAddr i 708) 32 = 0 := by
    have fr := (o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp
    rw [ram]
    exact (fr.load (n := 32) (role_inside i (off := 708) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 708) (by decide)).trans (congrArg UInt32.toBitVec cap))
  apply AvoidCert.bind (AvoidCert.atPc pc
    (statRefusesF i u.regs u.flags u.ram ((keep 7 (by decide) (by decide)).trans f.proc) sp word
      capWord))
  intro v d
  have same : KeepsRegs [0,1,2,4,6,8,9] y.regs v.regs := by
    intro t ht ok
    simp at ok
    exact (d.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))
  have rej : SysTransition.Rejected y 0x200cae 0xfffffffffffffff3 v := by
    refine ⟨d.pc,d.value,?_,same 5 (by decide) (by decide),same 7 (by decide) (by decide),same,
      d.memory.trans ram⟩
    rw [d.sp,f.spAt]
    rfl
  exact Framed.Safe.Rejected.answer rej f o (by decide)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (OrdinaryCall)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.ProcessRun (field lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n len : Nat} {i : Fin 16} {ip r : Addr}

theorem deniedPlanV (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = r) (low : r.toNat < 36)
    (route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e r len)
    (cap : field (traceWith e sig b j) i lm.procFsCapOff = 0) :
    ∃ c, 0 < c ∧
      Resume.PlanCost e sig (OrdinaryCall w e sig) c (j+1) (traceWith e sig b (j+1))
        (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
          j+1+c ≤ l ∧ ∃ k a, AtDispatchEntry w e sig b j i ip k a ∧
            SysTransition.History.Scheduled w e sig b j i ip k a
              (162 + ((9 + len) + (2 + (4 + 14)))) 0xfffffffffffffff3 l d) := by
  obtain ⟨c,_,entry⟩ := call.entryDriverChecked
  refine ⟨c+(162 + ((9 + len) + (2 + (4 + 14)))),by omega,?_⟩
  apply (entry.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ s => .inl (Or.inl s)).bind
  rintro k a ⟨path0,lo,ent⟩
  have path := path0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  apply ((SysTransition.History.VisitStatPath.framedAnswerPlan ent call.env
    (deniedAnswerF ent.origin nr low route cap)).history.map
    (Q := OrdinaryCall w e sig) fun _ _ _ _ _ s => .inl (.inr s)).weaken
  rintro l d ⟨_,hi,out⟩
  exact ⟨path.trans (out.path.map fun _ _ _ _ _ s => .inr s),by omega,k,a,ent,out⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
