import Kernel.Proofs.VisitPollFreshRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly (Device)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry PollTickX pollEffects)
open SlotModel.Borrow.Poll (Stage PollExit pollJ)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j k l t n m : Nat} {i : Fin 16} {ip : Addr}
  {x y : View} {T : Check}

theorem handlerBacking (back : UserRun.TrapBacked h.cpu.external)
    (span : Span e sig (PollTickX w e sig b (pollJ i)) l h t c) :
    UserRun.TrapBacked c.cpu.external :=
  span.fold (fun _ z => UserRun.TrapBacked z.cpu.external) back
    fun _ _ _ _ prev _ hit p hp => hit.drop.2.present p (prev p hp)

theorem physicalBody
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (cut : AtCut VisitInvariant w e sig b j l h)
    (dev : Device w e sig b l h) (reg : RunService.Registration e sig b l h)
    (back : UserRun.TrapBacked h.cpu.external)
    (req : i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l 30)
    (plan : Resume.PlanCost e sig T m l h
      (Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))))
    (proj : ∀ {u x y o}, T u x y o → PollTickX w e sig b (pollJ i) u x y o)
    (other : i ≠ 0 → ∀ {u}, Edge e sig u (traceWith e sig b u)
      (traceWith e sig b (u+1)) (obsWith e sig b u) →
      T u (traceWith e sig b u) (traceWith e sig b (u+1)) (obsWith e sig b u) →
      UserRun.TrapBacked (traceWith e sig b u).cpu.external → PassiveAccess e sig b u) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m l h (fun t c =>
      Span e sig (PollTickX w e sig b (pollJ i)) l h t c ∧
      Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h))) t c) := by
  have act := cut.actual
  subst h
  have cal := (cut.extra ⟨j,cut.order,src.user.cpu.ready.slot.user.cpl⟩).calibrated
  refine (guardedUpdatePlan (H := VisitInvariant) cut.boot cut.covered dev reg cut.balance cal
    cut.held plan.history (fun _ hit => ⟨(proj hit).1.strong,(proj hit).1.1.2.2.2.2.1⟩) ?_).weaken
    (fun out => ⟨out.1.map fun _ _ _ _ _ hit => proj hit,out.2.2⟩)
  intro u _ path edge hit
  have sp := path.map (Q := PollTickX w e sig b (pollJ i)) fun _ _ _ _ _ tick => proj tick
  refine (pollEffects cut.boot edge (proj hit) (pollJ.nic cut.boot.1 i) ?_).update
  by_cases zero : i = 0
  · subst i
    exact .request (serviceRequest cut.boot.1 cut.covered rfl (req rfl) sp)
  exact other zero edge hit (handlerBacking back sp)

theorem replyOf (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h)
    (kp : SlotModel.Kept a h) (dk : SlotModel.DataKept a h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 30 0x200cae x) (mt : Matches x (view h))
    (span : Span e sig (PollTickX w e sig b (pollJ i)) l h t c)
    (st : Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h))) t c) :
    RepliedW w e sig b j i ip t c := by
  have frAH := toEntry fresh hd mt
  obtain ⟨en,fr⟩ := freshEnd rd.world kc (span.map fun _ _ _ _ _ hit => hit.drop) st
  have stack : SlotModel.Borrow.Poll.Stack 0x123ff18 := ⟨by decide,by decide⟩
  have bodyTick : Span e sig (Tick w e sig b) k a t c :=
    (hist.map fun _ _ _ _ _ s => .inr (.inl s)).trans (span.map fun _ _ _ _ _ hit => .inr (.inr hit.1))
  have keepAC : Frame (FreshKeepW i) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (en.keep.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
  have tablesAC : Frame FsRun.TableBytes a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hp => ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
      Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩).trans
      (fr.mono fun _ hp => SlotModel.Borrow.Poll.retryPollKept_tables stack hp)
  have chan := channelsOf src call pre ent bodyTick keepAC (FsRun.TableBytes.channels tablesAC)
  exact finishAtW src call pre ent hist rd kp dk fresh hd mt en chan
    (fixedOf src call pre ent bodyTick (FsRun.TableBytes.channels tablesAC))

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
