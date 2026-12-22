import Kernel.Proofs.ProcessSwitchImageFd
import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.ProcessSwitchStat
import Kernel.Proofs.ProcessRunCallReads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Fd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall DispatchStep)
open SlotModel.Schedule (HeldBytes)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits OrdinaryCall)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

def Region (v : Fin 16) (p : Addr) : Prop :=
  (c6iMetalLayout.slotRange v).contains p ∨ (DescriptorTables c6iMetalLayout).contains p

def Stop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) : Resume.Post := fun t d =>
  (∃ r, RunGuardCold.AnswerReady w e sig b (UserResources w) i r t d) ∧
    (∀ v, v ≠ i →
      Frame (IssueBytes v) (traceWith e sig b j).cpu.external d.cpu.external ∧
      Frame (UserState.Reads v) (traceWith e sig b j).cpu.external d.cpu.external) ∧
    ∀ v, Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external d.cpu.external

def Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (P : Check) : Prop :=
  ∃ m, Resume.PlanCost e sig P m (j+1) (traceWith e sig b (j+1)) (Stop w e sig b j i)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l n t : Nat} {i v : Fin 16} {ip r : Addr} {o : StepObs}
  {P : Check}

theorem dispatch (hw : valid w) (h : DispatchStep w e sig k a c o) (v : Fin 16) :
    Frame (Region v) a.cpu.external c.cpu.external := by
  rintro p (slot | desc)
  · rcases h with db | kern
    · exact SlotModel.ProcessRun.debug_slots db v p slot
    have step : SlotModel.ExitStep w e sig v 0 k a c o := .inl kern
    exact step.slot hw v p slot
  exact h.descriptors.fields p desc

omit [Kernel.Proofs.NetworkConfig] in
theorem regionSpan (path : Span e sig P k a l c)
    (step : ∀ {t x y obs}, P t x y obs → Frame (Region v) x.cpu.external y.cpu.external) :
    Frame (Region v) a.cpu.external c.cpu.external :=
  path.fold (fun _ z => Frame (Region v) a.cpu.external z.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans (step hit)

theorem stop (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (ready : RunGuardCold.AnswerReady w e sig b (UserResources w) i r t d)
    (held : ∀ v, v ≠ i → Frame (HeldBytes v) (traceWith e sig b j).cpu.external d.cpu.external)
    (fx : ∀ v, Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external d.cpu.external)
    (peer : ∀ v, v ≠ i → Frame (Region v) (traceWith e sig b (j+1)).cpu.external d.cpu.external) :
    Stop w e sig b j i t d := by
  refine ⟨⟨r,ready⟩,?_,fx⟩
  intro v ne
  have fr := held v ne
  have start := entry.log.peerReads ne
  refine ⟨fr.mono fun _ hp => hp.held,?_⟩
  rintro p (slot | page | desc)
  · exact (peer v ne p (.inl slot)).trans (start p (.inl slot))
  · exact fr p (.inl page.1)
  exact (peer v ne p (.inr desc)).trans (start p (.inr (.inr desc)))

theorem altered (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d)
    (res : UserResources w d)
    (held : ∀ v, v ≠ i → Frame (HeldBytes v) (traceWith e sig b j).cpu.external d.cpu.external)
    (fx : ∀ v, Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external d.cpu.external) :
    Stop w e sig b j i t d := by
  obtain ⟨_,_,pre,_,body⟩ := pk.post.route
  refine stop entry (pk.ready (by decide) res) held fx ?_
  intro v _
  exact (regionSpan pre fun s => dispatch entry.here.boot.1 s.dispatch v).trans
    (regionSpan body fun s => dispatch entry.here.boot.1 (.inr s.kernel) v)

theorem ordinary (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 5 ∨ regRax (traceWith e sig b j).cpu = 6 ∨
       regRax (traceWith e sig b j).cpu = 28 ∨ regRax (traceWith e sig b j).cpu = 29) :
    Plan w e sig b j i (OrdinaryCall w e sig) := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  rcases nr with nr | nr | nr | nr
  · obtain ⟨m,_,path⟩ := SlotModel.FsRecovery.SysClose.Replay.closeTyped call entry.src nr
    refine ⟨m,path.weaken ?_⟩
    rintro t d ⟨_,_,pre,body,len,run⟩
    obtain ⟨r,post⟩ := run.post call entry.src pre body len nr
    have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
      ⟨entry.here,entry.src,chk,call,post⟩
    exact altered entry pk (run.resources call entry.src pre body post.tables)
      (fun _ ne => run.held ne) run.fx
  · obtain ⟨m,_,path⟩ := SlotModel.SysSeek.Replay.seekTyped call entry.src nr
    refine ⟨m,path.weaken ?_⟩
    rintro t d ⟨_,_,pre,body,len,run⟩
    obtain ⟨r,post⟩ := run.post call entry.src pre body len
    have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
      ⟨entry.here,entry.src,chk,call,post⟩
    exact altered entry pk (run.resources call entry.src pre body post.tables)
      (fun _ ne => run.held ne) run.fx
  · obtain ⟨m,_,path⟩ := SlotModel.FsRun.Dup2.Reap.dup2Typed entry.here entry.src chk call nr
    refine ⟨m,(path.map (Q := OrdinaryCall w e sig) fun _ _ _ _ _ s => s.2).weaken ?_⟩
    rintro t d ⟨_,pk,res,kept⟩
    exact altered entry pk res (fun _ ne => SlotModel.FsRun.Dup2.Dup2Keep.held kept ne)
      (SlotModel.FsRun.Dup2.Dup2Keep.fx kept)
  obtain ⟨m,_,path⟩ := NetRun.DenialVisit.FcntlRow.fcntlTypedKeep (handlerEntry entry) call nr
  refine ⟨m,path.weaken ?_⟩
  rintro t d ⟨⟨r,post,res,_,held⟩,kept⟩
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
    ⟨entry.here,entry.src,chk,call,post⟩
  exact altered entry pk res held (SlotModel.FsRun.Fcntl.Quiet.Outside.image kept)

theorem Plan.image (plan : Plan w e sig b j i P)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (kernel : ∀ {t x y obs}, P t x y obs → x.cpu.CPL = 0)
    (ne : v ≠ i) (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ImageCut w e sig b v j l := by
  obtain ⟨m,path⟩ := plan
  obtain ⟨t,d,lo,hi,_,_,⟨_,ready⟩,peers,fx⟩ :=
    byUser path kernel rfl entry.here.covered lt user
  exact ImageCut.ofAnswer (by omega) hi ready (peers v ne).1 (peers v ne).2 ne (fx v)

end Kernel.Proofs.Direct.ProcessSwitch.Fd
