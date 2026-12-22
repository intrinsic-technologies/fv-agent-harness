import Harness.Proofs.Guarantees.ToolsFileFramesListSend
import Harness.Proofs.Guarantees.ToolsFileFramesCommon
import Harness.Proofs.Guarantees.ToolsFileFramesPaths

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory
open Kernel.Proofs Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessFiles
open ProcessFiles.Listing (directory)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel (KernelHandler kernelHandler)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (Tick finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied)
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}

theorem body (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (arr : Arrived w e sig b j i ip 11 l h)
    (domain : Domain (traceWith e sig b j).cpu.external) :
    ∃ cost, 0 < cost ∧ ProcessFiles.Listing.Plan w e sig b cost l h fun t c =>
      ListEnd w e sig b l h t c ∧ Listed (traceWith e sig b j) i c := by
  have first := arr.pathSlots ent call (.zero l h)
  have tables := arr.pathTables (a := h) (.refl _)
  have input := arr.scalar
  have records := arr.records
  obtain ⟨k,a,pre,src,hist,rd,kc,_,_,hm,x,y,fresh,hd,mt⟩ := arr
  have ae := allowedEntry ent.src src fresh hd mt cap
  have pc : (view h).pc = 0x2043b0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  rcases Kernel.Proofs.ListReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.listSplit pc ae
      with ⟨cost,_,pos,_,nb,proof⟩ | ⟨small,slot,dir,space⟩
  · have path :=
      Kernel.Proofs.ListReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.listEarly
        (b := b) (l := l) handler rd kc nb proof
    refine ⟨cost,pos,(CopyGuard.Caller.PlanCost.map (Q := DentsVisit w e sig b) (CopyGuard.Caller.PlanCost.history path)
      (fun _ _ _ _ _ hit => dentsOrdinary rd.world hit)).weaken ?_⟩
    rintro _ c ⟨span,_,stop,_⟩
    have tail := ToolsPaths.kernelSlots rd.world (span.map (Q := SlotModel.KernelChecked w e sig)
      fun _ _ _ _ _ hit => hit.1.1.kernel) i
    exact ⟨stop,fun p hp => (tail p hp.1).trans (first p hp.1)⟩
  have ctx := resolveInputs ent.src call pre src hist fresh hd mt ae (.zero _ _) (.refl _) rd
  have fd : DentsInput w e i h := ⟨ctx.context,ae,small,slot,dir,space⟩
  obtain ⟨_,_,ptr,held,_⟩ := directory ent.src.resources.tables input fd
  obtain ⟨cost,pos,path⟩ := directoryPlan (l := l) (b := b) fd handler pc kc hm
    input records ptr held domain
  obtain ⟨len,run⟩ := RunGuardCold.Cost.bindVariable path
    (S := fun t c => ListEnd w e sig b l h t c ∧ Listed (traceWith e sig b j) i c)
    fun packed => send fd handler hm ent.src.user.cpu.ready.slot.focus.tree input tables
      (first.trans (packed.2 i)) packed.1
  exact ⟨cost+len,by omega,run⟩

def Detailed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  ListAt w e sig b j i ip t c ∧ Listed (traceWith e sig b j) i c

theorem detailedPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 11)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (domain : Domain (traceWith e sig b j).cpu.external) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (Detailed w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  obtain ⟨cost,pos,path⟩ := body ent call cap arrived domain
  have records := arrived.records
  have saved := arrived
  obtain ⟨k,a,pre,src,hist,rd,_,kp,dk,_,_,_,fresh,hd,mt⟩ := arrived
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨span,long,⟨en,nb,changes⟩,out⟩
  exact ⟨⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt en,nb,by omega,
    changes.before records,l,h,saved,span.map (fun _ _ _ _ _ z => z.1)⟩,out⟩

theorem result (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 11)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (domain : Domain (traceWith e sig b j).cpu.external)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ Detailed w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (detailedPlan ent call nr cap domain)
    (fun _ _ h => ⟨h.1.1.ready.core.priv,h.1.1.reply.pc⟩) lt (.inr seen)

end Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory

namespace Harness.Proofs.ProcessWorkspace.StartView
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Proofs.Direct

theorem toolsListFrame :
    AfterStart (fun r k n => ∀ i j l, k ≤ j → l ≤ k+n →
      ProcessView.Next r.state i j l → ProcessView.Call large r.state i j →
      ProcessView.Registers r.state j l → ProcessView.Files.Number (r.state j) i →
      ProcessView.nr r.state j = 11 →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i)) := by
  apply toolsFileFrameOfDomain (num := 11) (by decide)
  intro w e sig b i j t n pc ent issued number allowed dom order seen
  have cap := allowed (by unfold ProcessFiles.CheckedNumber; decide)
  obtain ⟨u,le,app,_,listed⟩ := ToolsDirectory.result ent issued number cap dom order seen
  refine ⟨u,le,app,?_⟩
  unfold ProcessView.output
  rw [number]
  exact listed

end Harness.Proofs.ProcessWorkspace.StartView
