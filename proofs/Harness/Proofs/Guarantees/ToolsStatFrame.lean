import Harness.Proofs.Guarantees.ToolsStatFinish
import Harness.Proofs.Guarantees.ToolsFileFrames

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView.ToolsStat
open Kernel.Proofs Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel (KernelHandler kernelHandler)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles
open SlotModel.FsRun.FamilyFiles.StatData (StatBytes finishSlots)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (VStatTick VStep)
open Kernel.Proofs.FileStatReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
  (vFollowLeaf vResolveS)
open Direct.LoaderBoundary (AvoidCert)
open RunGuardCold.Fresh (Tick finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}

theorem body (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (arr : Arrived w e sig b j i ip 8 l h) :
    ∃ cost, 0 < cost ∧ Ordinary.Cost e sig (VStatTick w e sig i b) cost l h fun t c =>
      StatEnd w e sig b l h t c ∧ StatBytes (traceWith e sig b j) i c := by
  have saved := arr
  obtain ⟨k,a,pre,src,hist,rd,kc,_,_,hm,x,y,fresh,hd,mt⟩ := arr
  have entry := allowedEntry ent.src src fresh hd mt cap
  have pc : (view h).pc = 0x204250 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have front := vFollowLeaf (B := VStep w e sig i) (base := b) (k := l) handler rd kc
    (fun hit => .inl hit) (AvoidCert.atPc pc
      (Kernel.Proofs.FileStatReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.statCall (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  let endAt := fun t f => StatEnd w e sig b l h t f ∧ StatBytes (traceWith e sig b j) i f
  suffices ∃ m, Ordinary.Cost e sig (VStatTick w e sig i b) (14+m) l h endAt by
    obtain ⟨m,path⟩ := this
    exact ⟨14+m,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable front
  rintro t c ⟨steps,first,z,inv,rel⟩
  have out := inv.transfer rel
  have inputs := resolveInputs ent.src call pre src hist fresh hd mt entry steps out.frame first.ready
  have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨p,plan⟩ := statSigned saved entry out steps handler inputs first.kernel hc
  have middle := vResolveS (B := VStep w e sig i) (base := b) rd.world hc
    (fun hit => .inr (.inl hit)) (Resume.PlanCost.history plan)
  suffices ∃ m, Ordinary.Cost e sig (VStatTick w e sig i b) (p+m) t c endAt by
    obtain ⟨m,path⟩ := this
    exact ⟨p+m,path⟩
  apply RunGuardCold.Cost.bindVariable middle
  rintro u d ⟨path,_,result,bad,_⟩
  have second := resolveSegEnd b rd.world hc result
  obtain ⟨v,post,matchR⟩ := result.result
  have ready := out.resolved entry.ret post matchR
  have fr : Frame (fun q => Inputs q ∧ ¬ Scratch q) (view c).ram (view d).ram :=
    fun q hp => (ready.frame q hp).trans (out.frame q hp).symm
  have state : SlotModel.FsRun.FamilyFiles.StatAt w e sig b i l h u d :=
    ⟨first.trans second,inputs.context.after second fr,result.memory,ready⟩
  have slots := path.fold (fun _ z => Frame (c6iMetalLayout.slotRange i).contains
    (traceWith e sig b j).cpu.external z.cpu.external) (saved.pathSlots ent call steps)
    (fun _ _ _ _ prev _ hit => prev.trans (ToolsPaths.pathSlot rd.world hit.1 i))
  have tables := saved.pathTables (a := d) (ready.frame.mono (by
    intro p hp
    refine ⟨hp.1,?_⟩
    intro inside
    apply hp.2
    unfold Scratch Window at inside
    unfold SlotModel.FsRun.Paths.pathScratch Window
    omega))
  exact finishSlots state bad entry handler ent.src.user.cpu.ready.slot.focus.tree saved.scalar tables slots

def Detailed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  ProcessFiles.StatAt w e sig b j i ip t c ∧ StatBytes (traceWith e sig b j) i c

theorem detailedPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 8)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (Detailed w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  obtain ⟨cost,pos,path⟩ := body ent call cap arrived
  obtain ⟨k,a,pre,src,hist,rd,_,kp,dk,_,_,_,fresh,hd,mt⟩ := arrived
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨_,long,⟨en,nb⟩,out⟩
  exact ⟨⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt en,nb,by omega⟩,out⟩

theorem result (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 8)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ Detailed w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (detailedPlan ent call nr cap)
    (fun _ _ h => ⟨h.1.1.ready.core.priv,h.1.1.reply.pc⟩) lt (.inr seen)

end Harness.Proofs.ProcessWorkspace.StartView.ToolsStat

namespace Harness.Proofs.ProcessWorkspace.StartView
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Proofs.Direct

theorem toolsStatFrame :
    AfterStart (fun r k n => ∀ i j l, k ≤ j → l ≤ k+n →
      ProcessView.Next r.state i j l → ProcessView.Call large r.state i j →
      ProcessView.Registers r.state j l → ProcessView.Files.Number (r.state j) i →
      ProcessView.nr r.state j = 8 →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i)) := by
  apply toolsFileFrameOfResult (num := 8) (by decide)
  intro w e sig b i j t n pc ent issued number allowed order seen
  have cap := allowed (by unfold ProcessFiles.CheckedNumber; decide)
  obtain ⟨u,le,app,_,listed⟩ := ToolsStat.result ent issued number cap order seen
  refine ⟨u,le,app,?_⟩
  unfold ProcessView.output
  rw [number]
  exact listed

end Harness.Proofs.ProcessWorkspace.StartView
