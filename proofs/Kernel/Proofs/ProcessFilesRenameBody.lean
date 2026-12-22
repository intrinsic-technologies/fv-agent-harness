import Kernel.Proofs.ProcessFilesRenamePlan
import Kernel.Proofs.ProcessFilesRenameWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
open Paths (PathResultF BodyTick pathScratch callerUid)
open Kernel.Proofs.Direct.ProcessFiles.Ordinary (Cost)
open Kernel.Proofs.RenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Paths (pathWalkS pathTypedS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {m : Ram} {rs : Regs}

def Detail (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (l : Nat)
    (h : PlatformState) (i : Fin 16) (d : View) : Prop :=
  ∃ t a v, Span e sig (KernelChecked w e sig) l h t a ∧
    OldCall i (view h).regs (view h).ram v ∧ Matches v (view a) ∧
    Outcome w e sig t a i (view h).regs (view h).ram d

theorem renameBody (plan : ProcessPath.Plan)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 15 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Cost e sig (BodyTick w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Detail w e sig l h i (view c)) := by
  have pc : (view h).pc = 0x204ab0 := mt.pc.trans (hd.pc.trans rfl)
  have handler : KernelHandler w e sig := kernelHandler call.env
  have old := Paths.Remove.entryTables src ent fresh hd mt rd
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (Kernel.Proofs.RenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.renameEnter (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ r, Cost e sig (Resolve.CallTickS w e sig) ((2+(6+(7+1)))+r) l h
      (fun t c => EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Detail w e sig l h i (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨(2+(6+(7+1)))+r,by omega,pathTypedS b rd.world hm plan⟩
  apply ProcessFiles.Ordinary.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := lookups (k := t) plan out rel entry.ret old entry.uid b handler inputs
    front.kernel mem
  refine ⟨r,CopyGuard.Caller.PlanCost.weaken tail ?_⟩
  rintro u d ⟨rest,result,post⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,t,c,z,steps,out,rel,post⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.FsRun.Paths (BodyTick)
open SlotModel.FsRun.Rename.Trace (Detail)
open RunGuardCold.Fresh (HistKept Tick Replied finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}

def RenameAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ j+1+1 ≤ t ∧
    ∃ l h, Arrived w e sig b j i ip 15 l h ∧ Span e sig (BodyTick w e sig b) l h t c ∧
      Detail w e sig l h i (view c)

theorem renameDetailPlan (plan : ProcessPath.Plan) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 15)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (RenameAt w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  obtain ⟨cost,pos,path⟩ :=
    SlotModel.FsRun.Rename.Trace.renameBody plan
      ent.src call pre src hist fresh hd mt (allowedEntry ent.src src fresh hd mt cap) rd kc hm
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨span,long,en,nb,post⟩
  exact ⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt en,
    nb,by omega,l,h,⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,span.map (fun _ _ _ _ _ z => z.1),post⟩

theorem renameResult (plan : ProcessPath.Plan) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 15)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ RenameAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (renameDetailPlan plan ent call nr cap)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

end Kernel.Proofs.Direct.ProcessFiles
