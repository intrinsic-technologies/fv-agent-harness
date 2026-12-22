import Kernel.Proofs.ProcessFilesMkdirReplay
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.ProcessFilesScalarReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.FsRun.Paths (BodyTick)
open SlotModel.FsRun.Paths.VisitMkdir.Signed (Outcome)
open RunGuardCold.Fresh (HistKept Tick Replied finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}

def MkdirAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ j+1+1 ≤ t ∧
    ∃ l h, Arrived w e sig b j i ip 12 l h ∧ Span e sig (BodyTick w e sig b) l h t c ∧
      Outcome i (view h).regs (view h).ram (view c)

theorem mkdirPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 12)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (MkdirAt w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  obtain ⟨cost,pos,path⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed.body
      ent.src call pre src hist fresh hd mt (allowedEntry ent.src src fresh hd mt cap) rd kc hm
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨span,long,en,nb,_,post⟩
  exact ⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt en,
    nb,by omega,l,h,⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,span.map (fun _ _ _ _ _ z => z.1),post⟩

theorem mkdirResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 12)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ MkdirAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (mkdirPlan ent call nr cap)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

theorem mkdirReady (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 12)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    FileAnswer w e sig b i j l := by
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denialReady ent call (by rw [nr]; unfold CheckedNumber; decide) cap lt user
  obtain ⟨t,le,app,rp,nb,long,_⟩ := mkdirResult ent call nr cap lt (.inl user)
  exact scalarReady ent call app le user rp nb long

end Kernel.Proofs.Direct.ProcessFiles
