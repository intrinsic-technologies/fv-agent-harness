import Kernel.Proofs.ProcessFilesRemoveReplay
import Kernel.Proofs.ProcessFilesRemovePlan
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessFilesPhysical

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

copy_replay Kernel.Proofs.RemoveReplay [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert,
  Kernel.Proofs.Registry.PC.Avoid.followOther =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.follow,
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Proof,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.fileLeaf =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.fileLeaf,
  Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.costCarry,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.bindVariable,
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.here =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.here,
  Kernel.Proofs.Direct.Resume.PlanCost.bind =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.bind,
  Kernel.Proofs.Direct.Resume.PlanCost.map =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.map,
  Kernel.Proofs.Direct.Resume.PlanCost.mapState =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.mapState,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.recount =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.recount,
  Kernel.Proofs.Direct.Resume.PlanCost.history =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.history
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.unlinkBody

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs)
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a : PlatformState} {k : Nat} {i : Fin 16} {x : View} {m : Ram} {rs : Regs}

theorem resolveUnlink (plan : ProcessPath.Plan) (h : Call .unlink i rs m x)
    (mt : Matches x (view a)) (handler : KernelHandler w e sig)
    (inputs : FamilyFiles.ResolveInputs w e i a) (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, 0 < cost ∧ ProcessFiles.Ordinary.Cost e sig (Resolve.CallTickS w e sig) cost k a
      (fun t c => Resolve.CallResult w e sig k a 0x123fe40 (Kind.unlink.pc 42) t c ∧
        ∃ z, ProcessPath.Post a i 0x123fe40 (Kind.unlink.pc 42) z ∧ Matches z (view c)) := by
  have fetch : memLoad (view a).ram 0x123fef8 64 = Kind.unlink.pc 42 := by
    refine (mt.mem.load (n := 64) ?_).trans h.ret
    slot_guard []
  have out : Resolve.Outputs (view a) 0x123fe40 := by
    constructor <;> simp only [mt.regs,h.dir,h.ino] <;> decide
  refine plan handler inputs ks hm (mt.pc.trans h.pc)
    (by rw [mt.regs]; exact h.sp) ⟨by decide,by decide⟩ fetch
    (by rw [mt.regs]; exact h.proc) ?_ ?_ ?_ out (by decide)
  · rw [mt.regs,h.path]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,h.name]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,h.name,h.path]
    decide

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open RunGuardCold.Fresh (HistKept Tick Replied finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied)
open SlotModel.FsRun.Paths (BodyTick)
open SlotModel.FsRun.Paths.Remove (Outcome resolveUnlink)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}

def RemoveAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ j+1+1 ≤ t ∧
    ∃ l h, Arrived w e sig b j i ip 14 l h ∧ Span e sig (BodyTick w e sig b) l h t c ∧
      Outcome w e sig i l h (view c)

theorem removePlan (plan : ProcessPath.Plan) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 14)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (RemoveAt w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  obtain ⟨cost,pos,path⟩ :=
    Kernel.Proofs.RemoveReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.unlinkBody
      ent.src call pre src hist fresh hd mt (allowedEntry ent.src src fresh hd mt cap) rd kc hm
      (fun h mt => resolveUnlink plan h mt)
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨span,long,en,nb,out⟩
  exact ⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt en,
    nb,by omega,l,h,⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,
    span.map (fun _ _ _ _ _ z => z.1),out⟩

theorem removeResult (plan : ProcessPath.Plan) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 14)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ RemoveAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (removePlan plan ent call nr cap)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

end Kernel.Proofs.Direct.ProcessFiles
