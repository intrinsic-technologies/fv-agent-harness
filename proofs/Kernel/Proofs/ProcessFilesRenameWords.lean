import Kernel.Proofs.ProcessFilesRename
import Kernel.Proofs.ProcessFilesRenameReplay
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.ProcessFilesScalarReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open RunGuardCold.Fresh (Tick Replied finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j n : Nat} {ip : Addr}

theorem renamePlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 15)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (fun t c => Replied w e sig b j i ip t c ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ j+1+1 ≤ t) := by
  apply (arrival ent call nr (by decide)).bind
  rintro l h ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩
  obtain ⟨cost,pos,path⟩ :=
    Kernel.Proofs.RenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.renameBody
      ent.src call pre src hist fresh hd mt (allowedEntry ent.src src fresh hd mt cap) rd kc hm
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨_,long,en,nb,_⟩
  exact ⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt en,nb,by omega⟩

theorem renameWords : WordsFor w e sig b 15 := by
  intro i j n ip l ent call nr _ lt user
  apply FileAnswer.words
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denialReady ent call (by rw [nr]; unfold CheckedNumber; decide) cap lt user
  obtain ⟨t,le,app,rp,nb,long⟩ := atResult call.covered (renamePlan ent call nr cap)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt (.inl user)
  exact scalarReady ent call app le user rp nb long

end Kernel.Proofs.Direct.ProcessFiles
