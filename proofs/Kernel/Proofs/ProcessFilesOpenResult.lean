import Kernel.Proofs.ProcessFilesReplay
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessFilesPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.FsRun.SysOpen (OpenResolved)
open RunGuardCold.Fresh (HistKept Tick RepliedW finishAtW)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied File offset)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}

def OpenAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  RepliedW w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ j+1+1 ≤ t ∧
    ∃ k a h, AtDispatchEntry w e sig b j i ip k a ∧
      ∃ x y, SlotModel.SysTransition.Fresh i (view a) y ∧
        SlotModel.SysTransition.Handler y 4 0x200cae x ∧ Matches x (view h) ∧
        ∃ z v, OpenResolved (view h).regs (view h).ram z ∧
          SlotModel.FsRun.SysOpen.Signed.Returned (view h).regs i z v ∧ Matches v (view c)

theorem openPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (OpenAt w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  rintro l h ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩
  obtain ⟨cost,pos,path⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Signed.openBodyQ
      ent.src call pre src hist fresh hd mt (allowedEntry ent.src src fresh hd mt cap) rd kc hm (BitVec.eq_of_toNat_eq nr)
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨_,long,en,ch,fixed,nb,_,post⟩
  exact ⟨finishAtW ent.src call pre src hist rd kp dk fresh hd mt en ch fixed,
    nb,by omega,k,a,h,src,x,y,fresh,hd,mt,post⟩

theorem openResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ OpenAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (openPlan ent call nr cap)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

theorem OpenAt.fdTwo (ans : OpenAt w e sig b j i ip t c)
    (free : FreeTwo (traceWith e sig b j).cpu.external i)
    (ok : c.cpu.GPR[0].toInt ≥ 0) :
    c.cpu.GPR[0] = 2 ∧ ∃ o u, File c i 2 o u ∧ offset c.cpu.external o = 0 := by
  obtain ⟨_,_,_,_,_,_,src,_,_,fresh,hd,mt,_,_,res,ret,vm⟩ := ans
  exact ret.fdTwo vm ok (SlotModel.FsRun.SysOpen.Signed.freeAtHandler src fresh hd mt free) res

theorem openTwo (hb : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j)
    (nr : (Kernel.Spec.Execution.traceWith e sig b j).cpu.GPR[0].toNat = 4)
    (free : FreeTwo (Kernel.Spec.Execution.traceWith e sig b j).cpu.external i)
    (app : Applied (Kernel.Spec.Execution.traceWith e sig b) j t)
    (ok : (Kernel.Spec.Execution.traceWith e sig b t).cpu.GPR[0].toInt ≥ 0) :
    (Kernel.Spec.Execution.traceWith e sig b t).cpu.GPR[0] = 2 ∧
      ∃ o u, File (Kernel.Spec.Execution.traceWith e sig b t) i 2 o u ∧
        offset (Kernel.Spec.Execution.traceWith e sig b t).cpu.external o = 0 := by
  by_cases cap : Transport.procField ProcessView.link (Kernel.Spec.Execution.traceWith e sig b j) i
      ProcessView.link.procFsCapOff = 0
  · obtain ⟨err,_⟩ := deniedApplied hb cov call (by rw [nr]; unfold CheckedNumber; decide) cap app
    rw [err] at ok
    exact absurd ok (by decide)
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  rw [pre] at nr cap free
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := openResult ent issued nr cap app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  rw [sim.state cov] at ok ⊢
  exact ans.fdTwo free ok

end Kernel.Proofs.Direct.ProcessFiles
