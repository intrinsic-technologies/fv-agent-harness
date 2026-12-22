import Kernel.Proofs.ProcessFilesBody
import Kernel.Proofs.ProcessFilesReadTrap
import Kernel.Proofs.ProcessFilesReadFacts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (Tick Replied)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}

def ReadAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ j+1+1 ≤ t ∧
    ∃ l h, Arrived w e sig b j i ip 0 l h ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
        (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) l h t c ∧
      SlotModel.HighCert.TrapResult (fun _ => False) w e h
        (SlotModel.SysRead.Post i 0x123fee0 0x200cae (view h)) c

theorem readPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (ReadAt w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have hw := rd.world
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  obtain ⟨ready,seg,cr,stk,res,fs,arg,code,_⟩ :=
    RunGuardCold.Fresh.readEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,path⟩ := SlotModel.SysTransition.Files.readTrapPlan (C := i ≠ 0)
    (sig := sig) (j := l) call.env ready seg id cr stk res fs arg (by decide) code
  apply (RunGuardCold.Fresh.VisitRead.fileBodyRows b (CopyGuard.Caller.PlanCost.history path)
    hm (kp.root.trans src.selected.root) hw SlotModel.SysTransition.slotStores_dma
    (SlotModel.SysTransition.slotStores_nic hw)).weaken
  rintro t c ⟨ticks,secure,mx,_,long,post,cc⟩
  exact ⟨RunGuardCold.Fresh.readFinish ent.src call pre src hist rd kc kp dk fresh hd mt
    ticks secure mx post cc,by omega,l,h,⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,secure,post⟩

theorem readResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 0)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ ReadAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (readPlan ent call nr)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

end Kernel.Proofs.Direct.ProcessFiles
