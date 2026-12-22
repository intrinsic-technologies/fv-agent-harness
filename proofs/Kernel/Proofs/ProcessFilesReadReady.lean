import Kernel.Proofs.ProcessFilesBody
import Kernel.Proofs.ProcessFilesSelectedTrap
import Kernel.Proofs.ProcessFilesScalarInput
import Kernel.Proofs.ProcessFilesScalarReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (Tick Replied)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied Description Inode File)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr} {o : Description} {u : Inode}

def SelectedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (o : Description) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ j+1+1 ≤ t ∧
    ∃ l h, Arrived w e sig b j i ip 0 l h ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
        (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) l h t c ∧
      SlotModel.HighCert.TrapResult (fun _ => False) w e h
        (SlotModel.SysRead.SelectedRead i o 0x123fee0 0x200cae (view h)) c

theorem fileReadPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (SelectedAt w e sig b j i ip o) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  obtain ⟨d,fd,slot,kind⟩ := arrived.scalar.selected held
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have hw := rd.world
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  obtain ⟨ready,seg,cr,stk,res,fs,arg,code,_⟩ :=
    RunGuardCold.Fresh.readEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,path⟩ := SlotModel.SysTransition.Files.selectedReadTrapPlan (C := i ≠ 0)
    (sig := sig) (j := l) call.env ready seg id cr stk res fs arg (by decide) code fd slot kind
  apply (RunGuardCold.Fresh.VisitRead.fileBody b (CopyGuard.Caller.PlanCost.history path)
    hm (kp.root.trans src.selected.root) hw SlotModel.SysTransition.slotStores_dma
    (SlotModel.SysTransition.slotStores_nic hw)).weaken
  rintro t c ⟨ticks,secure,mx,_,long,post,cc⟩
  obtain ⟨rd2,sg,k2,d2,c2,bk,z,result,rel,fr⟩ := post
  exact ⟨RunGuardCold.Fresh.readFinish ent.src call pre src hist rd kc kp dk fresh hd mt
    ticks secure mx ⟨rd2,sg,k2,d2,c2,bk,z,result.1,rel,fr⟩ cc,by omega,l,h,⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,secure,⟨rd2,sg,k2,d2,c2,bk,z,result,rel,fr⟩⟩

theorem fileReadResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 0)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ SelectedAt w e sig b j i ip o t (traceWith e sig b t) :=
  atResult call.covered (fileReadPlan ent call held nr)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

theorem readReady (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 0)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    FileAnswer w e sig b i j l := by
  obtain ⟨t,le,app,rp,long,_,_,_,_,_,_,_,_,_,_,z,result,rel,_⟩ :=
    fileReadResult ent call held nr lt (.inl user)
  refine scalarReady ent call app le user rp ?_ long
  rw [rel.regs]
  exact result.nonblock

end Kernel.Proofs.Direct.ProcessFiles
