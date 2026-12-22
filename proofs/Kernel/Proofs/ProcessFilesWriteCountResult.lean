import Kernel.Proofs.ProcessFilesBody
import Kernel.Proofs.ProcessFilesWriteCountTrap
import Kernel.Proofs.ProcessFilesWriteResult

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

def CountedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ j+1+1 ≤ t ∧
    ∃ l h, Arrived w e sig b j i ip 1 l h ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
        (SlotModel.HighCopy.PoolLog w) w e sig) l h t c ∧
      SlotModel.HighCert.TrapResult (fun _ => False) w e h
        (SlotModel.DwordCompare.Write.Counted w (view h) i 0x123feb0 0x200cae) c

theorem countedPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 1) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (CountedAt w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have hw := rd.world
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  obtain ⟨ready,seg,wsrc,code⟩ :=
    RunGuardCold.Fresh.writeEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,path⟩ := SlotModel.SysTransition.Files.countedTrapPlan (C := i ≠ 0)
    (sig := sig) (k := l) call.env hw id wsrc ready seg code
  apply (RunGuardCold.Fresh.VisitRead.fileBodyRows b (CopyGuard.Caller.PlanCost.history path)
    hm (kp.root.trans src.selected.root) hw (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_dma hp)
    (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_nic hw hp)).weaken
  rintro t c ⟨ticks,secure,mx,_,long,post,cc⟩
  obtain ⟨rd2,sg,k2,d2,c2,bk,z,result,rel,fr⟩ := post
  exact ⟨RunGuardCold.Fresh.finishOf (Q := SlotModel.DwordCompare.Write.RawPost w (view h) i 0x123feb0 0x200cae) ent.src call pre src hist rd kc kp dk fresh hd mt
    ticks secure mx ⟨rd2,sg,k2,d2,c2,bk,z,result.raw,rel,fr⟩
    (fun _ out => RunGuardCold.Fresh.writeDone rfl wsrc out) cc,
    by omega,l,h,⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,secure,⟨rd2,sg,k2,d2,c2,bk,z,result,rel,fr⟩⟩

theorem countedResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 1)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ CountedAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (countedPlan ent call nr)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

theorem CountedAt.noRetry (ans : CountedAt w e sig b j i ip t c) :
    c.cpu.GPR[0] ≠ 0xfffffffffffffff5 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,result,mt,_⟩ := ans
  change (view c).regs[0] ≠ 0xfffffffffffffff5
  rw [mt.regs]
  exact result.noRetry

end Kernel.Proofs.Direct.ProcessFiles
