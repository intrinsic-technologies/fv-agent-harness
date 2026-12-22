import Kernel.Proofs.ProcessFilesWriteLeaf
import Kernel.Proofs.ProcessFilesWriteLeafTrap
import Kernel.Proofs.ProcessFilesWriteResult
import Kernel.Proofs.ProcessFilesScalarInput
import Kernel.Proofs.ProcessFilesScalarReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (Tick Replied)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied Description File Inode Number)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}
  {o : Description} {u : Inode} {Q : Report}

def SelectedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (o : Description)
    (Q : Report) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ j+1+1 ≤ t ∧
    ∃ l h, Arrived w e sig b j i ip 1 l h ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
        (SlotModel.HighCopy.PoolLog w) w e sig) l h t c ∧
      SlotModel.HighCert.TrapResult (fun _ => False) w e h
        (Result w (view h) i 0x123feb0 0x200cae o Q) c

def Reports (w : InitialWorld) (i : Fin 16) (o : Description) (Q : Report) : Prop :=
  ∀ {x}, valid w → SlotModel.DwordCompare.Write.Source w i 0x123feb0 0x200cae x →
    Body w (i ≠ 0) i 0x123feb0 0x200cae x o Q

theorem plan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 1)
    (reports : Reports w i o Q) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (SelectedAt w e sig b j i ip o Q) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  have a := arrived.scalar
  have present := file_frame a.tables held
  obtain ⟨d,eq,slot⟩ := slot_at present
  have fd : (view h).regs[6] = bump d.val := by
    apply BitVec.eq_of_toNat_eq
    rw [a.fd,bump,addr_nat (by omega),eq]
  obtain ⟨k,before,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have hw := rd.world
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  obtain ⟨ready,seg,wsrc,code⟩ :=
    RunGuardCold.Fresh.writeEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,path⟩ := SlotModel.SysTransition.Files.selectedWriteTrapPlan
    (C := i ≠ 0) (sig := sig) (k := l) call.env hw id wsrc ready seg code fd slot
    (kind_at present) (reports hw wsrc)
  apply (RunGuardCold.Fresh.VisitRead.fileBody b (CopyGuard.Caller.PlanCost.history path)
    hm (kp.root.trans src.selected.root) hw (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_dma hp)
    (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_nic hw hp)).weaken
  rintro t c ⟨ticks,secure,mx,_,long,post,cc⟩
  obtain ⟨rd2,sg,k2,d2,c2,bk,z,result,rel,fr⟩ := post
  exact ⟨RunGuardCold.Fresh.finishOf
    (Q := SlotModel.DwordCompare.Write.RawPost w (view h) i 0x123feb0 0x200cae)
    ent.src call pre src hist rd kc kp dk fresh hd mt
    ticks secure mx ⟨rd2,sg,k2,d2,c2,bk,z,result.raw,rel,fr⟩
    (fun _ out => RunGuardCold.Fresh.writeDone rfl wsrc out) cc,
    by omega,l,h,⟨k,before,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,
    secure,⟨rd2,sg,k2,d2,c2,bk,z,result,rel,fr⟩⟩

theorem resultAt (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 1)
    (reports : Reports w i o Q)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
      SelectedAt w e sig b j i ip o Q t (traceWith e sig b t) :=
  atResult call.covered (plan ent call held nr reports)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

omit [Kernel.Proofs.NetworkConfig] in
theorem descriptor (num : Number c i) (nr : c.cpu.GPR[0].toNat = 1) :
    ∃ o u, File c i c.cpu.GPR[7].toNat o u := by
  rcases num with path | ⟨_,held⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at path
    omega
  exact held

theorem words : WordsFor w e sig b 1 := by
  intro i j n ip l ent call nr num lt user
  obtain ⟨o,u,held⟩ := descriptor num nr
  have reports : Reports w i o (fun _ _ _ _ _ => True) :=
    fun hw src => countedBody hw (i ≠ 0) src o
  obtain ⟨t,le,app,rp,long,_,_,_,_,_,_,_,_,_,_,z,result,rel,_⟩ :=
    resultAt ent call held nr reports lt (.inl user)
  refine (scalarReady ent call app le user rp ?_ long).words
  rw [rel.regs]
  exact result.nonblock

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
