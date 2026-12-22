import Kernel.Proofs.ProcessFilesWriteLeafMapSites
import Kernel.Proofs.ProcessFilesScalarInput
import Kernel.Proofs.ProcessFileRegularBlock

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Files
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {a : PlatformState} {ret s : Addr} {k : Nat} {i : Fin 16}

theorem mappedTrapPlan (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ CopyGuard.Caller.PlanCost ProcessFiles.Ordinary.test e sig
      (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRx (TameKcS C (NonRow PhysKeep) (fun _ => False) (HighCopy.PoolLog w) w e sig))) n k a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a
        (ProcessFiles.WriteLeaf.Final w (view a) i s ret) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := ProcessFiles.WriteLeaf.finalTrack hw Ci src
  exact ⟨n,pos,(followCodeUK (i := k) (fileTrapCode (e := e) (sig := sig) t) (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p fun _ hp => PhysKeep.nmi hp.1) kc).weaken fun h => ⟨h.1.2,h.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Files

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (Tick Replied)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr} {P : Ram → Prop}

theorem MappedAt.moved (a : MappedAt w e sig b j i ip t c) :
    Moved (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,h,arr,_,_,_,_,_,_,_,z,result,mt,_⟩ := a
  exact ⟨h.cpu.external,arr.scalar.tables.mono fun _ hp => .inl hp,
    result.2.after (mt.direct.mem.mono fun _ hp =>
      FsRun.Records.input (FsRun.TableBytes.records (.inl hp)))⟩

theorem atResultOfMoved (keep : ∀ {m r}, P m → RamfsInv FsRun.poolWords m → Moved m r → P r) :
    Regular.AtResult P MappedAt := by
  intro w e sig b j i n ip t c ent _ ans old
  exact keep old ent.src.resources.tables.boot.fs ans.moved

theorem mappedPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 1) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (MappedAt w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have hw := rd.world
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  obtain ⟨ready,seg,wsrc,code⟩ :=
    RunGuardCold.Fresh.writeEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,path⟩ := SlotModel.SysTransition.Files.mappedTrapPlan (C := i ≠ 0)
    (sig := sig) (k := l) call.env hw id wsrc ready seg code
  apply (RunGuardCold.Fresh.VisitRead.fileBodyRows b (CopyGuard.Caller.PlanCost.history path)
    hm (kp.root.trans src.selected.root) hw (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_dma hp)
    (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_nic hw hp)).weaken
  rintro t c ⟨ticks,secure,mx,_,long,post,cc⟩
  obtain ⟨rd2,sg,k2,d2,c2,bk,z,result,rel,fr⟩ := post
  exact ⟨RunGuardCold.Fresh.finishOf
    (Q := SlotModel.DwordCompare.Write.RawPost w (view h) i 0x123feb0 0x200cae)
    ent.src call pre src hist rd kc kp dk fresh hd mt
    ticks secure mx ⟨rd2,sg,k2,d2,c2,bk,z,result.counted.raw,rel,fr⟩
    (fun _ out => RunGuardCold.Fresh.writeDone rfl wsrc out) cc,
    by omega,l,h,⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,
    secure,⟨rd2,sg,k2,d2,c2,bk,z,result,rel,fr⟩⟩

theorem mappedResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 1)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ MappedAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (mappedPlan ent call nr)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

theorem callRow (scalar : Regular.ScalarRow P) (blocked : Regular.BlockedRow P)
    (step : Regular.AtResult P MappedAt) : Regular.CallRow P (fun nr => nr = 1) := by
  intro w e sig b j i n ip l ent call nr cov next old
  obtain ⟨t,le,_,ans⟩ := mappedResult ent call nr next.order (.inl next.user)
  have now := step ent call ans old
  by_cases block : (view (traceWith e sig b t)).regs[0] = KernelObjects.Dispatch.kBlock
  · have retry : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu) := by
      rw [show regRax (traceWith e sig b j).cpu = 1 from BitVec.eq_of_toNat_eq nr]
      unfold Assembly.Slice.RetryNumber
      decide
    exact blocked ent call cov next le ans.1 retry block ans.2.1 now
  exact scalar ent call cov next le ans.1 block ans.2.1 now

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
