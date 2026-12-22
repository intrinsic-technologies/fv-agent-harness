import Kernel.Proofs.ProcessPipeVectorFileAfter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Kernel.Proofs.Direct.ProcessPipeVector (Reports Supplies Copied Element Earlier finishValue Payload)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {t : Addr} {j : Nat} {a b : PlatformState} {o : Fin 128} {Q : Reports}

abbrev Answer (Q : Reports) (w : InitialWorld) (e : PlatformEnv)
    (i : Fin 16) (o : Fin 128) (t : Addr) (a : PlatformState) : Resume.Post :=
  fun _ c => c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧ (view c).regs[0] ≠ kBlock ∧
    (HighCert.TrapResult NoDev w e a (WritevDone w t 0x200cae (view a)) c ∧
      Direct.SysTransition.kernelCode c.cpu.CS) ∧ Logged Q w e i o t a c (view c).regs[0]

theorem exit (he : EnvValid c6iMetalLayout e) (env : Env i t (view a))
    (trail : Trail w e a b) (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (h : Caller t 0x200cae (view a)) (done : End Q w e i o t a b) :
    Resume.PlanCost e sig Prior 9 j b (Answer Q w e i o t a) := by
  obtain ⟨ex,nb,logged⟩ := done
  have lo := env.lo
  have hi := env.hi
  have cert := Sites.finish h ex.pc ex.sp ex.words
  refine (stack (sig := sig) (j := j) he trail.1 trail.2.1 kc cert).weaken ?_
  rintro _ c ⟨r,code⟩
  obtain ⟨tc,y,out,pcy,regs,mem,stable⟩ := splitResult r
  have ans : (view c).regs[0] = (view b).regs[12] := by rw [regs,out.result]
  refine ⟨tc.1.core.priv,pcy.trans out.pc,by rw [ans]; exact nb,
    ⟨TrapResult.then trail (Trail.close tc ?_),code⟩,?_⟩
  · have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = y.regs[k] := by rw [regs]
    rw [out.mem] at mem
    exact ⟨pcy.trans out.pc,(rg 4 (by decide)).trans out.sp,(rg 3 (by decide)).trans out.bx,
      (rg 5 (by decide)).trans out.bp,(rg 12 (by decide)).trans out.r12,
      (rg 13 (by decide)).trans out.r13,(rg 14 (by decide)).trans out.r14,
      (rg 15 (by decide)).trans out.r15,ex.kept.trans (mem.mono fun _ hp => hp.1),
      ex.drv.trans (mem.mono fun _ hp => driverIn hp),
      ex.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
      ex.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
      ex.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
        Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩
  rw [ans]
  intro pos
  obtain ⟨copy,k,acc,prev,d,f,table,earlier,bound,element,eq,fr⟩ := logged pos
  rw [out.mem] at stable
  exact ⟨copy,k,acc,prev,d,f,table,earlier,bound,element,eq,fr.trans (stable.mono fun _ h => h.1)⟩

theorem invalid (he : EnvValid c6iMetalLayout e) (h : Caller t 0x200cae (view a))
    (env : Env i t (view a)) (bad : 17 ≤ (view a).regs[1].toNat)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, Resume.PlanCost e sig Prior n j a (Answer Q w e i o t a) := by
  have lo := env.lo
  have hi := env.hi
  refine ⟨_,(stack (sig := sig) (j := j) he ready seg kc
    (Sites.invalidK h (by omega) (by omega) bad)).weaken fun {_ c} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,ex,pcz,regs,mem⟩ := TrapResult.split res
  refine ⟨tr.1.core.priv,pcz.trans ex.pc,by rw [regs,ex.result]; decide,?_,?_⟩
  · have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regs]
    rw [ex.mem] at mem
    have fr : Frame (fun q => Inputs q ∧ (q.toNat < t.toNat + 320 ∨ t.toNat + 376 ≤ q.toNat))
        (view a).ram (view c).ram :=
      ((prologueFrame h (by omega)).mono fun _ hq => hq.2).trans (mem.mono fun _ hp => hp.1)
    refine ⟨Trail.close tr ⟨pcz.trans ex.pc,(rg 4 (by decide)).trans ex.sp,
      (rg 3 (by decide)).trans ex.bx,(rg 5 (by decide)).trans ex.bp,(rg 12 (by decide)).trans ex.r12,
      (rg 13 (by decide)).trans ex.r13,(rg 14 (by decide)).trans ex.r14,(rg 15 (by decide)).trans ex.r15,
      fr.mono fun q hq => ⟨hq.1,by
        rcases hq.2 with h | h
        · exact .inl (by omega)
        · unfold BootPT.area at h; exact .inr (by omega)⟩,
      fr.mono fun q hq => ⟨driverIn hq,.inl (by unfold DwordCompare.Write.DriverWindow at hq; omega)⟩,
      fr.mono fun q hq => ⟨stackInput (by have := hq.1; omega) hq.2,.inr (by have := hq.1; omega)⟩,
      fs.frame (fr.mono fun q hq => ⟨Direct.FsRun.Records.input hq,.inl (by
        have := recordsLow hq; omega)⟩),
      Direct.FsRun.TableBytes.channels (fr.mono fun q hq =>
        ⟨Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hq),.inl (by
          have := recordsLow (Direct.FsRun.TableBytes.records hq); omega)⟩)⟩,code⟩
  intro pos
  rw [regs,ex.result] at pos
  exact ((by decide : ¬ 0 < einval.toInt) pos).elim

theorem run (supply : SupplyAt Q t) (he : EnvValid c6iMetalLayout e)
    (h : Caller t 0x200cae (view a)) (env : Env i t (view a)) (deep : 0x1220070 ≤ t.toNat)
    {fd : Fin 32} (chosen : Chosen i fd o (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (io : DwordCompare.Write.Resources a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, Resume.PlanCost e sig Prior n j a (Answer Q w e i o t a) := by
  by_cases small : (view a).regs[1].toNat ≤ 16
  · obtain ⟨n,p⟩ := start (sig := sig) (j := j) he h env small ready seg fs io kc
    obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable (S := Answer Q w e i o t a) p
      fun {l c} init => by
        obtain ⟨⟨tr,cp⟩,kc',copied⟩ := init
        obtain ⟨n',p'⟩ := after (sig := sig) (j := l) supply he env small deep chosen
          tr.1 tr.2.1 cp kc' copied
        refine ⟨n'+9,p'.bind (m := 9) ?_⟩
        rintro _ _ ⟨⟨tr',done⟩,code⟩
        exact exit he env (TrapResult.then tr tr') code h done
    exact ⟨n+m,path⟩
  exact invalid he h env (by omega) ready seg fs kc

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File

namespace Kernel.Proofs.Direct.ProcessPipeVector
open SlotModel.VectorIO (NoDev)
open SlotModel.VectorIO.Writev (WritevDone)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem filePlanWithResult {Q : Reports} (supply : Supplies Q) :
    FilePlan (fun w e sig i o j a t c =>
      (SlotModel.HighCert.TrapResult NoDev w e a (WritevDone w 0x123fda0 0x200cae (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) ∧ Payload Q w e sig i o j a t c) := by
  intro w e sig i d o j a he h env fd slot kind ready seg fs io kc
  exact SlotModel.VectorIO.Writev.File.run (Q := Q) (fd := d) (o := o) (t := 0x123fda0)
    supply he h env (by decide) ⟨fd,slot,kind⟩ ready seg fs io kc

theorem payloadPlans : PayloadPlans := by
  intro Q supply w e sig i d o j a he h env fd slot kind ready seg fs io kc
  obtain ⟨m,path⟩ := filePlanWithResult (k := j) (sig := sig) supply he h env fd slot kind
    ready seg fs io kc
  exact ⟨m,path.weaken fun r => ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.2⟩⟩

end Kernel.Proofs.Direct.ProcessPipeVector
