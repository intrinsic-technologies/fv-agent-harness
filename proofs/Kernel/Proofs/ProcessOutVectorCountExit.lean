import Kernel.Proofs.ProcessOutVectorCountLoop
import Kernel.Proofs.ProcessOutVectorMoves

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Counted
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.Direct.SlotModel.StackCopy (SCert)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret : Addr} {j : Nat} {x : View} {a b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem faultCount {v : View} (pc : v.pc = 0x2029ff) (r : v.regs[0] ≠ 0) :
    SCert 3 v (fun z => (z.pc = 0x202a9f ∧ z.regs[4] = v.regs[4] ∧ z.ram = v.ram) ∧
      z.regs[12] ≠ kBlock) :=
  StackCopy.SCert.weaken (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyCheck pc)
    fun z h => ⟨⟨by rw [h.1,ite_eq_right r],h.2.2.1 4 (by decide) (by decide),h.2.2.2⟩,
      by rw [h.2.1]; decide⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem emptyCount {v : View} (pc : v.pc = 0x2029ff) (r : v.regs[0] = 0) (n : v.regs[3] = 0) :
    SCert (3+(2+1)) v (fun z => (z.pc = 0x202a9f ∧ z.regs[4] = v.regs[4] ∧ z.ram = v.ram) ∧
      z.regs[12] ≠ kBlock) := by
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyCheck pc)
    fun y1 h1 => ?_
  have p1 : y1.pc = 0x202a0f := by rw [h1.1,ite_eq_left r]
  have b3 : y1.regs[3] = 0 := by rw [h1.2.2.1 3 (by decide) (by decide),n]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.countCheck p1)
    fun y2 h2 => ?_
  have p2 : y2.pc = 0x202a9c := by rw [h2.1,ite_eq_left b3]
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.noVectors p2) fun z h3 => ⟨⟨h3.1,?_,?_⟩,by rw [h3.2.1]; decide⟩
  · rw [h3.2.2.1 4 (by decide) (by decide),h2.2.1,h1.2.2.1 4 (by decide) (by decide)]
  · rw [h3.2.2.2,h2.2.2,h1.2.2.2]

theorem countedExit (he : EnvValid c6iMetalLayout e) (env : Env i t (view a))
    (trail : Trail w e a b) (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (h : Caller t ret (view a)) (ex : WAtExit w t ret (view a) (view b))
    (nb : (view b).regs[12] ≠ kBlock) :
    Resume.PlanCost e sig (OutSeg w e sig C (HighCopy.PoolLog w)) 9 j b
      (fun _ c => (HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) ∧ (view c).regs[0] ≠ kBlock) := by
  have lo := env.lo
  have hi := env.hi
  have cert := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.finish h ex.pc ex.sp ex.words
  refine (countStack (C := C) (j := j) he trail.1 trail.2.1 (HighCopy.PoolLog.protects trail.1.world) kc
    cert).weaken ?_
  intro _ c ⟨r,code⟩
  obtain ⟨tc,y,out,pcy,regs,mem⟩ := TrapResult.split r
  refine ⟨⟨TrapResult.then trail (Trail.close tc ?_),code⟩,by rw [regs,out.result]; exact nb⟩
  have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = y.regs[k] := by rw [regs]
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

theorem invalidCount (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (bad : 17 ≤ (view a).regs[1].toNat)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (OutSeg w e sig C (HighCopy.PoolLog w)) n j a
      (fun _ c => (HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) ∧ (view c).regs[0] ≠ kBlock) := by
  have lo := env.lo
  have hi := env.hi
  refine ⟨_,by decide,(countStack (C := C) (j := j) he ready seg
    (HighCopy.PoolLog.protects ready.world) kc
    (invalidK h (by omega) (by omega) bad)).weaken fun {_ c} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,ex,pcz,regs,mem⟩ := TrapResult.split res
  have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regs]
  rw [ex.mem] at mem
  have fr : Frame (fun q => Inputs q ∧ (q.toNat < t.toNat + 320 ∨ t.toNat + 376 ≤ q.toNat))
      (view a).ram (view c).ram :=
    ((prologueFrame h (by omega)).mono fun _ hq => hq.2).trans (mem.mono fun _ hp => hp.1)
  refine ⟨⟨Trail.close tr ⟨pcz.trans ex.pc,(rg 4 (by decide)).trans ex.sp,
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
        have := recordsLow (Direct.FsRun.TableBytes.records hq); omega)⟩)⟩,code⟩,by rw [regs,ex.result]; decide⟩

theorem copyStop (env : Env i t x) {c g : PlatformState} (cp : WCopied w i t ret x (view c))
    (res : HighCert.TrapResult NoDev w e c (fun z =>
      (z.pc = 0x202a9f ∧ z.regs[4] = (view c).regs[4] ∧ z.ram = (view c).ram) ∧
      z.regs[12] ≠ kBlock) g) :
    Trail w e c g ∧ Stop w t ret x (view g) := by
  obtain ⟨tr,ex⟩ := exitFromW
    (Q := fun z => (z.pc = 0x202a9f ∧ z.regs[4] = (view c).regs[4] ∧ z.ram = (view c).ram) ∧
      z.regs[12] ≠ kBlock) env cp (fun _ q => q.1) res
  obtain ⟨_,_,q,_,regs,_⟩ := TrapResult.split res
  exact ⟨tr,ex,by rw [regs]; exact q.2⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Counted
