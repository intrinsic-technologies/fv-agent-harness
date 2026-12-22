import Kernel.Proofs.ChildVectorAfter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ChildVector
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {t ret : Addr} {u j : Nat} {a b : PlatformState}

abbrev Complete (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (t ret : Addr)
    (a : PlatformState) (_ : Nat) (c : PlatformState) : Prop :=
  HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
    Direct.SysTransition.kernelCode c.cpu.CS ∧ ∀ z, Original i z a → BlockedQuiet i a c

theorem exitPlan (rows : Recording)
    (he : EnvValid c6iMetalLayout e) (env : Env i t (view a))
    (trail : Trail w e a b) (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (h : Caller t ret (view a)) (endState : Exit w i t ret a b) :
    Resume.PlanCost e sig (rows.check w e sig i u a) 9 j b (Complete w e i t ret a) := by
  obtain ⟨ex,quiet⟩ := endState
  have lo := env.lo
  have hi := env.hi
  have cert := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.finish h ex.pc ex.sp ex.words
  refine (ChildVector.stackPlan (u := u) (a := a) (i := i) (j := j)
    rows he trail.1 trail.2.1 kc cert).weaken ?_
  intro _ c ⟨r,code,stable⟩
  obtain ⟨tc,y,out,pcy,regs,mem⟩ := TrapResult.split r
  have stopped : ∀ z, Original i z a → BlockedQuiet i a c := by
    intro z orig block p sel
    rw [regs,out.result] at block
    exact (stable.count p).trans (quiet z orig block p sel)
  refine ⟨TrapResult.then trail (Trail.close tc ?_),code,stopped⟩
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

theorem invalidPlan (rows : Recording)
    (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (bad : 17 ≤ (view a).regs[1].toNat)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (rows.check w e sig i u a) n u a
      (Complete w e i t ret a) := by
  have lo := env.lo
  have hi := env.hi
  refine ⟨_,by decide,(ChildVector.stackPlan (u := u) (a := a) (i := i) (j := u)
    rows he ready seg kc (invalidK h (by omega) (by omega) bad)).weaken fun {_ c} hh => ?_⟩
  obtain ⟨res,code,stable⟩ := hh
  obtain ⟨tr,z,ex,pcz,regs,mem⟩ := TrapResult.split res
  have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regs]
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
        have := recordsLow (Direct.FsRun.TableBytes.records hq); omega)⟩)⟩,code,fun _ _ _ p _ => stable.count p⟩

def Recorded (rows : Recording) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Fin 16} {t ret : Addr} {u : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → Caller t ret (view a) → Env i t (view a) →
    0x1220070 ≤ t.toNat → HighCert.Ready w e a → Trap.Segments a →
    Direct.FsRun.RuntimeTables w a.cpu.external → DwordCompare.Write.Resources a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (rows.check w e sig i u a) n u a (Complete w e i t ret a)

theorem recorded (rows : Recording)
    (calls : Scalar rows) (data : ChildData.StoreData) : Recorded rows := by
  intro w e sig i t ret u a he h env deep ready seg fs io kc
  by_cases small : (view a).regs[1].toNat ≤ 16
  rotate_left
  · exact invalidPlan rows he h env (by omega) ready seg fs kc
  obtain ⟨n,pos,p⟩ := start (sig := sig) (j := u) rows he h env small ready seg fs io kc
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable
    (S := Complete w e i t ret a) p.history fun {j' c} hc => by
      obtain ⟨path,_,⟨tr,cp⟩,kc',kept,tables⟩ := hc
      obtain ⟨n1,_,p1⟩ := afterCopy rows calls data he env small deep tr.1 tr.2.1 cp kc' kept tables path
      obtain ⟨m1,p2⟩ := RunGuardCold.Cost.bindVariable
        (S := Complete w e i t ret a) p1 fun {j'' g} hg => by
          obtain ⟨⟨tr2,ex⟩,kg⟩ := hg
          exact ⟨9,exitPlan rows he env (TrapResult.then tr tr2) kg h ex⟩
      exact ⟨n1+m1,p2⟩
  exact ⟨n+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
