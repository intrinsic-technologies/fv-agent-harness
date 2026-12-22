import Kernel.Proofs.ProcessOutVectorCountExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Counted
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret : Addr} {j : Nat} {x : View}

theorem countedCopy (he : EnvValid c6iMetalLayout e) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) (deep : 0x1220070 ≤ t.toNat) (Ci : C → i ≠ 0)
    (calls : ScalarCountPlan) (disk : OnDisk i x)
    {c : PlatformState} (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (cp : WCopied w i t ret x (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (OutSeg w e sig C (HighCopy.PoolLog w)) n j c
      (fun _ g => (Trail w e c g ∧ Stop w t ret x (view g)) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  have safe := HighCopy.PoolLog.protects ready.world
  by_cases r : (view c).regs[0] = 0
  rotate_left
  · exact ⟨_,by decide,(countStack (C := C) (j := j) he ready seg safe kc
      (faultCount cp.pc r)).weaken fun hh => ⟨copyStop env cp hh.1,hh.2⟩⟩
  by_cases n : (view c).regs[3] = 0
  · exact ⟨_,by decide,(countStack (C := C) (j := j) he ready seg safe kc
      (emptyCount cp.pc r n)).weaken fun hh => ⟨copyStop env cp hh.1,hh.2⟩⟩
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable
    (S := fun _ g => (Trail w e c g ∧ Stop w t ret x (view g)) ∧
      Direct.SysTransition.kernelCode g.cpu.CS)
    (countStack (C := C) (sig := sig) (j := j) he ready seg safe kc (loopK cp.pc r n cp.bp))
    fun {j' d} hh => by
      obtain ⟨res,code⟩ := hh
      obtain ⟨tr,r0⟩ := Outside.firstRound env cp n res
      obtain ⟨n',_,p'⟩ := countedLoop (C := C) (sig := sig)
        he env small deep Ci calls disk _ 0 0 d j' rfl (by decide)
        tr.1 tr.2.1 r0 code
      refine ⟨n',p'.weaken fun h' => ?_⟩
      exact ⟨⟨TrapResult.then tr h'.1.1,h'.1.2⟩,h'.2⟩
  exact ⟨_+m,by omega,plan⟩

theorem counted (calls : ScalarCountPlan) : VectorCountPlan := by
  intro w e sig a i t ret j C d o he h env deep Ci fd slot kind ready seg fs io kc
  by_cases small : (view a).regs[1].toNat ≤ 16
  rotate_left
  · exact invalidCount (C := C) (sig := sig) (j := j) he h env (by omega) ready seg fs kc
  have disk : OnDisk i (view a) := ⟨d,o,fd,slot,kind⟩
  obtain ⟨n,pos,before⟩ := startPlanW
    (C := C) (sig := sig) (j := j) he h env small Ci ready seg fs io kc
  have p := before.map (Q := OutSeg w e sig C (HighCopy.PoolLog w))
    fun _ _ _ _ _ h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable
    (S := fun _ c => (HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
      Direct.SysTransition.kernelCode c.cpu.CS) ∧ (view c).regs[0] ≠ kBlock) p
    fun {j' c} hc => by
      obtain ⟨⟨tr,cp⟩,kc'⟩ := hc
      obtain ⟨n1,_,p1⟩ := countedCopy (C := C) (sig := sig) (j := j') he env small deep Ci calls disk
        tr.1 tr.2.1 cp kc'
      obtain ⟨m1,p2⟩ := RunGuardCold.Cost.bindVariable
        (S := fun _ c => (HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
          Direct.SysTransition.kernelCode c.cpu.CS) ∧ (view c).regs[0] ≠ kBlock) p1
        fun {j'' g} hg => by
          obtain ⟨⟨tr2,ex,nb⟩,kg⟩ := hg
          exact ⟨9,countedExit (C := C) (sig := sig) (j := j'') he env
            (TrapResult.then tr tr2) kg h ex nb⟩
      exact ⟨n1+m1,p2⟩
  exact ⟨n+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Counted

namespace Kernel.Proofs.Direct.ProcessOutside

theorem vectorCountPlan (calls : ScalarCountPlan) : VectorCountPlan :=
  SlotModel.VectorIO.Writev.Counted.counted calls

end Kernel.Proofs.Direct.ProcessOutside
