import Kernel.Proofs.ProcessOutVectorBound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Counted
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret acc : Addr} {k j : Nat} {x : View} {c : PlatformState}

def OnDisk (i : Fin 16) (x : View) : Prop :=
  ∃ (d : Fin 32) (o : Fin 128), x.regs[6] = bump d.val ∧ slotNumber x.ram i d = o.val + 1 ∧
    (ofKind x.ram o.val = 1 ∨ ofKind x.ram o.val = 2)

theorem countedRound (he : EnvValid c6iMetalLayout e) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) (deep : 0x1220070 ≤ t.toNat) (Ci : C → i ≠ 0)
    (calls : ScalarCountPlan) (disk : OnDisk i x) (prior : acc.toNat ≤ 4096 * k)
    (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (r : WRound w i t ret x k acc (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (OutSeg w e sig C (HighCopy.PoolLog w)) n j c
      (fun _ g => (Trail w e c g ∧ (More w i t ret x k (view g) ∨ Stop w t ret x (view g))) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  obtain ⟨d,o,fd,slot,kind⟩ := disk
  have start := (Outside.callPlanFd (C := C) (sig := sig) (j := j)
    he env small deep ready seg r kc).map (Q := OutSeg w e sig C (HighCopy.PoolLog w))
      fun _ _ _ _ _ hit => VectorFrame.segment hit
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable
    (S := fun _ g => (Trail w e c g ∧ (More w i t ret x k (view g) ∨ Stop w t ret x (view g))) ∧
      Direct.SysTransition.kernelCode g.cpu.CS)
    start fun {j' a} h => by
      obtain ⟨⟨tr,inn,loaded⟩,ka⟩ := h
      obtain ⟨num,tag,_⟩ := sameDescription inn.chan i d o
      have tag' : ofKind (view a).ram o.val = 1 ∨ ofKind (view a).ram o.val = 2 := by
        rw [← tag]
        exact kind
      obtain ⟨n1,_,p1⟩ := calls (C := C) (sig := sig) (k := j') (d := d) (o := o)
        he ready.world Ci inn.src (loaded.trans fd) (num.symm.trans slot) tag' tr.1 tr.2.1 ka
      obtain ⟨m1,p2⟩ := RunGuardCold.Cost.bindVariable
        (S := fun _ g => (Trail w e c g ∧ (More w i t ret x k (view g) ∨ Stop w t ret x (view g))) ∧
          Direct.SysTransition.kernelCode g.cpu.CS)
        p1 fun {j'' f} h2 => by
          obtain ⟨⟨res,kf⟩,count⟩ := h2
          obtain ⟨⟨tr2,bk⟩,_⟩ := Outside.innerBack env inn res kf
          obtain ⟨n2,_,p3⟩ := countedPost (C := C) (sig := sig) (j := j'')
            he env small tr2.1 tr2.2.1 r bk prior count kf
          refine ⟨n2,p3.weaken fun h3 => ?_⟩
          exact ⟨⟨TrapResult.then (TrapResult.then tr tr2) h3.1.1,h3.1.2⟩,h3.2⟩
      exact ⟨n1+m1,p2⟩
  exact ⟨5+m,by omega,plan⟩

theorem countedLoop (he : EnvValid c6iMetalLayout e) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) (deep : 0x1220070 ≤ t.toNat) (Ci : C → i ≠ 0)
    (calls : ScalarCountPlan) (disk : OnDisk i x) :
    ∀ (m k : Nat) (acc : Addr) (c : PlatformState) (j : Nat),
      x.regs[1].toNat - k = m → acc.toNat ≤ 4096 * k → HighCert.Ready w e c → Trap.Segments c →
      WRound w i t ret x k acc (view c) → Direct.SysTransition.kernelCode c.cpu.CS →
      ∃ n, 0 < n ∧ Resume.PlanCost e sig (OutSeg w e sig C (HighCopy.PoolLog w)) n j c
        (fun _ g => (Trail w e c g ∧ Stop w t ret x (view g)) ∧
          Direct.SysTransition.kernelCode g.cpu.CS) := by
  intro m
  induction m with
  | zero =>
    intro k acc c j hm _ _ _ r _
    have := r.lt
    omega
  | succ m ih =>
    intro k acc c j hm prior ready seg r kc
    obtain ⟨n,pos,p⟩ := countedRound (C := C) (sig := sig) (j := j)
      he env small deep Ci calls disk prior ready seg r kc
    obtain ⟨m',p'⟩ := RunGuardCold.Cost.bindVariable
      (S := fun _ g => (Trail w e c g ∧ Stop w t ret x (view g)) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) p fun {j' g} h => by
        obtain ⟨⟨tr,out⟩,kg⟩ := h
        rcases out with ⟨acc',sum,r'⟩ | ex
        · obtain ⟨n',_,p''⟩ := ih (k+1) acc' g j' (by omega) sum tr.1 tr.2.1 r' kg
          refine ⟨n',p''.weaken fun h' => ?_⟩
          exact ⟨⟨TrapResult.then tr h'.1.1,h'.1.2⟩,h'.2⟩
        · exact ⟨0,.here ⟨⟨tr,ex⟩,kg⟩⟩
    exact ⟨n+m',by omega,p'⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Counted
