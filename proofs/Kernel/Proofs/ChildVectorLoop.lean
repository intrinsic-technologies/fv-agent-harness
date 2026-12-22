import Kernel.Proofs.ChildVectorPost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ChildVector
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {t ret acc : Addr} {u j k : Nat} {a c : PlatformState}

theorem roundPlan (rows : Recording)
    (calls : Scalar rows) (data : ChildData.StoreData)
    (he : EnvValid c6iMetalLayout e) (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (r : WRound w i t ret (view a) k acc (view c)) (head : AtHead i a t k acc c)
    (path : Span e sig (rows.check w e sig i u a) u a j c)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (rows.check w e sig i u a) n j c
      (fun _ g => (Trail w e c g ∧ RoundEnd w i t ret a k g) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable
    (S := fun _ g => (Trail w e c g ∧ RoundEnd w i t ret a k g) ∧
      Direct.SysTransition.kernelCode g.cpu.CS)
    (callPlan (sig := sig) (u := u) (j := j) rows he env small deep ready seg r head kc).history
    fun {j' d} h => by
      obtain ⟨pre,_,⟨tr,inn⟩,kd,fd,cur,arg⟩ := h
      obtain ⟨n1,_,p1⟩ := innerPlan rows calls data he env tr.1 tr.2.1 inn fd cur (path.trans pre) kd
      obtain ⟨m1,p2⟩ := RunGuardCold.Cost.bindVariable
        (S := fun _ g => (Trail w e c g ∧ RoundEnd w i t ret a k g) ∧
          Direct.SysTransition.kernelCode g.cpu.CS)
        p1 fun {j'' f} h2 => by
          obtain ⟨⟨tr2,bk⟩,kf,after⟩ := h2
          obtain ⟨n2,_,p3⟩ := postPlan (sig := sig) (u := u) (j := j'') rows he env small
            tr2.1 tr2.2.1 r bk cur arg after kf
          refine ⟨n2,p3.weaken fun h3 => ?_⟩
          exact ⟨⟨TrapResult.then (TrapResult.then tr tr2) h3.1.1,h3.1.2⟩,h3.2⟩
      exact ⟨n1+m1,p2⟩
  exact ⟨5+m,by omega,plan⟩

theorem loopPlan (rows : Recording)
    (calls : Scalar rows) (data : ChildData.StoreData)
    (he : EnvValid c6iMetalLayout e) (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) :
    ∀ (m k : Nat) (acc : Addr) (c : PlatformState) (j : Nat),
      (view a).regs[1].toNat - k = m → HighCert.Ready w e c → Trap.Segments c →
      WRound w i t ret (view a) k acc (view c) → AtHead i a t k acc c →
      Span e sig (rows.check w e sig i u a) u a j c → Direct.SysTransition.kernelCode c.cpu.CS →
      ∃ n, 0 < n ∧ Resume.PlanCost e sig (rows.check w e sig i u a) n j c
        (fun _ g => (Trail w e c g ∧ Exit w i t ret a g) ∧
          Direct.SysTransition.kernelCode g.cpu.CS) := by
  intro m
  induction m with
  | zero =>
    intro k acc c j hm _ _ r _ _ _
    have := r.lt
    omega
  | succ m ih =>
    intro k acc c j hm ready seg r head path kc
    obtain ⟨n,pos,p⟩ := roundPlan rows calls data he env small deep ready seg r head path kc
    obtain ⟨m',p'⟩ := RunGuardCold.Cost.bindVariable
      (S := fun _ g => (Trail w e c g ∧ Exit w i t ret a g) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) p.history fun {j' g} h => by
        obtain ⟨pre,_,⟨tr,out⟩,kg⟩ := h
        rcases out with ⟨acc',r',head'⟩ | ex
        · obtain ⟨n',_,p''⟩ := ih (k+1) acc' g j' (by omega) tr.1 tr.2.1 r' head' (path.trans pre) kg
          refine ⟨n',p''.weaken fun h' => ?_⟩
          exact ⟨⟨TrapResult.then tr h'.1.1,h'.1.2⟩,h'.2⟩
        · exact ⟨0,.here ⟨⟨tr,ex⟩,kg⟩⟩
    exact ⟨n+m',by omega,p'⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
