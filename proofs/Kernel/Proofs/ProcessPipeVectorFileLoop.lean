import Kernel.Proofs.ProcessPipeVectorFilePost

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
  {t acc : Addr} {j k : Nat} {a copy c : PlatformState}
  {fd : Fin 32} {o : Fin 128} {Q : Reports}

theorem iteration (supply : SupplyAt Q t) (he : EnvValid c6iMetalLayout e)
    (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) (chosen : Chosen i fd o (view a))
    (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (r : WRound w i t 0x200cae (view a) k acc (view c))
    (log : Progress Q w e i o t a copy k acc (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    ∃ n, Resume.PlanCost e sig Prior n j c (fun _ g =>
      (Trail w e c g ∧ RoundEnd Q w e i o t a copy k g) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have lt := r.lt
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have bq : (t+64 + bump (16*k)).toNat = t.toNat+64+16*k := by
    rw [show bump (16*k) = BitVec.ofNat 64 (16*k) from rfl,addr_sum _ _ (by omega),b64]
  have bq8 : (t+64 + bump (16*k) + 8).toNat = t.toNat+72+16*k := by
    show (t+64 + bump (16*k) + BitVec.ofNat 64 8).toNat = _
    rw [addr_sum _ 8 (by omega),bq]
    omega
  have ptr : Inside (Kept56 t) (t+64 + bump (16*k)) (64/8) :=
    ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
  have len : Inside (Kept56 t) (t+64 + bump (16*k) + 8) (64/8) :=
    ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
  obtain ⟨prev,earlier,gap⟩ := log.log
  let done : Resume.Post := fun _ g =>
    (Trail w e c g ∧ RoundEnd Q w e i o t a copy k g) ∧ Direct.SysTransition.kernelCode g.cpu.CS
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := done)
    (enter (sig := sig) (j := j) he env small deep ready seg r kc)
    fun {j' d} hit => by
      obtain ⟨⟨tr,inn,same⟩,code,base,arg,frame⟩ := hit
      obtain ⟨n,p⟩ := scalarBack (sig := sig) (j := j') supply he env chosen tr.1 tr.2.1 inn same code
      obtain ⟨m',path⟩ := RunGuardCold.Cost.bindVariable (S := done) p fun {j'' f} finished => by
        obtain ⟨⟨tr',bk⟩,kc',count,report⟩ := finished
        have element : Element Q w e i o t a copy k prev d f :=
          ⟨lt,gap.trans frame,inn.src,same,base.trans (log.kept.load ptr),
            arg.trans (log.kept.load len),report⟩
        obtain ⟨n',postPlan⟩ := post (sig := sig) (j := j'') he env small tr'.1 tr'.2.1 r bk
          log.table log.kept log.bound earlier element arg count kc'
        exact ⟨n',postPlan.weaken fun h =>
          ⟨⟨TrapResult.then (TrapResult.then tr tr') h.1.1,h.1.2⟩,h.2⟩⟩
      exact ⟨n+m',path⟩
  exact ⟨5+m,plan⟩

theorem loop (supply : SupplyAt Q t) (he : EnvValid c6iMetalLayout e)
    (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) (chosen : Chosen i fd o (view a)) :
    ∀ (m k : Nat) (acc : Addr) (c : PlatformState) (j : Nat),
      (view a).regs[1].toNat - k = m → HighCert.Ready w e c → Trap.Segments c →
      WRound w i t 0x200cae (view a) k acc (view c) →
      Progress Q w e i o t a copy k acc (view c) → Direct.SysTransition.kernelCode c.cpu.CS →
      ∃ n, Resume.PlanCost e sig Prior n j c (fun _ g =>
        (Trail w e c g ∧ End Q w e i o t a g) ∧ Direct.SysTransition.kernelCode g.cpu.CS) := by
  intro m
  induction m with
  | zero =>
    intro k acc c j hm _ _ r _ _
    have := r.lt
    omega
  | succ m ih =>
    intro k acc c j hm ready seg r log kc
    obtain ⟨n,p⟩ := iteration (sig := sig) (j := j) supply he env small deep chosen ready seg r log kc
    obtain ⟨m',path⟩ := RunGuardCold.Cost.bindVariable
      (S := fun _ g => (Trail w e c g ∧ End Q w e i o t a g) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) p fun {j' g} h => by
        obtain ⟨⟨tr,out⟩,kg⟩ := h
        rcases out with ⟨acc',r',log'⟩ | ex
        · obtain ⟨n',p'⟩ := ih (k+1) acc' g j' (by omega) tr.1 tr.2.1 r' log' kg
          exact ⟨n',p'.weaken fun z => ⟨⟨TrapResult.then tr z.1.1,z.1.2⟩,z.2⟩⟩
        · exact ⟨0,.here ⟨⟨tr,ex⟩,kg⟩⟩
    exact ⟨n+m',path⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
