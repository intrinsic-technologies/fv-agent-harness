import Kernel.Proofs.FamilyVectorIOPlanTop
import Kernel.Proofs.SysTransitionReadPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k j : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem retryFrame {sp : Addr} (st : sp = 0x123fec8 ∨ sp = 0x123fea8) :
    0x1220060 ≤ (sp-376).toNat ∧ (sp-376).toNat + 384 ≤ 0x123fff8 ∧ (sp-376).toNat + 376 = sp.toNat := by
  rcases st with rfl | rfl <;> decide

theorem ParkHandler.readvEntry
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : SysTransition.procWord (Schedule.roundSlot first n) x.cpu.external 14 = 2) :
    HighCert.Ready w e a ∧ Caller (Schedule.retrySp idle - 376) 0x20858a (view a) ∧
      Env (Schedule.roundSlot first n) (Schedule.retrySp idle - 376) (view a) ∧
      Direct.FsRun.RuntimeTables w a.cpu.external ∧ Direct.HighCopy.PoolBacked a.cpu.external := by
  have r := h.facts.resources
  have st := SysTransition.retrySp_cases idle
  have bnd := retryFrame st
  have pc : (view a).pc = 0x2028c0 := by
    have p := h.atHandler.pc
    rw [show SysTransition.procWord (Schedule.roundSlot first n) (view x).ram 14 = 2 from nr] at p
    exact p
  have back : Schedule.retrySp idle - 376 + 376 = Schedule.retrySp idle := BitVec.sub_add_cancel _ _
  refine ⟨HighCert.Ready.ofImage h.facts.ready h.facts.image r.dma,
    ⟨pc,by rw [back]; exact h.atHandler.spAt,
      ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩,
      by rw [back]; exact h.atHandler.ret,by decide⟩,
    ⟨bnd.1,bnd.2.1,h.atHandler.proc,
      ⟨r.io.data,h.facts.image.slots _,r.io.slots _,h.facts.ready.present⟩⟩,
    r.tables,r.io.pool⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem untouchedLow {sp a : Addr} {len : Nat} (base : Inside Inputs a len)
    (hi : a.toNat + len ≤ 0x211d60) (st : sp = 0x123fec8 ∨ sp = 0x123fea8) :
    Inside (Untouched (sp-376)) a len := by
  have bnd := retryFrame st
  refine ⟨base.1,base.2.1,fun p l h => ⟨base.2.2 p l h,.inl (by omega),by omega,
    fun win => by unfold Window at win; omega,.inl (by omega)⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem readvReturning {sp : Addr} {x y : View} (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (out : ReadvDone (sp-376) 0x20858a x y) : SysTransition.Returning sp (Untouched (sp-376)) x y := by
  have bnd := retryFrame st
  refine ⟨out.pc,?_,?_,out.untouched.mono fun q hq => ?_,out.untouched,
    untouchedLow (currentSlot.mono fun _ hp => hp.input) (by decide) st,
    fun u => untouchedLow (SysTransition.rootAddr.input u) (SysTransition.rootAddr.bounds u).2 st⟩
  · rw [out.sp]
    rcases st with rfl | rfl <;> decide
  · intro j hj m
    simp at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact out.bx
    · exact out.bp
    · exact out.r12
    · exact out.r13
    · exact out.r14
    · exact out.r15
  · unfold SysTransition.RetryStack at hq
    refine ⟨SysTransition.RetryStack.input st hq,.inr (by omega),by omega,
      fun win => by unfold Window at win; omega,.inr (by omega)⟩

theorem readvRetryReturn {sp : Addr} {c : PlatformState} (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (back : UserRun.TrapBacked a.cpu.external)
    (res : HighCert.TrapResult (fun _ => False) w e a (ReadvDone (sp-376) 0x20858a (view a)) c) :
    FaultDispatch.RetryReturn w e sp a c :=
  SysTransition.retryReturnOfResult st back (fun _ hp => hp.1) res
    fun _ out => readvReturning st out

end Kernel.Proofs.Direct.SlotModel.VectorIO
