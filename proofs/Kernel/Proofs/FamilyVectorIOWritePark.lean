import Kernel.Proofs.FamilyVectorIOWriteTop
import Kernel.Proofs.FamilyVectorIOParkCase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k j : Nat}

theorem ParkHandler.writevEntry
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : SysTransition.procWord (Schedule.roundSlot first n) x.cpu.external 14 = 3) :
    HighCert.Ready w e a ∧ Caller (Schedule.retrySp idle - 376) 0x20858a (view a) ∧
      Env (Schedule.roundSlot first n) (Schedule.retrySp idle - 376) (view a) ∧
      0x1220070 ≤ (Schedule.retrySp idle - 376).toNat ∧
      Direct.FsRun.RuntimeTables w a.cpu.external ∧ DwordCompare.Write.Resources a.cpu.external := by
  have r := h.facts.resources
  have st := SysTransition.retrySp_cases idle
  have bnd := retryFrame st
  have deep : 0x1220070 ≤ (Schedule.retrySp idle - 376).toNat := by
    rcases st with h' | h' <;> rw [h'] <;> decide
  have pc : (view a).pc = 0x2029c0 := by
    have p := h.atHandler.pc
    rw [show SysTransition.procWord (Schedule.roundSlot first n) (view x).ram 14 = 3 from nr] at p
    exact p
  have back : Schedule.retrySp idle - 376 + 376 = Schedule.retrySp idle := BitVec.sub_add_cancel _ _
  refine ⟨HighCert.Ready.ofImage h.facts.ready h.facts.image r.dma,
    ⟨pc,by rw [back]; exact h.atHandler.spAt,
      ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩,
      by rw [back]; exact h.atHandler.ret,by decide⟩,
    ⟨bnd.1,bnd.2.1,h.atHandler.proc,
      ⟨r.io.data,h.facts.image.slots _,r.io.slots _,h.facts.ready.present⟩⟩,
    deep,r.tables,r.io⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem writevReturning {sp : Addr} {x y : View} (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (out : WritevDone w (sp-376) 0x20858a x y) :
    SysTransition.Returning sp SysTransition.WriteInputs x y := by
  have bnd := retryFrame st
  refine ⟨out.pc,?_,?_,out.high.mono fun q hq => ?_,out.kept,
    SysTransition.write_inside (currentSlot.mono fun _ hp => hp.input) (by decide),
    fun u => SysTransition.write_inside (SysTransition.rootAddr.input u)
      (SysTransition.rootAddr.bounds u).2⟩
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
    unfold HighStack
    omega

theorem writevRetryReturn {sp : Addr} {c : PlatformState} (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (back : UserRun.TrapBacked a.cpu.external)
    (res : HighCert.TrapResult (fun _ => False) w e a (WritevDone w (sp-376) 0x20858a (view a)) c) :
    FaultDispatch.RetryReturn w e sp a c :=
  SysTransition.retryReturnOfResult st back (fun _ hp => hp.1) res
    fun _ out => writevReturning st out

theorem writevKeptFrame {t : Addr} {c : PlatformState}
    (res : HighCert.TrapResult (fun _ => False) w e a (WritevDone w t ret (view a)) c) :
    Frame SysTransition.WriteInputs a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,y,out,rel,_⟩ := res
  exact out.kept.trans (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp.1)

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
