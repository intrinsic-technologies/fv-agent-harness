import Kernel.Proofs.TrapLandingDelivery

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {i : Fin 16}

theorem visible_off_service {p : Addr} (hp : RunNmi.Visible i p) :
    ¬ (c6iMetalLayout.slotRange 0).contains p :=
  fun hit => UserState.Protected.off_write (UserFault.visible_protected hp) 0 (.inl hit)

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem debugReady_perturb [inst : Bindings] {s : BusCpu} (h : UserFault.KernelReady inst i s)
    (st : UInt8) (m : Ram) (es : List (String × String)) (f : Frame (RunNmi.Visible i) s.external.ram m)
    (support : UserInstr.StackSupport s.external.ram m) :
    UserFault.KernelReady inst i (UserInstr.perturb s st m es) := by
  have a := h.access.other h.root {s.external with ram := m,status := st} f
  have table : Frame (DescriptorTables c6iMetalLayout).contains s.external.ram m :=
    f.mono (fun _ hp => .inr (.inr hp))
  have d := h.dispatch
  exact ⟨a.same rfl rfl,h.root,⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,
    h.tables.installed.descriptor_frame table⟩,h.more.frame table,
    fun p hp => support p hp (h.back p hp),⟨d.event,d.sti,d.masked,d.active,d.aet,d.cr4⟩,
    h.vmx,h.priv,h.cs,h.ss,h.mov,h.single,h.task,h.bus⟩

theorem debugDeliveryProtected (hb : Booted pin w e b) (actual : traceWith e sig b k = x)
    (db : UserRun.SysDebug i x) (entry : UserRun.DebugEntry w e sig k i x)
    (pre : Service.Precise w x) : Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) x) := by
  let a := raiseSignal (sig k) x
  have he : EnvValid c6iMetalLayout e := hb.2.1
  have ready := (db.raise (sig k)).ready he
  have step : BusStep e a (UserFault.kernelDebugExit (input e a)) :=
    (UserFault.kernel_synchronous ready).2
  refine ⟨?_,?_,?_⟩
  · intro p v mem hit
    rw [step.stores,UserFault.kernel_external,((UserFault.kernelFrame (input e a)).logs _).1] at mem
    have tf : TrapFrameBytes c6iMetalLayout p := by
      have mem' : (p,v) ∈ (UserFault.kernelFrame (input e a)).journal := by
        simp only [List.mem_append,List.mem_reverse] at mem
        rcases mem with h | h
        · exact h
        · first | exact absurd h List.not_mem_nil | cases h | simp [input] at h
      exact (UserFault.kernelFrame (input e a)).dest mem'
    have := UserState.slot_high (s := 0) hit
    change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at tf
    omega
  · intro c o st
    have pas := SlotModel.TrapLanding.Debug.delivery entry db pre
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (st.symm.trans entry.retirement.step.retire)
    rw [(raised_fields (sig k) x).2.2.2.2.1]
    exact fun p hp => pas.slot p hp
  · intro m back eq
    let s := input e a
    have f : Frame (RunNmi.Visible i) s.external.ram m :=
      fun p hp => eq p (visible_off_service hp)
    have support : UserInstr.StackSupport s.external.ram m := fun p _ hs => (back p).mpr hs
    letI : Bindings := bindAt e a
    have alt := debugReady_perturb ready (e.uartStatus a.stepNum) m [] f support
    have replay := UserFault.kernel_replay s (e.uartStatus a.stepNum) m []
    rw [UserInstr.perturb_nil] at alt replay
    have alt' : UserFault.KernelReady (bindAt e (RunSecurity.replaceRam a m)) i
        (input e (RunSecurity.replaceRam a m)) := alt
    have altStep := (UserFault.kernel_synchronous alt').2
    have agree : RunSecurity.BusAgree (c6iMetalLayout.slotRange 0).contains
        (UserFault.kernelDebugExit s) (UserFault.kernelDebugExit (input e (RunSecurity.replaceRam a m))) := by
      refine ⟨?_,replay.uart,fun p hp => replay.bytes p (eq p hp).symm⟩
      have cpu := replay.cpu
      rw [replay.trace,List.append_nil] at cpu
      exact cpu
    have loc : RunSecurity.LocalService w e (raiseSignal (sig k) x)
        (UserFault.kernelDebugExit s).external.ram := by
      rw [← actual]
      exact DmaRun.locality_at hb sig k _
    obtain ⟨obs,same⟩ := RunSecurity.complete_local (RunSecurity.replacement eq) agree
      (fun _ hp nic => RunSecurity.nic_outside_slot hb.1 nic 0 hp) loc
    refine ⟨?_,_,_,step.ram,altStep.ram,agree.ram⟩
    change StepResultAgreesOutside (c6iMetalLayout.slotRange 0).contains (Kernel.Proofs.Checked.Platform.step e a)
      (Kernel.Proofs.Checked.Platform.step e (RunSecurity.replaceRam a m))
    rw [step.retire,altStep.retire]
    exact ⟨obs,same⟩

end Kernel.Proofs.Direct.NetRun
