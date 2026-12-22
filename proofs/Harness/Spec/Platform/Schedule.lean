import Harness.Spec.Platform.Retire

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

variable [deployment : Harness.Spec.Deployment]

def before (r : KernelRun) (n : Nat) := steppedWith r.env r.signals r.initial n

def observations (r : KernelRun) (n : Nat) := (List.range n).map r.obs

def serial (r : KernelRun) (n : Nat) := (List.range n).flatMap fun k => (r.obs k).uartWrites

structure Report where
  hv : Bool
  online : Bool
  commands : Fin 12

def Report.data (x : Report) (mac : PacketFilter.MacAddr) :=
  bootReport deployment.destination mac x.hv x.online x.commands.val

def Report.Fits (x : Report) (r : KernelRun) (n : Nat) :=
  serial r n <+: x.data r.world.deviceMac

variable {r : KernelRun} {k n : Nat} {s : Bus} {x : Report}

theorem serial_next (r : KernelRun) (n : Nat) :
    serial r (n + 1) = serial r n ++ (r.obs n).uartWrites := by
  simp [serial, List.range_succ]

theorem reporting (kernel : Kernel) (r : KernelRun) (n : Nat) (covered : r.Covered n) :
    ∃ x : Report, x.Fits r n := by
  by_cases silent : serial r n = []
  · exact ⟨⟨false, false, 0⟩, by unfold Report.Fits; rw [silent]; exact List.nil_prefix⟩
  obtain ⟨_, _, hv, online, count, _, _, _, bound, _, _, pre⟩ :=
    (kernel.egress.bootConsole.2 _ _ _ r.boot r.signals n covered).2.1 silent
  exact ⟨⟨hv, online, ⟨count, by omega⟩⟩, pre⟩

theorem Report.Fits.less (h : x.Fits r n) (le : k ≤ n) : x.Fits r k := by
  apply List.IsPrefix.trans _ h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [serial, serial, List.range_add, List.flatMap_append]
  exact List.prefix_append _ _

theorem Report.Fits.next (h : x.Fits r (n + 1)) :
    ((x.data r.world.deviceMac).drop (serial r n).length).take (r.obs n).uartWrites.length =
      (r.obs n).uartWrites := by
  obtain ⟨rest, write⟩ := h
  rw [← write, serial_next, List.append_assoc, List.drop_left, List.take_left]

theorem scheduled (kernel : Kernel) (r : KernelRun) (n : Nat) (covered : r.Covered (n + 1)) :
    Platform.step r.env (before r n) = .next (r.state (n + 1)) (r.obs n) :=
  r.next n (next_of_coverage
    (kernel.confinement.confinement.safety.1.boundary r.boot r.signals) n covered)

theorem before_eq (r : KernelRun) (n : Nat) :
    before r n = raiseSignal (r.signals n) (r.state n) := rfl

omit [Harness.Spec.Deployment] in
private theorem cfg_step_preserve (e : PlatformEnv) (st : PlatformState) :
    (match Platform.step e st with
      | .next t _ | .failed _ t | .halted t => t.nic.cfg) = st.nic.cfg := by
  letI := mkStepBindings e.staticBindings st.tsc
  cases h : cpuStep e st with
  | mk res log =>
    unfold Platform.step
    rw [h]
    cases res with
    | none => rfl
    | some res =>
      cases res with
      | next _ | failed _ _ => rfl
      | ended ok _ => cases ok <;> rfl

theorem nicCfg_invariant (r : KernelRun) (n : Nat) :
    (r.state n).nic.cfg = r.initial.nic.cfg := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have raised : (before r n).nic.cfg = (r.state n).nic.cfg := by
      rw [before_eq]
      rcases r.signals n with _ | (_ | v) <;> rfl
    refine Eq.trans ?_ (raised.trans ih)
    change (runWith r.env r.signals r.initial (n + 1)).1.nic.cfg = _
    rw [runWith_succ]
    have same := cfg_step_preserve r.env (before r n)
    change (match Platform.step r.env (before r n) with
      | .next b' o' => (b', (runWith r.env r.signals r.initial n).2 ++ [o'])
      | .halted b' | .failed _ b' => (b', (runWith r.env r.signals r.initial n).2)).1.nic.cfg = _
    cases h : Platform.step r.env (before r n) <;> rw [h] at same <;> exact same

omit [Harness.Spec.Deployment] in
private theorem bootStateWithRam_nic_cfg {art : KernelArtifact} {w : InitialWorld}
    {env : PlatformEnv} {r0 : Ram} {b : PlatformState}
    (hb : bootStateWithRam art w env r0 = some b) :
    b.nic.cfg.dma = w.layout.nicDma ∧ b.nic.cfg.mmioBase = w.nicMmioBase := by
  unfold bootStateWithRam bootNic at hb
  cases hc : enaConfigAt w.deviceMac w.nicMmioBase w.layout.nicDma with
  | none => rw [hc] at hb; cases hb
  | some cfg =>
    rw [hc] at hb
    dsimp only [Option.map] at hb
    cases hl : Kernel.Spec.Elf.loadElf64 art.kernelBytes w.layout.kernelCode
        (Ena.initializeBar0 cfg (zeroPhysRange Uart.page r0)).ram with
    | none => rw [hl] at hb; cases hb
    | some pair =>
      rw [hl] at hb
      cases hb
      unfold enaConfigAt at hc
      split at hc
      · cases hc
        exact ⟨rfl, rfl⟩
      · cases hc

theorem nicCfg_before_writable (r : KernelRun) (n : Nat) (a : BitVec 64) :
    (before r n).nic.cfg.writable a ↔ NicMemory large r.world a := by
  have hraised : (before r n).nic.cfg = r.initial.nic.cfg := by
    have hr : (before r n).nic.cfg = (r.state n).nic.cfg := by
      rw [before_eq]
      rcases r.signals n with _ | (_ | v) <;> rfl
    exact hr.trans (nicCfg_invariant r n)
  have hb := r.boot.2.2
  unfold bootState at hb
  obtain ⟨hdma, hmmio⟩ := bootStateWithRam_nic_cfg hb
  rw [hraised]
  simp only [Ena.Config.writable, Ena.Config.bar0Range, NicMemory, hdma, hmmio, r.boot.1.2.1]

theorem readsConfined (kernel : Kernel) (r : KernelRun) (n : Nat) (covered : r.Covered (n + 1)) :
    ReadsConfined r.env (before r n) := by
  intro m other hm agree
  have hagree : AgreeOn (NicMemory large r.world) other m :=
    fun a ha => agree a ((nicCfg_before_writable r n a).mpr ha)
  exact kernel.confinement.device.reads _ _ _ _ r.boot n m other covered hm hagree

theorem Attached.raised (prior : Attached (r.state n) s) : Attached (before r n) s := by
  rw [before_eq]
  cases r.signals n with
  | none => exact prior
  | some signal =>
    cases signal <;> exact ⟨prior.nic, prior.index, prior.cursor, prior.ram⟩

def Issues (r : KernelRun) (n : Nat) (s : Bus) (xs : Stores) : Prop :=
  ∀ m, memory r.env (before r n) = some m →
    Nic.Agree s.cfg (applyStores s.ram xs) m

end JobChannel.HTTPS.Agent.Device
