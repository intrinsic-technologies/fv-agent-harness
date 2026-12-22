import Harness.Proofs.ProcessCoreInterrupt
import Harness.Proofs.ProcessCorePath
import Harness.Proofs.ProcessSlotTransport

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Kernel.Spec.Platform Kernel.Spec.Layout
open JobChannel.Startup JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)
variable {s t : CPU} {x : PlatformState} {known : Nat → Bool}

theorem slot_address (v : Nat) : slotByte 2 v = Window.base Core.home v := by
  unfold slotByte Window.base RingThree.word
  rw [BitVec.ofNat_add]
  rfl

private theorem status_bit (i : Nat) : (0xcd5 : BitVec 64).getLsbD i = true ↔ i ∈ flagBits := by
  by_cases lt : i < 64
  · have eq : ∀ j : Fin 64, (0xcd5 : BitVec 64).getLsbD j.val = true ↔ j.val ∈ flagBits := by decide
    exact eq ⟨i,lt⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [flagBits]
    omega

private theorem flags_agree {a b : BitVec 64} :
    (∀ i, known i = true → (status a).getLsbD i = (status b).getLsbD i) ↔
    (∀ i, Tracked known i → b.getLsbD i = a.getLsbD i) := by
  simp only [status,BitVec.getLsbD_and]
  constructor
  · intro h i on
    simpa only [(status_bit i).mpr on.1,Bool.and_true] using (h i on.2).symm
  · intro h i on
    cases bit : (0xcd5 : BitVec 64).getLsbD i with
    | false => simp
    | true => rw [h i ⟨(status_bit i).mp bit,on⟩]

theorem Memory.window (m : Memory x s) :
    WindowMapped Slot2.pages 2 x.cpu.external ∧
    ∀ v, Window.IsMapped Slot2.pages v →
      PhysicalMemory.read s.external (BitVec.ofNat 64 v) =
        PhysicalMemory.read x.cpu.external (slotByte 2 v) := by
  have both (v : Nat) (hit : Window.IsMapped Slot2.pages v) := by
    have hi := hit.2.1
    have pos : (BitVec.ofNat 64 v).toNat = v := by
      have := Window.limits
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have f := m (BitVec.ofNat 64 v)
    rw [pos,← slot_address] at f
    exact f hit
  exact ⟨fun v hit => (both v hit).1,fun v hit => (both v hit).2⟩

theorem aligned_iff :
    Aligned known x s ↔ WindowMapped Slot2.pages 2 x.cpu.external ∧ Agree 2 known s x := by
  constructor
  · intro h
    obtain ⟨mapped,bytes⟩ := h.mem.window
    refine ⟨mapped,⟨h.ip.symm,fun g => (h.regs g.val g.isLt).symm,flags_agree.mp h.flags,
      ?_,h.mxcsr.symm⟩,bytes⟩
    intro g
    rw [BitVec.setWidth_eq_extractLsb' (by decide),BitVec.setWidth_eq_extractLsb' (by decide)]
    exact (h.xmm g).symm
  · rintro ⟨mapped,h⟩
    refine ⟨h.regs.rip.symm,fun i hi => (h.regs.gpr ⟨i,hi⟩).symm,
      flags_agree.mpr h.regs.flags,?_,?_,h.regs.mxcsr.symm⟩
    · intro v hit
      rw [←slot_address]
      refine ⟨mapped _ hit,?_⟩
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using h.bytes _ hit
    · intro g
      have eq := (h.regs.xmm g).symm
      rw [BitVec.setWidth_eq_extractLsb' (by decide),BitVec.setWidth_eq_extractLsb' (by decide)] at eq
      exact eq

theorem code_at {op : ToolsArgs.Instruction (Virtual.Slot Core.home Slot2.pages)}
    (h : Compiled.Executed op s t) : CodeAt s op.raw := by
  intro i hi
  rw [offsetBy,h.atPC]
  exact (h.code _ (mem_codeRange _ _ i hi)).2

end JobChannel.HTTPS.Agent.ProcessCore
