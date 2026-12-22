import Kernel.Proofs.ProcessRingsTicks
import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ThreeGuarantees

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ProcessRings
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Guarantees.Definitions

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {d : Destination} {k n t : Nat} {p : Rings.Pipe}

def RowByte (q : Kernel.Proofs.Direct.Addr) : Prop := 0x212960 ≤ q.toNat ∧ q.toNat < 0x216a20

theorem add_nat (a : Kernel.Proofs.Direct.Addr) (c : Nat) (h : a.toNat + c < 2^64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2^64),
    Nat.mod_eq_of_lt h]

theorem base_nat (p : Rings.Pipe) : (Rings.base p).toNat = 0x212960 + p.val * 4120 := by
  have := p.isLt
  show (BitVec.ofNat 64 (0x212960 + p.val * 4120)).toNat = _
  exact addr_nat (by omega)

theorem row_add {a : Kernel.Proofs.Direct.Addr} (c : Nat) (lo : 0x212960 ≤ a.toNat + c)
    (hi : a.toNat + c < 0x216a20) : RowByte (a + BitVec.ofNat 64 c) := by
  unfold RowByte
  rw [add_nat a c (by omega)]
  exact ⟨lo,hi⟩

theorem word_frame {m m' : Ram} (fr : Kernel.Proofs.Direct.Frame RowByte m m') (p : Rings.Pipe)
    (j : Nat) (hj : 4 ≤ j) (hj' : j ≤ 20) :
    ramReadU32 m' (Rings.base p + BitVec.ofNat 64 j) = ramReadU32 m (Rings.base p + BitVec.ofNat 64 j) := by
  have hb := base_nat p
  have := p.isLt
  have ha := add_nat (Rings.base p) j (by omega)
  exact readU32_frame fr (row_add (a := Rings.base p) j (by omega) (by omega))
    (row_add 1 (by omega) (by omega)) (row_add 2 (by omega) (by omega))
    (row_add 3 (by omega) (by omega))

theorem quiet_of_frame {s : TraceStates}
    (fr : Kernel.Proofs.Direct.Frame RowByte (s t).cpu.external (s (t+1)).cpu.external) :
    Quiet s t p := by
  have hb := base_nat p
  have := p.isLt
  refine ⟨?_,?_,?_⟩
  · unfold Rings.count
    rw [show Rings.base p + 16 = Rings.base p + BitVec.ofNat 64 16 from rfl,
      word_frame fr p 16 (by decide) (by decide)]
  · unfold head
    rw [show Rings.base p + 12 = Rings.base p + BitVec.ofNat 64 12 from rfl,
      word_frame fr p 12 (by decide) (by decide)]
  · intro i hi
    unfold Rings.cell
    have hc : i < 4096 := hi
    exact readByte_frame fr (row_add (a := Rings.base p) (24 + i) (by omega) (by omega))

theorem row_not_slot {q : Kernel.Proofs.Direct.Addr} (h : RowByte q) (i : Fin 16) :
    ¬ (c6iMetalLayout.slotRange i).contains q := by
  have high : ∀ j : Fin 16, 0x1a00000 ≤ (c6iMetalLayout.slotRange j).base.toNat := by
    unfold LayoutConfig.slotRange c6iMetalLayout
    decide
  intro slot
  have lo := Nat.le_trans (high i) slot.1
  unfold RowByte at h
  omega

theorem row_not_trap {q : Kernel.Proofs.Direct.Addr} (h : RowByte q) :
    ¬ TrapFrameBytes c6iMetalLayout q := by
  intro tf
  change (0x123ffd0 ≤ q.toNat ∧ q.toNat < 0x1240000) ∨
    (0x121ffd0 ≤ q.toNat ∧ q.toNat < 0x1220000) at tf
  unfold RowByte at h
  omega

theorem row_not_nmi {q : Kernel.Proofs.Direct.Addr} (h : RowByte q) :
    ¬ NmiFrameBytes awsInterruptProfile q := by
  intro hit
  change 0x1208fd8 ≤ q.toNat ∧ q.toNat < 0x1209000 at hit
  unfold RowByte at h
  omega

theorem row_not_nic (hw : valid w) {q : Kernel.Proofs.Direct.Addr} (h : RowByte q) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q := by
  unfold RowByte at h
  rintro (dma | bar)
  · change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000 at dma
    omega
  · rw [nic_addr hw] at bar
    change 0xa8000000 ≤ q.toNat ∧ _ at bar
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem user_ticks (conf : ConfinementGuarantee pin d) (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b (k+t+1)) (user : (traceWith e sig b (k+t)).cpu.CPL = 3) :
    Ticks (traceWith e sig b) k t := by
  have obl := (conf.transport sig).2 w e b boot |>.2.2 (k+t) (cov.mono (Nat.le_succ _))
  obtain ⟨i,active,_⟩ := (obl.2.2.2.2.2.1 user).1
  have step := conf.confinement.ring3Step w e sig b boot (k+t) i cov user active
  have fr : Kernel.Proofs.Direct.Frame RowByte (traceWith e sig b (k+t)).cpu.external
      (traceWith e sig b (k+t+1)).cpu.external := by
    intro q hq
    rcases step.2.2.2 with ⟨_,same⟩ | ⟨_,_,same⟩
    · exact same q (row_not_slot hq i) (row_not_nic boot.1 hq)
    · exact same q (row_not_slot hq i) (row_not_trap hq) (fun h => row_not_nmi hq h.2.2)
        (row_not_nic boot.1 hq)
  have quiet : ∀ p, Quiet (traceWith e sig b) (k+t) p := fun _ => quiet_of_frame fr
  refine ⟨fun p _ => .quiet (fun site => ?_) (quiet p),fun p q hp _ => ?_⟩
  · have bad := site.1.symm.trans user
    exact absurd bad (by decide)
  · exact (hp.2 (quiet p).cnt.symm).elim

theorem start_words (conf : ConfinementGuarantee pin d) (boot : Booted pin w e b)
    (first : Kernel.Spec.Guarantees.FirstUser (traceWith e sig b) k) (cov : CoveredPrefix e sig b k) (p : Rings.Pipe) :
    Rings.count (traceWith e sig b) k p = 0 ∧ head (traceWith e sig b) k p = 0 := by
  have obl := (conf.transport sig).2 w e b boot |>.2.2 k cov
  have top := (obl.1 first).2.2.2.2.1 p
  have eq : Rings.base p = Transport.pipeAddr KernelLinkMap.pinned p.val := by
    unfold Rings.base Transport.pipeAddr
    rw [Nat.mul_comm]
  refine ⟨?_,?_⟩
  · unfold Rings.count
    rw [eq, top.2.2.2.2]
    rfl
  · unfold head
    rw [eq, top.2.2.2.1]
    rfl

end Kernel.Proofs.Direct.ProcessRings
