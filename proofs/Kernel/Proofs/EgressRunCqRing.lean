import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {d z : Ena.Device} {m n : Ram} {p q i : Nat}

abbrev CqBytes := Window 0x1603000 2048

def cqEntry (q : Nat) := 0x1603000 + 8 * (q % 256)

def cqPtr (q : Nat) := bump (cqEntry q)

def cqByte (q i : Nat) : UInt8 := if i = 3 then (q / 256 % 2).toUInt8 else 0

def CqRing (d : Ena.Device) (m : Ram) : Prop :=
  ∀ q, d.ctrl.txCompleted ≤ q → q < d.ctrl.txCompleted + 256 →
    ∀ i < 8, peek m (cqPtr q + bump i) = some (cqByte q i)

theorem cq_inside (q : Nat) (hi : i < 8) : CqBytes (cqPtr q + bump i) := by
  unfold cqPtr cqEntry
  rw [bump_add]
  unfold CqBytes Window bump
  rw [addr_nat (by omega)]
  omega

theorem cq_wrap (q : Nat) : cqPtr (q+256) = cqPtr q := by
  unfold cqPtr cqEntry
  rw [show (q+256)%256 = q%256 by omega]

theorem CqRing.init (clear : ∀ a, CqBytes a → peek m a = some 0)
    (zero : d.ctrl.txCompleted = 0) : CqRing d m := by
  intro q _ bound i small
  rw [clear _ (cq_inside q small)]
  unfold cqByte
  rw [show q / 256 % 2 = 0 by omega]
  split <;> rfl

theorem CqRing.frame (h : CqRing d m) (fr : Frame CqBytes m n) : CqRing d n :=
  fun q lo hi i lt => (fr _ (cq_inside q lt)).trans (h q lo hi i lt)

theorem CqRing.same (h : CqRing d m) (eq : z.ctrl.txCompleted = d.ctrl.txCompleted) :
    CqRing z m := by
  unfold CqRing
  rw [eq]
  exact h

private theorem sample (h : CqRing d m) (lo : d.ctrl.txCompleted ≤ q)
    (hi : q < d.ctrl.txCompleted + 256) :
    memLoad m (cqPtr q + 3) 8 = BitVec.ofNat 8 (q / 256 % 2) := by
  refine BusMemory.ValueAt.ram ?_ rfl
  intro j hj
  have hj' : j = 0 := by omega
  subst j
  rw [show cqPtr q + 3 + BitVec.ofNat 64 0 = cqPtr q + bump 3 from BitVec.add_zero _,
    h q lo hi 3 (by decide)]
  unfold cqByte
  rw [ite_eq_left rfl]
  rcases show q / 256 % 2 = 0 ∨ q / 256 % 2 = 1 by omega with eq | eq <;> rw [eq] <;> rfl

theorem CqRing.poll (h : CqRing d m) (lo : p ≤ d.ctrl.txCompleted)
    (hi : d.ctrl.txCompleted ≤ p+1) :
    memLoad m (cqPtr p + 3) 8 &&& 1 ≠ BitVec.ofNat 8 (p / 256 % 2) ↔
      d.ctrl.txCompleted = p+1 := by
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · refine iff_of_false ?_ (by omega)
    rw [sample (q := p) h (by omega) (by omega)]
    rcases show p / 256 % 2 = 0 ∨ p / 256 % 2 = 1 by omega with a | a <;> rw [a] <;> decide
  · have read := sample (q := p+256) h (by omega) (by omega)
    rw [cq_wrap] at read
    refine iff_of_true ?_ (by omega)
    rw [read]
    rcases show p / 256 % 2 = 0 ∨ p / 256 % 2 = 1 by omega with a | a
    · rw [a,show (p+256) / 256 % 2 = 1 by omega]
      decide
    · rw [a,show (p+256) / 256 % 2 = 0 by omega]
      decide

private theorem emptyField (h : CqRing d m) (done : d.ctrl.txCompleted = p+1)
    (j len : Nat) (align : len % 8 = 0) (limit : j + len / 8 ≤ 8)
    (miss : j + len / 8 ≤ 3 ∨ 3 < j) :
    memLoad m (cqPtr p + bump j) len = 0 := by
  refine BusMemory.ValueAt.ram ?_ align
  intro t ht
  have cell := h (p+256) (by omega) (by omega) (j+t) (by omega)
  rw [cq_wrap,cqByte,ite_eq_right (by omega)] at cell
  change peek m (cqPtr p + bump j + bump t) = _
  rw [BitVec.add_assoc,bump_add,cell]
  simp [storedByte]

theorem CqRing.fields (h : CqRing d m) (done : d.ctrl.txCompleted = p+1) :
    memLoad m (cqPtr p) 16 = 0 ∧ memLoad m (cqPtr p+2) 8 = 0 ∧
      memLoad m (cqPtr p+4) 16 = 0 := by
  have req := emptyField h done 0 16 rfl (by decide) (by decide)
  rw [show cqPtr p + bump 0 = cqPtr p from BitVec.add_zero _] at req
  exact ⟨req,emptyField h done 2 8 rfl (by decide) (by decide),
    emptyField h done 4 16 rfl (by decide) (by decide)⟩

end Kernel.Proofs.Direct.EgressRun
