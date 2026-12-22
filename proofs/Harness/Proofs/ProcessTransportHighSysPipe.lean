import Harness.Proofs.ProcessTransportHighSysSpec
import Harness.Proofs.ProcessTransportCursorDispatch
import Kernel.Proofs.ProcessDescriptorsPhysical

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct (pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessDescriptors (Rebinds bootIndex)
open _root_.Harness.Spec.Runtime (large)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k start j l t : Nat} {s : Slot.CPU} {p : Code.Port}

theorem History.retained (h : History r k j) (fd : Nat)
    (u : Nat) (lo : k ≤ u) (hi : u < j)
    (call : Call Kernel.Proofs.Direct.pin r.state 0 u) : ¬ Rebinds (r.state u) fd := by
  rw [pin_eq_pinned] at call
  have ok := h u lo hi call
  simp only [ProcessView.nr,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with eq|eq|eq|eq|eq|eq|eq <;> rw [Rebinds,eq] <;> exact id

theorem Retries.history (retry : Retries r start j s) (h : History r k start) :
    History r k j := by
  intro i lo hi call
  rcases Nat.lt_or_ge i start with lt|le
  · exact h i lo lt call
  · exact ((retry.prior i le hi ⟨call.1,call.2.1⟩).2 call).elim

theorem Retries.issueTime (retry : Retries r start j s) (gap : Away r.state 0 j l)
    {u : Nat} (lo : start ≤ u) (hi : u < l) (call : Call large r.state 0 u) : u = j := by
  have user : User r.state u 0 := ⟨call.1,call.2.1⟩
  rcases Nat.lt_trichotomy u j with lt|eq|lt
  · exact ((retry.prior u lo lt user).2 call).elim
  · exact eq
  · exact (gap u lt hi user).elim

theorem Request.numberAt (req : Request p s) (before : Boundary r j s) :
    nr r.state j = p.fd.toNat := by
  have ax : gpr s 0 = (r.state j).cpu.GPR[0] := before.agree.regs.gpr ⟨0,by decide⟩
  rw [ProcessView.nr,← ax,req.number]

theorem Request.continueHistory (req : Request p s) (before : Boundary r j s)
    (hist : History r k j) (ret : Resumed r j l) : History r k l := by
  intro i lo hi call
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · exact hist i lo lt call
  · rw [req.numberAt before]
    cases p <;> decide
  · exact (ret.next.away i lt hi ⟨call.1,call.2.1⟩).elim

def isWrite (p : Code.Port) := decide (p.fd = 1)

def channel (p : Code.Port) : Rings.Pipe := if isWrite p then 1 else 0

theorem Request.endpoint (req : Request p s) (hor : Horizon r k t)
    (first : FirstUser r.state k) (hi : j ≤ t) (hist : History r k j)
    (before : Boundary r j s) (call : Call large r.state 0 j) :
    ProcessView.Endpoint r.state 0 j (channel p) (isWrite p) := by
  let fd : Fin 32 := if isWrite p then 1 else 0
  have di : gpr s 7 = (r.state j).cpu.GPR[7] := before.agree.regs.gpr ⟨7,by decide⟩
  have sel : fd.val = (r.state j).cpu.GPR[7].toNat := by
    rw [← di,req.descriptor]
    dsimp only [fd]
    cases p <;> decide
  have idx : Kernel.Spec.Guarantees.Transport.endpoint 0 fd.val =
      bootIndex (channel p) (isWrite p) + 1 := by
    dsimp only [fd]
    cases p <;> decide
  have pinCall : Call Kernel.Proofs.Direct.pin r.state 0 j := by
    rw [pin_eq_pinned]
    exact call
  exact Kernel.Proofs.Direct.ProcessDescriptors.endpoint (i := 0) (fd := fd)
    (p := channel p) (write := isWrite p) (bootPin r) first (hor.cov.mono hi)
    pinCall sel idx (hist.retained fd.val)

def deposit (s : Slot.CPU) (bs : Bytes) : Bytes := if gpr s 0 = 0 then bs else []

structure Receipt (r : KernelRun) (j l : Nat) (s : Slot.CPU) (bs : Bytes) : Prop where
  length : bs.length ≤ (gpr s 2).toNat
  size : bs.length = copied s (r.state l).cpu.GPR[0]
  frame : ProcessView.Frame 0 (r.state j) (r.state l)
    (Buffer (r.state j) 0 (gpr s 6).toNat (deposit s bs).length)
  read : BytesAt (r.state l) 0 (gpr s 6).toNat (deposit s bs)
  sent : gpr s 0 = 1 → BytesAt (r.state j) 0 (gpr s 6).toNat bs

private theorem noBytes {v : BitVec 64} (err : v = 0 ∨ v = 0xfffffffffffffff2 ∨
    v = 0xffffffffffffffe0) : 0 = copied s v := by
  have neg : ¬ 0 < v.toInt := by rcases err with rfl|rfl|rfl <;> decide
  have stop : ¬ (0 < v.toInt ∧ v.toInt.toNat ≤ (gpr s 2).toNat) := fun h => neg h.1
  rw [copied,ite_eq_right stop]

private theorem counted {v : BitVec 64} {n : Nat} (eq : v.toNat = n)
    (small : n ≤ 4096) (le : n ≤ (gpr s 2).toNat) : n = copied s v := by
  have signed : v.toInt = ↑n := by
    rw [BitVec.toInt_eq_toNat_cond,eq,ite_eq_left (by omega)]
  rw [copied,signed]
  split <;> omega

def Recorded (who : Attribution) (r : KernelRun) (k j l : Nat) (p : Code.Port)
    (bs : Bytes) : Prop :=
  (bs = [] ∧ ∀ u < l, ∀ xs, Commit r.state k u (channel p) (isWrite p) xs → who u ≠ (0,j)) ∨
    ∃ u, j < u ∧ u < l ∧ Commit r.state k u (channel p) (isWrite p) bs ∧ who u = (0,j)

theorem receiptAt {who : Attribution} (req : Request p s) (before : Boundary r j s)
    (res : PipeResult who large r.state k 0 j l (channel p) (isWrite p)) :
    ∃ bs, Receipt r j l s bs ∧ Recorded who r k j l p bs := by
  have ptr : gpr s 6 = (r.state j).cpu.GPR[6] := before.agree.regs.gpr ⟨6,by decide⟩
  have cnt : gpr s 2 = (r.state j).cpu.GPR[2] := before.agree.regs.gpr ⟨2,by decide⟩
  rcases res with ⟨miss,keep,empty⟩ | ⟨u,hi,bs,commit,issue,issuer,copy,count,frame,data⟩
  · have err : (r.state l).cpu.GPR[0] = 0 ∨ (r.state l).cpu.GPR[0] = 0xfffffffffffffff2 ∨
        (r.state l).cpu.GPR[0] = 0xffffffffffffffe0 := by
      rcases miss with ⟨zero,_⟩|⟨fault,_⟩|⟨_,closed,_⟩
      · exact .inl zero
      · exact .inr (.inl fault)
      · exact .inr (.inr closed)
    refine ⟨[],⟨Nat.zero_le _,noBytes err,
      ⟨keep.tables,keep.mappings,fun z hz _ => keep.bytes z hz id⟩,?_,?_⟩,.inl ⟨rfl,empty⟩⟩
    · simp [deposit,BytesAt]
    · simp [BytesAt]
  · unfold Copied at copy
    dsimp only at copy
    rw [← ptr,← cnt] at copy
    rw [← ptr] at frame data
    have cap : bs.length ≤ min (gpr s 2).toNat 4096 := by
      split at copy
      · exact Nat.le_of_eq copy.1
      · exact Nat.le_trans (Nat.le_of_eq copy.1) (Nat.min_le_left ..)
    have le := Nat.le_trans cap (Nat.min_le_left ..)
    refine ⟨bs,⟨le,counted count (Nat.le_trans cap (Nat.min_le_right ..)) le,?_,?_,?_⟩,
      .inr ⟨u,issuer.order.2,hi,commit,issue⟩⟩
    · have len : (deposit s bs).length = (if isWrite p then 0 else bs.length) := by
        rw [deposit,req.number]
        cases p <;> rfl
      rw [len]
      exact frame
    · rw [deposit,req.number]
      by_cases h : p.fd = 0
      · have read : isWrite p = false := by rw [isWrite,h]; decide
        rw [ite_eq_left h]
        exact data read
      · rw [ite_eq_right h]
        simp [BytesAt]
    · intro write
      have wr : isWrite p = true := by rw [isWrite,← req.number,write]; decide
      rw [ite_eq_left wr] at copy
      exact copy.2

theorem Request.receipt (req : Request p s) (hor : Horizon r k t)
    (first : FirstUser r.state k) (view : ViewAt r k t)
    (lo : k ≤ j) (hi : l ≤ t) (hist : History r k j)
    (before : Boundary r j s) (entry : Entered r j t s) (ret : Resumed r j l) :
    ∃ bs, Receipt r j l s bs := by
  have ord := ret.next.order
  have ep := req.endpoint hor first (by omega) hist before entry.call
  have num : nr r.state j = scalar (isWrite p) := by
    rw [req.numberAt before]
    cases p <;> rfl
  obtain ⟨_,_,pipe⟩ := view.pipes
  have res := pipe 0 j l (channel p) (isWrite p) lo (by omega) entry.call ret.next num ep
  obtain ⟨bs,rc,_⟩ := receiptAt req before res
  exact ⟨bs,rc⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
