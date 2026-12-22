import Harness.Proofs.ProcessTransportWords
import Harness.Proofs.ProcessTransportOdd

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

omit [Bindings] in
theorem indexAdvance (i base disp : Word) :
    i + 2 + base + disp = i + base + disp + 2 := by
  rw [BitVec.add_assoc i 2 base,BitVec.add_comm (2 : Word) base,
    ← BitVec.add_assoc i base 2,BitVec.add_assoc (i+base) 2 disp,
    BitVec.add_comm (2 : Word) disp,BitVec.add_assoc (i+base) disp 2]

structure Suffix (s : X86.State σ) (x : Word) (bs : Bytes) : Prop where
  stored : Resident s.external x bs
  read : ∀ i n, i+n ≤ bs.length → 0 < n → n ≤ 2 → DataReadable s (bump x i) n

variable {x y : Word} {a b : UInt8} {tail bs : Bytes}

theorem Suffix.pair (h : Suffix s x (a :: b :: tail)) : DataReadable s x 2 := by
  have h' := h.read 0 2 (by simp) (by decide) (by decide)
  rw [bump_zero] at h'
  exact h'

theorem Suffix.next (h : Suffix s x (a :: b :: tail)) (mem : t.external = s.external)
    (addr : y = x + 2) : Suffix t y tail := by
  have jump : y = bump x [a,b].length := addr
  rw [jump]
  refine ⟨?_,?_⟩
  · rw [mem]
    exact Resident.tail (d := [a,b]) h.stored
  · intro i n fit pos small
    rw [← bump_add]
    apply DataReadable.of_external_eq _ mem
    apply h.read _ _ _ pos small
    simp only [List.length_cons,List.length_nil]
    omega

def PairRule {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] (inv : X86.State σ → Bytes → Prop)
    (top exit : Nat) (acc : Reg) (regs : List Reg) :=
  ∀ {s : X86.State σ} {a b : UInt8} {tail : Bytes}, At s top → inv s (a :: b :: tail) →
    ∃ t, CertPath s t (if 2 ≤ tail.length then top else exit) ∧
      dword t acc = dword s acc + (two a b).toBitVec.setWidth 32 ∧ inv t tail ∧ Keep s t regs

omit [Bindings] in
private theorem extendTwo (v : UInt16) : v.toBitVec.setWidth 32 = BitVec.ofNat 32 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,UInt16.toNat_toBitVec,BitVec.toNat_ofNat]

omit [DataModel σ] in
theorem addPairs {s : X86.State σ} {bs : Bytes} {inv : X86.State σ → Bytes → Prop} {top exit stop : Nat} {acc : Reg}
    {regs : List Reg} (step : PairRule inv top exit acc regs)
    (finish : ∀ {t : X86.State σ} {rest : Bytes}, At t exit → inv t rest → rest.length < 2 →
      ∃ u, CertPath t u stop ∧ dword u acc = dword t acc + BitVec.ofNat 32 (total rest) ∧
        Keep t u regs)
    (p : At s top) (h : inv s bs) (len : 2 ≤ bs.length) :
    ∃ t, CertPath s t stop ∧ dword t acc = dword s acc + BitVec.ofNat 32 (total bs) ∧
      Keep s t regs := by
  match bs with
  | [] => contradiction
  | [_] => contradiction
  | a :: b :: tail =>
    obtain ⟨t,pt,vt,ht,kt⟩ := step p h
    have go : ∃ u, CertPath t u stop ∧
        dword u acc = dword t acc + BitVec.ofNat 32 (total tail) ∧ Keep t u regs := by
      by_cases more : 2 ≤ tail.length
      · rw [ite_eq_left more] at pt
        exact addPairs step finish pt.toAt ht more
      · rw [ite_eq_right more] at pt
        exact finish pt.toAt ht (Nat.lt_of_not_ge more)
    obtain ⟨u,pu,vu,ku⟩ := go
    refine ⟨u,pt.join pu,?_,fun j free => (ku j free).trans (kt j free)⟩
    rw [vu,vt,total,extendTwo,BitVec.ofNat_add,BitVec.add_assoc]
termination_by bs.length
decreasing_by simp <;> omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport
