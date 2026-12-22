import Harness.Proofs.ProcessTransportCursorFlags
import Harness.Proofs.ServiceStepsWindow
import Harness.Spec.Service.Observable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSecurity (SlotReadable)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s entry : Slot.CPU} {i n : Nat}

theorem lowerStack {x : Word} (live : Slot.Backed s.external.ram)
    (low : 0x103ef0000 + 8*n ≤ x.toNat)
    (high : x.toNat ≤ 0x103ff0000) : Lower s x n := by
  have f : floor = 0x100300000 := rfl
  induction n generalizing x with
  | zero => rw [Lower]; omega
  | succ n ih =>
    have eq : (x-8).toNat = x.toNat - 8 :=
      BitVec.toNat_sub_of_le (by change 8 ≤ x.toNat; omega)
    have area : Slot.Area (x-8) 8 := .inr (by omega)
    have perm := live.perms area
    exact ⟨by omega,perm.2,perm.1,ih (by omega) (by omega)⟩

theorem stackTopBound (rd : SlotReadable s (stackPtr s) 8) :
    (stackPtr s).toNat + 8 ≤ 0x103ff0000 := by
  have span : Window.Span Slot.pages (stackPtr s).toNat 8 := rd.2.1
  have last := span 7 (by decide)
  simp only [Window.IsMapped,Window.startVA,Window.extent,Slot.pages,decide_eq_true_eq] at last
  omega

theorem libraryReturn {ra : Word} (h : mbedCode ra) :
    ra.toNat < memoryLimit Slot.Mem ∧ SafeReturn ra ∧ ra ≠ 0 := by
  simp only [mbedCode,mbedPc,Bool.and_eq_true,decide_eq_true_eq] at h
  change 0x100004c6e ≤ ra.toNat ∧ ra.toNat < 0x100026d6b at h
  refine ⟨?_,?_,?_⟩
  · change ra.toNat < 0x104000000
    omega
  · exact SafeReturn.library h.1
  · intro e
    rw [e] at h
    exact (by decide : ¬ (0x100004c6e ≤ (0 : Word).toNat)) h.1

theorem callbackFrame (args : bioArguments entry s)
    (site : i = ServiceSite.sendBlock ∨ i = ServiceSite.receiveBlock)
    (here : Http.Cpu.At s i) (live : Slot.Backed s.external.ram) (small : n ≤ 512) :
    Launch.Machine.Frame s i n [stackTop s] ∧ mbedCode (stackTop s) := by
  have atBio : s.RIP = pcAt ServiceSite.sendBlock ∨ s.RIP = pcAt ServiceSite.receiveBlock := by
    rcases site with rfl | rfl
    · exact .inl here.ip
    · exact .inr here.ip
  obtain ⟨_,rd,code,_,lo,_⟩ := args atBio
  change 0x103ef1000 + 376 ≤ (stackPtr s).toNat at lo
  have hi := stackTopBound rd
  exact ⟨⟨here.mapped,here.wide,here.ready,here.ip,
    lowerStack live (by omega) (by omega),(Slot3.perms rd.2 rd.1).1,rfl,trivial⟩,code⟩

theorem receiveArea (args : bioArguments entry s) (ip : s.RIP = pcAt ServiceSite.receiveBlock) :
    WritableRange s (gpr s 6) (gpr s 2).toNat ∧
    0x100060130 ≤ (gpr s 6).toNat ∧
    ((gpr s 6).toNat + (gpr s 2).toNat ≤ floor ∨
      (stackPtr s).toNat + 8 ≤ (gpr s 6).toNat) := by
  obtain ⟨_,_,_,_,lo,_,whereAt,_,room⟩ := args (.inr ip)
  have writable := room ip
  refine ⟨⟨writable.start,writable.bound,?_⟩,?_⟩
  · intro j lt
    have w := writable.bytes j lt
    exact (Slot3.perms w.2 w.1).2
  change 0x103ef1000 + 376 ≤ (stackPtr s).toNat at lo
  rcases whereAt with ⟨start,stop⟩ | ⟨above,_⟩
  · exact ⟨start,.inl (Nat.le_trans stop (by decide))⟩
  · change (stackPtr s).toNat + 8 ≤ (gpr s 6).toNat at above
    exact ⟨by omega,.inr above⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
