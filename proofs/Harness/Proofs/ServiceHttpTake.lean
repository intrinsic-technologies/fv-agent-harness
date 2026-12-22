import Harness.Proofs.ServiceHttpFixed
import Harness.Proofs.ServiceHttpTakeEnd
import Harness.Proofs.ServiceSecureReadBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed Point ReadDelta Delta ReadTrace MbedTlsContract
  dataStart globalEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {xs ys : Bytes}
    {ra : Word} {env : Environment σ} {first last : Clock.Reading}
    {c : UInt8} {lo hi i j : Nat} {blocks : List Bytes}

inductive Reads : List (Secure.Event σ) → List Bytes → Prop
  | nil : Reads [] []
  | one {es : List (Secure.Event σ)} {bs : Bytes} (h : ReadTrace es bs) : Reads es [bs]
  | join {es fs : List (Secure.Event σ)} {bs ds : List Bytes}
      (left : Reads es bs) (right : Reads fs ds) : Reads (es ++ fs) (bs ++ ds)

structure InputDelta (s t : X86.State σ) (lo hi : Nat) : Prop where
  change : Binary.Change s t dataStart hi
  keep : ∀ a : Word, lo ≤ a.toNat → a.toNat < 0x1013e7db0 →
    PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

  fixed : Fixed s t
  flags : Secure.SameFlags s t

theorem InputDelta.refl (eq : t.external = s.external) : InputDelta s t lo hi :=
  ⟨.still eq,fun _ _ _ => by rw [eq],.same eq,Secure.flags_same eq⟩

theorem InputDelta.join (a : InputDelta s t lo hi) (b : InputDelta t u lo hi) :
    InputDelta s u lo hi :=
  ⟨a.change.then b.change,fun x l r => (b.keep x l r).trans (a.keep x l r),a.fixed.join b.fixed,a.flags.then b.flags⟩

theorem InputDelta.widen (h : InputDelta s t lo hi) (left : lo ≤ i) (right : hi ≤ j) :
    InputDelta s t i j :=
  ⟨h.change.expand (Nat.le_refl _) right,fun x l r => h.keep x (Nat.le_trans left l) r,h.fixed,h.flags⟩

theorem InputDelta.localStore (ch : Binary.Change s t i j) (left : 0x10016067c ≤ i)
    (right : j ≤ lo) (top : j ≤ hi) (cut : j ≤ 0x103ef0000 := by decide) :
    InputDelta s t lo hi :=
  ⟨ch.expand (Nat.le_trans (by decide : dataStart ≤ 0x10016067c) left) top,
    fun x l _ => ch.other x (.inr (Nat.le_trans right l)),.store ch (Nat.le_trans (by decide) left) cut,
    fun a flag => ch.other a (.inl (Nat.lt_of_lt_of_le
      (by rcases flag with rfl|rfl|rfl <;> decide) left))⟩

theorem InputDelta.stack (ch : Binary.Change s t i j) (left : globalEnd ≤ i)
    (top : j ≤ hi) : InputDelta s t lo hi :=
  ⟨ch.expand (Nat.le_trans (by decide : dataStart ≤ globalEnd) left) top,fun x _ r =>
    ch.other x (.inl (Nat.lt_of_lt_of_le r (Nat.le_trans (by decide) left))),.stack ch left,Secure.flags_stack ch left⟩

theorem InputDelta.resident {a : Word} (h : InputDelta s t lo hi)
    (data : Resident s.external a xs) (left : lo ≤ a.toNat)
    (right : a.toNat + xs.length ≤ 0x1013e7db0) : Resident t.external a xs := by
  intro k lt
  have addr : (bump a k).toNat = a.toNat + k := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [h.keep _ (by omega) (by omega)]
  exact data k lt

theorem InputDelta.load {a : Word} {n : Nat} (h : InputDelta s t lo hi)
    (left : lo ≤ a.toNat) (right : a.toNat + n/8 ≤ 0x1013e7db0) :
    memLoad t.external a n = memLoad s.external a n := by
  apply memLoad_congr
  intro k lt
  have bound : k < n / 8 := lt
  unfold memByte
  rw [h.keep] <;> rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

def readWord : Option UInt8 → Word
  | none => 0xffffffff
  | some x => x.toBitVec.setWidth 64

structure Took (env : Environment σ) (s t : X86.State σ) (ra : Word) (pending : Bytes)
    (byte : Option UInt8) (rest : Bytes) : Prop where
  path : ∃ es bs, Mixed env s t es ∧ Reads es bs ∧
    ∀ more metadata, Http.take ⟨pending,bs ++ more,metadata⟩ =
      byte.map fun x => (x, (⟨rest,more,metadata⟩ : Input))
  ready : ReadyToStep t
  rip : t.RIP = ra
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  delta : InputDelta s t metaPtr.toNat (stackPtr s).toNat
  ahead : ∀ x, byte = some x → ReadAhead t rest
  result : gpr t 0 = readWord byte

theorem Took.earlier {byte : Option UInt8} (r : Took env t u ra xs byte ys)
    (path : Walk s t) (mem : t.external = s.external) (sp : stackPtr t = stackPtr s)
    (kept : Kept s t) : Took env s u ra xs byte ys := by
  obtain ⟨es,bs,mix,trace,result⟩ := r.path
  have d := r.delta
  rw [sp] at d
  exact ⟨⟨es,bs,mix.prepend path,trace,result⟩,r.ready,r.rip,by rw [r.sp,sp],
    thenKept kept r.kept,(InputDelta.refl mem).join d,r.ahead,r.result⟩

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
