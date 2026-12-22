import Harness.Proofs.ServiceSecureTurn
import Harness.Proofs.ServiceSecureData
import Harness.Proofs.ServiceElfStrcmp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

abbrev accessAddr : Word := 0x100de79a4
abbrev versionAddr : Word := 0x10016013c
abbrev hostAddr : Word := 0x100027156
abbrev alpnAddr : Word := 0x1000271ea
abbrev anchors : Word := 0x10002e010
abbrev protocols : Word := 0x10002e030

def PolicyMapped (s : X86.State σ) : Prop :=
  ∀ n, 0x27000 ≤ n → n < 0x2d498 → DataReadable s (pcAt n) 1 ∧
    PhysicalMemory.read s.external (pcAt n) = some (atOffset (0x1000+n))

def TableWord (s : X86.State σ) (x val : Word) : Prop :=
  DataReadable s x 8 ∧ memLoad s.external x 64 = val

structure StartAccess (s : X86.State σ) : Prop where
  policy : PolicyMapped s
  first : TableWord s anchors 0x100027900
  firstSize : TableWord s (anchors + 8) (BitVec.ofNat 64 root1.length)
  second : TableWord s (anchors + 16) 0x100027e60
  secondSize : TableWord s (anchors + 24) (BitVec.ofNat 64 root4.length)
  protocol : TableWord s protocols alpnAddr
  terminator : TableWord s (protocols + 8) 0
  mac : ∃ bs, ByteSource s accessAddr bs ∧ bs.length = 6
  deadline : DataWritable s deadlineAddr 8
  finishBy : DataWritable s finishByAddr 8
  config : DataWritable s configAddr 8
  version : DataReadable s versionAddr 4

structure StartDelta (s t : X86.State σ) (hi : Nat) : Prop where
  change : Binary.Change s t dataStart hi
  keep : ∀ a : Word, 0x10016067c ≤ a.toNat → a.toNat < 0x1013e7db0 →
    PhysicalMemory.read t.external a = PhysicalMemory.read s.external a
  tables : ∀ a : Word, 0x10002e010 ≤ a.toNat → a.toNat < 0x10002e078 →
    PhysicalMemory.read t.external a = PhysicalMemory.read s.external a
  page : ∀ a : Word, 0x103ef0000 ≤ a.toNat → a.toNat < 0x103ef1000 →
    PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

variable {lo hi : Nat} {x : Word} {bs : Bytes}

theorem Delta.start (d : Delta s t hi) : StartDelta s t hi :=
  ⟨d.change,fun a l h => d.keep a (.inl ⟨l,h⟩),fun a l h => d.keep a (.inr (.inl ⟨l,h⟩)),
    fun a l h => d.keep a (.inr (.inr (.inr ⟨l,h⟩)))⟩

theorem StartDelta.join (d : StartDelta s t hi) (e : StartDelta t u hi) : StartDelta s u hi :=
  ⟨d.change.then e.change,fun a l h => (e.keep a l h).trans (d.keep a l h),
    fun a l h => (e.tables a l h).trans (d.tables a l h),
    fun a l h => (e.page a l h).trans (d.page a l h)⟩

theorem StartDelta.widen (d : StartDelta s t hi) (h : hi ≤ n) : StartDelta s t n :=
  ⟨d.change.expand (Nat.le_refl _) h,d.keep,d.tables,d.page⟩

theorem PolicyMapped.source (r : PolicyMapped s) (pin : RoSlice n bs) :
    ByteSource s (pcAt n) bs := by
  obtain ⟨low,high,data⟩ := pin
  have addr (i : Nat) : bump (pcAt n) i = pcAt (n+i) := by
    rw [bump,pcAt,pcAt,BitVec.ofNat_add,BitVec.add_assoc]
  constructor
  · intro i lt
    rw [addr]; exact (r _ (by omega) (by omega)).1
  · intro i lt
    rw [addr,(r (n+i) (by omega) (by omega)).2,data ⟨i,lt⟩]

theorem PolicyMapped.move (r : PolicyMapped s) (ch : Binary.Change s t lo hi)
    (cut : dataStart ≤ lo) : PolicyMapped t := by
  intro n a b
  obtain ⟨read,val⟩ := r n a b
  have low : (pcAt n).toNat < lo := by
    change ((0x100000000 : Word) + BitVec.ofNat 64 n).toNat < lo
    unfold dataStart at cut
    rw [BitVec.toNat_add_of_lt] <;>
      simp only [show (0x100000000 : Word).toNat = 0x100000000 by rfl,BitVec.toNat_ofNat] <;> omega
  exact ⟨ch.read read,(ch.other _ (.inl low)).trans val⟩

theorem TableWord.next (p : TableWord s x v) (d : StartDelta s t hi)
    (l : 0x10002e010 ≤ x.toNat) (h : x.toNat + 8 ≤ 0x10002e078) : TableWord t x v := by
  refine ⟨d.change.read p.1,Eq.trans ?_ p.2⟩
  apply memLoad_congr
  intro i lt
  change i < 8 at lt
  unfold memByte
  rw [d.tables] <;>
    rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem StartDelta.mac (d : StartDelta s t hi) (src : ByteSource s accessAddr bs)
    (len : bs.length = 6) : ByteSource t accessAddr bs := by
  refine ⟨fun i h => d.change.read (src.read i h),?_⟩
  intro i lt
  rw [d.keep]
  · exact src.data _ lt
  all_goals
    rw [bump,BitVec.toNat_add_of_lt] <;>
      simp only [show accessAddr.toNat = 0x100de79a4 by rfl,BitVec.toNat_ofNat] <;> omega

theorem StartAccess.next (p : StartAccess s) (d : StartDelta s t hi) : StartAccess t := by
  obtain ⟨mac,h,l⟩ := p.mac
  exact ⟨p.policy.move d.change (Nat.le_refl _),p.first.next d (by decide) (by decide),
    p.firstSize.next d (by decide) (by decide),p.second.next d (by decide) (by decide),
    p.secondSize.next d (by decide) (by decide),p.protocol.next d (by decide) (by decide),
    p.terminator.next d (by decide) (by decide),⟨mac,d.mac h l,l⟩,d.change.write p.deadline,
    d.change.write p.finishBy,d.change.write p.config,d.change.read p.version⟩

theorem StartAccess.move (p : StartAccess s) (ch : Binary.Change s t lo hi)
    (cut : globalEnd ≤ lo) : StartAccess t :=
  p.next (Delta.stack ch cut (Nat.le_refl _)).start

namespace Wall

def seconds (value : Clock.Reading) : Word :=
  match value with
  | .error => 0xffffffffffffffff
  | .sample sec nsec =>
    if 1735689600 ≤ sec.toNat ∧ sec.toNat < 4102444800 ∧ nsec.toNat < 1000000000
      then sec else 0xffffffffffffffff

structure Response (s t : X86.State σ) (value : Clock.Reading) : Prop where
  ready : ReadyToStep t
  ip : t.RIP = pcAt 0x12a8
  sp : stackPtr t = stackPtr s
  saved : Kept s t
  changed : Binary.Change s t (gpr s 6).toNat ((gpr s 6).toNat+16)
  sample : Clock.Sampled (gpr s 6) t value

end Wall
end JobChannel.HTTPS.Agent.ServiceElf.Secure
